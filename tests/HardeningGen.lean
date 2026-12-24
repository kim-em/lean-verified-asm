/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Interface
import ElfOutChecked
import X86Asm.Jump.Table
import Kraken.X64.Parser

/-!
# Hardening harness: generator

`hardening-gen OUTDIR` writes, for each code model `cm` (`nonpic`, `pie`, `pic`), programs
printed by `emit` (so they passed every checker for their target):

* `cet-{cm}.s`, under `{ cet := true, codeModel := cm }`: frame functions built with
  `Target.frame`/`Target.fnOptions` (so each starts with `endbr64`), unprotected and protected
  (`FrameConfig.stackProtector`), static and dynamic, one calling C directly. Every function is
  shadow-stack compatible, so the note declares IBT and SHSTK.
* `incompat-{cm}.s`: the same plus two dense switches through `Jump.tableChecked` (form
  `Form.ofCodeModel cm`; one `Cet.notrack`, one `Cet.endbr`; under CET every case label starts
  with `endbr64`, as the landing-pad check requires of address-taken labels), `h_frame` (a call
  through a function pointer) and `h_bad` (`endbr64; pushq %rdi; ret`): the shadow-stack check
  refuses indirect jumps (switch tables included) and calls, and `h_bad`, so the note declares
  IBT only. `cet-tables-{cm}.txt` lists the tables (label, length, form, whether the dispatch is
  `notrack`).
* `nocet-{cm}.s`: the same functions as `incompat-{cm}.s` but `h_bad`, under
  `{ codeModel := cm }`: no `endbr64`, plain dispatches, and no `.note.gnu.property`.
* `prot-{cm}.s`, under `{ stackProtector := true, cet := true, codeModel := cm }`:
  `sp_copy_s(src, len)` (no frame pointer), `sp_copy_f` (frame pointer) and `sp_copy_d`
  (dynamic frame, after a `dynAlloc`; slot and canary addressed from `%rbp`): each passes its
  32-byte buffer slot's address, the canary slot's value and address to
  `sp_observe(buf, canary, canary_addr)`, copies `len` bytes from `src` into the buffer
  (`rep movsb`) and returns the buffer's first 8 bytes. A `len` above 32 overwrites the canary.

`cet-names.txt` lists the generated functions of `cet-{cm}.s`, `ibt-names.txt` those of
`incompat-{cm}.s` but `h_bad`. The generator itself checks
`Hardening.shstkCompatible` (true for `cet` and `prot`, false for `incompat` and `nocet`) and that
the note is present (with the right bits) or absent in the text; it exits with status 1
otherwise. `tests/hardening/run.sh` assembles, links, inspects and runs them.
-/

open Kraken.X64.Parser
open X86Asm VerifiedAsm X86Asm.Frame VerifiedAsm.Frame

namespace HardeningGen

def frag (p : _root_.Program) : Fragment := { prog := p }

def orFail (e : Except String Fragment) : Fragment :=
  match e with
  | .ok f => f
  | .error _ => frag ⸨prog| ud2 ⸩

def checked (cfg : FrameConfig) : CheckedFrameConfig :=
  match cfg.checked with | .ok c => c | .error _ => default

def ins (op : Operation .W64) : Kraken.Directive _root_.Instr _root_.ConstExpr :=
  .instr (.regular .W64 .W64 op false)

def callC (cm : CodeModel) (f : String) : Fragment := frag (CodeModel.call cm true f)

def fnSym (n : String) : Symbol :=
  { name := n, type := .function, definition := some (.atLabel (.untilLabel s!".Lend_{n}")) }

/-- A function through `Frame.functionWith` with the target's frame and options. -/
def function (t : Target) (cfg : FrameConfig) (name : String) (body : List FnPart) :
    Except String (List Item) := do
  let items ← Frame.functionWith (t.frame cfg) name body t.fnOptions
  return [Item.align 4 .explicit] ++ items ++ [Item.kraken (.label s!".Lend_{name}")]

/-! ## The CET program -/

/-- `h_leaf(x) = 3x + 1`. -/
def leafFn (t : Target) := function t { leaf := true } "h_leaf" [.code (frag ⸨prog|
    leaq 1(%rdi,%rdi,2), %rax
  ⸩)]

/-- `h_frame(fp, x) = fp(x) + 1`, through a tracked indirect call. -/
def frameFn (t : Target) :=
  function t { saved := [.rbx], slots := [{ size := 16 }] } "h_frame" [.code (frag ⸨prog|
    movq %rdi, %rax
    movq %rsi, %rdi
    call *%rax
    addq $1, %rax
  ⸩)]

/-- `h_callc(x) = c_twice(x) + 2`, a direct call to C. -/
def callcFn (t : Target) :=
  function t { saved := [.rbx] } "h_callc" [.code (callC t.codeModel "c_twice" ++ frag ⸨prog|
    addq $2, %rax
  ⸩)]

def dynCfg : FrameConfig := { dynamic := true, saved := [.rbx], slots := [{ size := 8 }] }

/-- `h_dyn(n)`: a block of `n + 1` bytes, filled with 7 (`rep stosb`); returns the sum of its
first and last byte (14). -/
def dynFn (t : Target) (name : String) (prot : Bool) :=
  let cfg := { dynCfg with stackProtector := prot }
  let c := checked (t.frame cfg)
  function t cfg name [.code (frag ⸨prog|
      leaq 1(%rdi), %rbx
    ⸩ ++ orFail (mark c 0) ++ orFail (dynAlloc c (.reg .rbx) .rdx s!".L{name}_a") ++ frag ⸨prog|
      movq %rdx, %rdi
      movq %rbx, %rcx
      movl $7, %eax
      rep stosb
      movzbl (%rdx), %eax
      movzbl -1(%rdx,%rbx), %ecx
      addl %ecx, %eax
    ⸩ ++ orFail (release c 0))]

/-- `h_prot(x) = x + 5`, in a protected frame with a slot. -/
def protFn (t : Target) :=
  function t { stackProtector := true, slots := [{ size := 32 }] } "h_prot" [.code (frag ⸨prog|
    movq %rdi, (%rsp)
    movq (%rsp), %rax
    addq $5, %rax
  ⸩)]

/-- A dense switch `name(x)`: case `j` returns `100 + 7j`, out of range `-1`. -/
def switchFn (t : Target) (name : String) (cet : Jump.Cet) (n : Nat) :
    Except String (List Item) × List Section :=
  let jt := s!".LJT_{name}"
  let dflt := s!".L{name}_d"
  let cases := (List.range n).map fun j => s!".L{name}_c{j}"
  let r : Jump.Regs := ⟨.rdi, .rcx, by decide, by decide, by decide⟩
  let block := Jump.tableChecked (Jump.Form.ofCodeModel t.codeModel) cet jt dflt cases r
  let entry : Fragment := if t.cet then frag ⸨prog| endbr64 ⸩ else frag []
  let body : List FnPart := Jump.tableCheckedPart (Jump.Form.ofCodeModel t.codeModel) cet jt dflt
      cases r :: (List.range n).flatMap (fun j =>
      [.code (frag [.label (cases.getD j "")] ++ entry ++
        frag ⸨prog| movq $❰.int64 (.ofNat (100 + 7 * j))❱, %rax ⸩), .earlyReturn]) ++
    [.code (frag [.label dflt] ++ entry ++ frag ⸨prog| movq $-1, %rax ⸩)]
  (function t {} name body, block.dataSections)

/-- The CET-program functions (all shadow-stack compatible). -/
def cetFns (t : Target) : List (String × Except String (List Item)) :=
  [("h_leaf", leafFn t), ("h_callc", callcFn t),
    ("h_dyn", dynFn t "h_dyn" false), ("h_prot", protFn t), ("h_prot_dyn", dynFn t "h_prot_dyn" true)]

/-- The switch functions and their data sections (IBT only: no SHSTK with a switch table). -/
def switchFns (t : Target) :
    List (String × Except String (List Item)) × List Section :=
  let (sn, dn) := switchFn t "h_switch_n" (if t.cet then .notrack else .off) 9
  let (se, de) := switchFn t "h_switch_e" (if t.cet then .endbr else .off) 6
  ([("h_switch_n", sn), ("h_switch_e", se)], dn ++ de)

/-- `h_bad`: `endbr64; pushq %rdi; ret` (returns to `%rdi`: not shadow-stack compatible). -/
def badItems : List Item :=
  [Item.align 4 .explicit] ++ (⸨prog|
    h_bad:
      endbr64
      pushq %rdi
      ret
    .Lend_h_bad:
  ⸩ : _root_.Program).map (Item.kraken (A := x86_64))

/-! ## The stack-smashing program -/

def regAt (r : Reg64) (d : Int) : AddrExpr :=
  { base := some (.reg r), idx := none, disp := .int64 (.ofInt d), seg := none }

/-- `sp_copy_{k}`: see the module documentation. -/
def copyFn (t : Target) (name : String) (cfg : FrameConfig) :
    Except String (List Item) :=
  let cfg := t.frame cfg
  let c := checked cfg
  let buf : AddrExpr := if cfg.dynamic then regAt .rbp (cfg.rbpOffset 0) else regAt .rsp (cfg.spOffset 0)
  let lea (r : Reg64) (a : AddrExpr) := ins (.lea (.low r .W64) a)
  let movFrom (r : Reg64) (a : AddrExpr) := ins (.mov (.reg (.low r .W64)) (.regOrMem (.mem a)))
  let pre := if cfg.dynamic then
      orFail (dynAlloc c (.imm 200) .rax s!".L{name}_a") ++ frag ⸨prog| movb $1, (%rax) ⸩
    else frag []
  function t cfg name [.code (frag ⸨prog|
      movq %rdi, %rbx
      movq %rsi, %r12
    ⸩ ++ pre ++ frag [lea .rdi buf, movFrom .rsi cfg.canaryAddr, lea .rdx cfg.canaryAddr] ++
    callC t.codeModel "sp_observe" ++ frag [lea .rdi buf] ++ frag ⸨prog|
      movq %rbx, %rsi
      movq %r12, %rcx
      rep movsb
    ⸩ ++ frag [movFrom .rax buf])]

def copyCfgs : List (String × FrameConfig) :=
  let slots : List SlotSpec := [{ size := 32 }]
  [("sp_copy_s", { saved := [.rbx, .r12], slots }),
   ("sp_copy_f", { saved := [.rbx, .r12], slots, framePointer := true }),
   ("sp_copy_d", { saved := [.rbx, .r12], slots, dynamic := true })]

/-! ## Output -/

def models : List (String × CodeModel) := [("nonpic", .nonPic), ("pie", .pie), ("pic", .pic)]

/-- Assemble a program from named functions (each a global function symbol), with the undefined
functions `externs` it calls. -/
def program (fns : List (String × Except String (List Item))) (extra : List Item)
    (extraSyms : List String) (data : List Section) (externs : List String) :
    Except String X86Asm.Program := do
  let mut items : List Item := []
  for (n, r) in fns do
    match r with
    | .ok its => items := items ++ its
    | .error e => throw s!"{n}: {e}"
  return { sections := [{ name := .text, items := items ++ extra }] ++ data,
           symbols := (fns.map (·.1) ++ extraSyms).map fnSym ++
             externs.map fun n => ({ name := n, type := .function } : Symbol) }

def cetExterns : List String := ["c_twice", "__stack_chk_fail"]

def has (s pat : String) : Bool := (s.splitOn pat).length > 1

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: hardening-gen OUTDIR"; return 2
  IO.FS.createDirAll out
  let mut bad := false
  let mut names := ""
  let mut ibtNames := ""
  for (mn, cm) in models do
    let tc : Target := { cet := true, codeModel := cm }
    let tn : Target := { codeModel := cm }
    let tp : Target := { stackProtector := true, cet := true, codeModel := cm }
    let fc := cetFns tc
    let (swc, dc) := switchFns tc
    let fnc := cetFns tn ++ (switchFns tn).1
    let dnc := (switchFns tn).2
    let ic := fc ++ swc ++ [("h_frame", frameFn tc)]
    if mn == "nonpic" then
      names := String.join (fc.map (·.1 ++ "\n"))
      ibtNames := String.join (ic.map (·.1 ++ "\n"))
    let form := match Jump.Form.ofCodeModel cm with | .abs => "abs" | .rel => "rel"
    IO.FS.writeFile s!"{out}/cet-tables-{mn}.txt"
      s!".LJT_h_switch_n 9 {form} notrack\n.LJT_h_switch_e 6 {form} plain\n"
    let progs : List (String × Target × Except String X86Asm.Program × Bool × Option String) := [
      ("cet", tc, program fc [] [] [] cetExterns, true, some "\t.long 3\n"),
      ("incompat", tc, program ic badItems ["h_bad"] dc cetExterns,
        false, some "\t.long 1\n"),
      ("nocet", tn, program (fnc ++ [("h_frame", frameFn tn)]) [] [] dnc cetExterns, false, none),
      ("prot", tp, program (copyCfgs.map fun (n, cfg) => (n, copyFn tp n cfg)) [] [] []
        ["sp_observe", "__stack_chk_fail"], true,
        some "\t.long 3\n")]
    for (pn, t, ep, compat, note) in progs do
      match ep with
      | .error e =>
        IO.eprintln s!"hardening-gen: {pn}-{mn}: {e}"
        bad := true
      | .ok p =>
        if Hardening.shstkCompatible p cm != compat then
          IO.eprintln s!"hardening-gen: {pn}-{mn}: shstkCompatible is {!compat}"
          bad := true
        -- Under `LXA_PEEPHOLE`, through the checked peephole pass, as `--peephole` does.
        let pp := (← peepholeFromEnv).isSome
        match (fun c => if pp then peephole c else c) <$> check t p with
        | .error es =>
          for e in es.toList.take 10 do IO.eprintln s!"hardening-gen: {pn}-{mn}: check: {e}"
          bad := true
        | .ok c =>
          let s := print c
          let noteOk := match note with
            | some bits => has s ".note.gnu.property" && has s ("\t.long 0xc0000002\n\t.long 4\n" ++ bits)
            | none => !has s ".note.gnu.property"
          unless noteOk do
            IO.eprintln s!"hardening-gen: {pn}-{mn}: wrong property note"
            bad := true
          ElfOut.writeChecked s!"{out}/{pn}-{mn}" c (keepLocals := true)
  IO.FS.writeFile s!"{out}/cet-names.txt" names
  IO.FS.writeFile s!"{out}/ibt-names.txt" ibtNames
  return if bad then 1 else 0

end HardeningGen

def main (args : List String) : IO UInt32 := HardeningGen.main args
