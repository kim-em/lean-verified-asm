/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Tls
import LeanX86Asm.Program.Check
import LeanX86Asm.Link.Relocs
import LeanX86Asm.Block.Code

/-!
# The TLS harness generator

Writes `gen_nonpic.s`, `gen_pie.s` and `gen_pic.s`: for each thread-local symbol, the
functions `<sym>_addr` (its address, by `Tls.address`) and `<sym>_inc` (increment it, return the
new value), and `<sym>_ie_*` under `pic` with initial-exec opted in (`iePic`); and
`gen_dyn.s`, `gen_pic.s` without the initial-exec accessors (general- and local-dynamic only,
for a library that can be `dlopen`ed). The symbols:

* `lx_counter`, defined by the C executable (`main.c`), and `lx_libtls`, by a C shared library
  (`libtls.c`): undefined here, so initial-exec in an executable and general-dynamic in a
  library;
* `lx_own` (global, default visibility, initial value 0x1111) and `lx_own_loc` (local, 0x2222)
  defined here, and under `pic` also `lx_own_hid` (hidden, 0x3333): local-exec in an executable,
  general-dynamic (`lx_own`, preemptible) and local-dynamic under `pic`.

Every program passes `Program.check` and `Program.checkLink`; `models.txt` lists the model
`Tls.address` chose for each symbol and code model, which `tests/tls/run.sh` checks against the
expected one. `Tls.address` must reject an undefined weak thread-local symbol (`lx_weak`) under
every code model, with and without `iePic`. Usage: `tls-gen OUTDIR`.
-/

open LeanX86Asm Kraken.X64

namespace TlsGen

def ins (op : Operation .W64) : Item x86_64 := .instr (.regular .W64 .W64 op false)
def ret : Item x86_64 := ins .ret
def movq (dst src : Reg64) : Item x86_64 :=
  ins (.mov (.reg (.low dst .W64)) (.regOrMem (.reg (.low src .W64))))
def rsp (k : Int64) (add : Bool) : Item x86_64 :=
  if add then ins (.add (.reg (.low .rsp .W64)) (.imm (.int64 k)))
  else ins (.sub (.reg (.low .rsp .W64)) (.imm (.int64 k)))
def at0 (r : Reg64) : AddrExpr := (⟨r, 0⟩ : Block.Addr).at 0

def fnSym (n : String) : Symbol :=
  { name := n, type := .function, definition := some (.atLabel (.untilLabel s!".Lend_{n}")) }

def fn (n : String) (body : List (Item x86_64)) : List (Item x86_64) :=
  [Item.align 4, Item.label n] ++ body ++ [Item.label s!".Lend_{n}"]

/-- The own thread-local symbols: name, binding, visibility, initial value. -/
def owns (cm : CodeModel) : List (String × Binding × Visibility × Nat) :=
  [("lx_own", .global, .default, 0x1111), ("lx_own_loc", .«local», .default, 0x2222)] ++
  (if cm == .pic then [("lx_own_hid", .global, .hidden, 0x3333)] else [])

def externs : List String := ["lx_counter", "lx_libtls"]

def tlsSymbols (cm : CodeModel) : List Symbol :=
  (owns cm).map (fun (n, b, v, _) =>
    { name := n, binding := b, visibility := v, type := .tlsObject,
      definition := some (.atLabel (.bytes 8) 3) }) ++
  externs.map fun n => { name := n, type := .tlsObject }

/-- The accessors of `sym`: `(function name suffix, iePic)`; `ie` for the initial-exec ones. -/
def variants (cm : CodeModel) (ie : Bool) (sym : String) : List (String × Bool) :=
  [("", false)] ++
  (if ie && cm == .pic && (sym == "lx_counter" || sym == "lx_own_hid") then [("_ie", true)]
   else [])

def accessors (cm : CodeModel) (ie : Bool := true) : List (String × String × Bool) :=
  ((owns cm).map (·.1) ++ externs).flatMap fun s =>
    (variants cm ie s).map fun (sfx, ie) => (s, sfx, ie)

def throwE {α : Type} [Inhabited α] (what : String) (e : Except String α) : α :=
  match e with
  | .ok a => a
  | .error msg => panic! s!"{what}: {msg}"

instance : Inhabited Tls.Access := ⟨Tls.access .nonPic [] "" .rax⟩

/-- The address of `sym` in `%rax` (`dst` `%rdx` for the static models), then `tail` on it. -/
def body (cm : CodeModel) (sym : String) (ie : Bool) (tail : List (Item x86_64)) :
    List (Item x86_64) :=
  let a := throwE "Tls.address" (Tls.address cm (tlsSymbols cm) sym .rdx ie)
  let core := a.items ++ (if a.result == .rax then [] else [movq .rax a.result]) ++ tail
  if a.isCall then [rsp 8 false] ++ core ++ [rsp 8 true, ret] else core ++ [ret]

def incTail : List (Item x86_64) :=
  [ins (.inc (.mem (at0 .rax))), ins (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (at0 .rax))))]

def program (cm : CodeModel) (withIe : Bool := true) : Program x86_64 :=
  let fns := (accessors cm withIe).flatMap fun (s, sfx, ie) =>
    fn s!"{s}{sfx}_addr" (body cm s ie []) ++ fn s!"{s}{sfx}_inc" (body cm s ie incTail)
  let names := (accessors cm withIe).flatMap fun (s, sfx, _) => [s!"{s}{sfx}_addr", s!"{s}{sfx}_inc"]
  { sections := [⟨.text, fns⟩, ⟨.tdata, (owns cm).flatMap fun (n, _, _, v) =>
      [Item.align 3, Item.label n] ++ (Item.int? 8 v).toList⟩],
    symbols := tlsSymbols cm ++ names.map fnSym ++ [Tls.tlsGetAddrSymbol] }

/-- An undefined weak thread-local symbol (it may be absent at run time). -/
def weakSym : Symbol := { name := "lx_weak", binding := .weak, type := .tlsObject }

def modelName : TlsModel → String
  | .localExec => "LE" | .initialExec => "IE" | .generalDynamic => "GD" | .localDynamic => "LD"

def cmName : CodeModel → String
  | .nonPic => "nonpic" | .pie => "pie" | .pic => "pic"

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: tls-gen OUTDIR"; return 2
  IO.FS.createDirAll out
  let mut models := ""
  let mut bad := false
  for cm in [CodeModel.nonPic, .pie, .pic] do
    let p := program cm
    let errs := p.check ++ p.checkLink cm (iePic := cm == .pic)
    unless errs.isEmpty do
      IO.eprintln s!"tls-gen ({cmName cm}): {errs.take 5}"
      bad := true
    IO.FS.writeFile s!"{out}/gen_{cmName cm}.s" p.print
    for (s, sfx, ie) in accessors cm do
      models := models ++
        s!"{cmName cm} {s}{sfx} {modelName (Tls.model cm (tlsSymbols cm) s ie)}\n"
    for ie in [false, true] do
      if let .ok _ := Tls.address cm (tlsSymbols cm ++ [weakSym]) "lx_weak" .rdx ie then
        IO.eprintln s!"tls-gen ({cmName cm}, iePic {ie}): Tls.address accepted the undefined weak lx_weak"
        bad := true
  let dyn := program .pic (withIe := false)
  let errs := dyn.check ++ dyn.checkLink .pic
  unless errs.isEmpty do
    IO.eprintln s!"tls-gen (dyn): {errs.take 5}"
    bad := true
  IO.FS.writeFile s!"{out}/gen_dyn.s" dyn.print
  IO.FS.writeFile s!"{out}/models.txt" models
  return if bad then 1 else 0

end TlsGen

def main (args : List String) : IO UInt32 := TlsGen.main args
