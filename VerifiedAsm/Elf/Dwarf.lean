/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Elf.Format
public import VerifiedAsm.Program.Cfi

/-!
# Unwind and line information

The sections `as` derives from a program's CFI directives and `.loc` lines, written from the
DWARF specification (DWARF 3 for the line table and the compilation unit, DWARF 4 §6.4 for
call frame information) and, for the `.eh_frame` wire format (its CIE and FDE layout, the
`"zR"` augmentation and the `DW_EH_PE_*` pointer encodings), the *Unwind Table* section of the
AMD64 psABI (the System V ABI's AMD64 supplement), for any machine with 64-bit addresses. That
format is the same on every machine; what each target fixes is a parameter: its relocation
types (`DebugRelocs`, from its processor supplement) and its CFI convention (`CfiConvention`:
the DWARF register numbers and return address column of its psABI, and the code and data
alignment factors and initial instructions its assembler chooses; for x86-64,
`X86Asm.Elf.cfi`):

* **`.eh_frame`**: CIEs (version 1, augmentation `"zR"`, the convention's code and data
  alignment factors and return address column, FDE addresses `DW_EH_PE_pcrel |
  DW_EH_PE_sdata4` (`0x1b`), the convention's initial instructions (the state on entry to a
  procedure; for x86-64 `DW_CFA_def_cfa %rsp, 8` and `DW_CFA_offset %rip, cfa-8`, the state
  just after a `call`), then any directives moved from a procedure's start, as `as` does:
  `chooseCie`), and one FDE per `.cfi_startproc`/`.cfi_endproc` pair, in program order, each
  after the CIE it uses if that is new. The relative directives (`.cfi_adjust_cfa_offset`,
  `.cfi_rel_offset`) are first resolved to the absolute ones `as` writes for them
  (`Fde.resolve`, `VerifiedAsm.Cfi`), from the CFA offset the convention's initial
  instructions set (`CfiConvention.initialCfaOffset`), before the CIE is chosen and before
  `fdeIssue` checks them. Each FDE's instructions are the directives in order, each preceded
  by the smallest `DW_CFA_advance_loc*` from the previous one's address (`cfaOps`, factored by
  the code alignment). Each CIE and FDE is padded with `DW_CFA_nop` to a multiple of 4 bytes,
  the last FDE to the end of an 8-byte unit (as `as` does). A FDE's initial location is a
  32-bit PC-relative relocation (`R_X86_64_PC32`, `R_AARCH64_PREL32`) against its section.
* **`.debug_line`** (version 3, minimum instruction length 1): the directory and file tables
  from `Program.files` (a name is split at its last `/` into a directory and a file name,
  unless that `/` is its first character: `splitPath`), and one sequence per code section with
  line rows (`lineProgram`): `DW_LNE_set_address` (a 64-bit absolute relocation,
  `R_X86_64_64`, `R_AARCH64_ABS64`), the rows (the opcodes `as` chooses for x86-64,
  `advanceRow`; `line_base` `-5`, `line_range` 14, `opcode_base` 13), then an advance to the
  end of the section and `DW_LNE_end_sequence`.
* **`.debug_info`, `.debug_abbrev`, `.debug_aranges`, `.debug_str`, `.debug_ranges`**: a single
  compilation unit (version 3) so that debuggers find the line table: `DW_TAG_compile_unit`
  with `DW_AT_stmt_list`, the code range (`DW_AT_low_pc`/`DW_AT_high_pc` for one section,
  `DW_AT_ranges` and a `.debug_ranges` list for several), `DW_AT_name` (the first file),
  `DW_AT_comp_dir` (when given), `DW_AT_producer` and `DW_AT_language`
  (`DW_LANG_Mips_Assembler`, as for assembler source), and the matching address range table.
  Section offsets are 32-bit absolute relocations (`R_X86_64_32`, `R_AARCH64_ABS32`), addresses
  64-bit ones.
-/

@[expose] public section

namespace VerifiedAsm.Elf

/-- A section built here: its contents and relocations. -/
structure DebugSection where
  name : String
  flags : Nat := 0
  addralign : Nat := 1
  entsize : Nat := 0
  type : Nat := shtProgbits
  data : ByteArray
  relocs : Array Reloc := #[]
  deriving Inhabited

/-- The relocation types of the machine that the debug sections use (its processor supplement's
numbers). -/
structure DebugRelocs where
  /-- A 32-bit absolute value: offsets into other debug sections (`R_X86_64_32`). -/
  abs32 : Nat
  /-- A 64-bit absolute value: addresses (`R_X86_64_64`). -/
  abs64 : Nat
  deriving Repr, Inhabited

/-! ## Call frame information -/

/-- What the call frame information of a machine fixes (its psABI): DWARF register numbers are
the directives' own. -/
structure CfiConvention where
  /-- The code alignment factor: advances are in multiples of it (1 on x86-64, 4 on AArch64). -/
  codeAlign : Nat
  /-- The data alignment factor: factored offsets are in multiples of it (`-8` on x86-64 and
  AArch64: saved registers are at multiples of 8 below the CFA). -/
  dataAlign : Int
  /-- The return address column (16, `%rip`, on x86-64; 30, `x30`, on AArch64): a byte in a
  version 1 CIE, so below 256 (`CfiConvention.issue`). -/
  raColumn : Nat
  /-- The CIE's initial instructions: the rule set on entry to a procedure. -/
  initial : List CfiDirective
  /-- The relocation type of a FDE's initial location, 32-bit PC-relative
  (`DW_EH_PE_pcrel | DW_EH_PE_sdata4`). -/
  pcrel32 : Nat
  /-- The column of the return-address signing state `DW_CFA_AARCH64_negate_ra_state` toggles,
  when the machine has one (AArch64's `RA_SIGN_STATE`, 34; AADWARF64); `none` on x86-64, where
  `0x2d` means nothing (it is SPARC's `DW_CFA_GNU_window_save`). The writer requires it to be
  the architecture's `Arch.cfiRaStateReg` (`writeObject`). -/
  raStateReg : Option Nat := none
  deriving Inhabited

/-- The CFA state the convention's initial instructions leave (`Cfi.step` from CFA offset 0;
they begin with a `DW_CFA_def_cfa`, which sets it). -/
def CfiConvention.initialState (cc : CfiConvention) : Cfi.State :=
  cc.initial.foldl Cfi.step { cfa := 0 }

/-- The CFA offset at a procedure's start, which the convention's initial instructions set (8 on
x86-64, `DW_CFA_def_cfa %rsp, 8`; 0 on AArch64, `DW_CFA_def_cfa sp, 0`), from which the
relative directives are resolved. The object writer requires it to be the architecture's
`Arch.cfiInitialCfaOffset`, the offset the checker resolves them from (`writeObject`). -/
def CfiConvention.initialCfaOffset (cc : CfiConvention) : Int := cc.initialState.cfa

/-- The `DW_CFA_*` encoding of a CFI directive when the current CFA offset is `cfa`
(`startproc`/`endproc` delimit FDEs and have none). A relative directive is encoded as the
absolute one it resolves to (`Cfi.resolve`), so none is dropped. Offsets are factored by the
convention's data alignment factor; a factored register offset or CFA offset that is negative
takes the `_sf` form. -/
def cfaOp (cc : CfiConvention) (cfa : Int) (d : CfiDirective) : List UInt8 :=
  match Cfi.resolve cfa d with
  -- A resolved directive is absolute (`Cfi.resolve_isRelative`): no relative form here.
  | .startproc | .endproc | .adjustCfaOffset _ | .relOffset .. => []
  | .defCfa r o =>
    if o ≥ 0 then 0x0c :: uleb r ++ uleb o.toNat else 0x12 :: uleb r ++ sleb (o / cc.dataAlign)
  | .defCfaRegister r => 0x0d :: uleb r
  | .defCfaOffset o => if o ≥ 0 then 0x0e :: uleb o.toNat else 0x13 :: sleb (o / cc.dataAlign)
  | .offset r o =>
    let f := o / cc.dataAlign
    if f ≥ 0 then
      if r < 64 then (0x80 + r).toUInt8 :: uleb f.toNat else 0x05 :: uleb r ++ uleb f.toNat
    else 0x11 :: uleb r ++ sleb f
  | .restore r => if r < 64 then [(0xc0 + r).toUInt8] else 0x06 :: uleb r
  | .rememberState => [0x0a]
  | .restoreState => [0x0b]
  | .negateRaState => [0x2d]

/-- The smallest `DW_CFA_advance_loc*` by `d` units of the code alignment factor; nothing for 0. -/
def advanceLoc (d : Nat) : List UInt8 :=
  if d = 0 then []
  else if d < 64 then [(0x40 + d).toUInt8]
  else if d < 256 then [0x02, d.toUInt8]
  else if d < 65536 then 0x03 :: le 2 d
  else 0x04 :: le 4 d

/-- The instructions of a FDE starting at `start`, for directives at the given offsets (in
increasing order, each a multiple of the code alignment factor from `start`), with the CFA
state `s` at its start (after its CIE's initial instructions): the relative directives are
resolved from it (`cfaOp`, tracking the state with `Cfi.step`). -/
def cfaOps (cc : CfiConvention) (start : Nat) (s : Cfi.State) (ops : List (Nat × CfiDirective)) :
    List UInt8 :=
  (ops.foldl (init := (start, s, (#[] : Array UInt8))) fun (loc, s, out) (off, d) =>
    (max loc off, Cfi.step s d,
      out ++ (advanceLoc ((off - loc) / cc.codeAlign)).toArray ++ (cfaOp cc s.cfa d).toArray)).2.2.toList

/-- One procedure's CFI: its section, its start and end offsets, and its directives with their
offsets (`startproc`/`endproc` excluded). -/
structure Fde where
  sec : String
  start : Nat
  stop : Nat
  ops : List (Nat × CfiDirective)
  /-- How many of `ops` come before the procedure's first alignment item to `2 ^ k`, `k ≥ 1`,
  if it has one. `as` starts a new fragment at such an alignment, even one that adds no bytes,
  and moves into the CIE only directives before it (`.p2align 0` starts none). -/
  beforeAlign : Option Nat := none
  deriving Inhabited

/-- A procedure with its relative directives resolved to the absolute ones `as` writes
(`Cfi.resolveOps`, from the convention's initial CFA offset). The positions, and so
`beforeAlign`, are kept. -/
def Fde.resolve (cc : CfiConvention) (f : Fde) : Fde :=
  { f with ops := Cfi.resolveOps cc.initialCfaOffset f.ops }

/-- The offset of a directive that `cfaOp` factors by the data alignment factor: a register's
save offset, and a negative CFA offset. -/
def factoredOffset : CfiDirective → Option Int
  | .offset _ o => some o
  | .defCfa _ o | .defCfaOffset o => if o < 0 then some o else none
  | _ => none

/-- Whether `d` is a factored offset (`factoredOffset`) that is not a multiple of the data
alignment factor `cc.dataAlign`. -/
def CfiConvention.badData (cc : CfiConvention) (d : CfiDirective) : Bool :=
  match factoredOffset d with
  | some o => o % cc.dataAlign != 0
  | none => false

/-- The depth of the CFA state stack after `ds` from depth `depth`, or why it cannot be
tracked: a `DW_CFA_restore_state` with nothing remembered (`.cfi_restore_state` without a
`.cfi_remember_state` before it), which an unwinder cannot execute. -/
def stateDepth (depth : Nat) : List CfiDirective → Except CfiDirective Nat
  | [] => .ok depth
  | .rememberState :: ds => stateDepth (depth + 1) ds
  | .restoreState :: ds => if depth == 0 then .error .restoreState else stateDepth (depth - 1) ds
  | _ :: ds => stateDepth depth ds

/-- Why a directive is not one the convention's return-address signing state allows, if it is
not: `DW_CFA_AARCH64_negate_ra_state` without that state (`raStateReg = none`), or any other
rule for its column, which AADWARF64 does not let a sequence mix with the toggle (and which
`.cfi_negate_ra_state`'s row model does not track). -/
def CfiConvention.raIssue (cc : CfiConvention) (d : CfiDirective) : Option String :=
  if d == .negateRaState && cc.raStateReg.isNone then
    some "a DW_CFA_AARCH64_negate_ra_state on a machine without the return-address signing state"
  else if let some c := cc.raStateReg then
    if d.regs.contains c then
      some (s!"the CFI directive {repr d} gives a rule for the return-address signing " ++
        s!"state's column {c}")
    else none
  else none

/-- Why the CIE cannot encode the convention `cc` exactly, if it cannot: a code alignment
factor of 0 (advances are divided by it) or a data alignment factor of 0 (factored offsets
are); a return address column that does not fit version 1's one-byte field (below 256); or
an initial instruction that is a `startproc`/`endproc` (which have no encoding), a
`restore_state` with nothing remembered, a factored offset that is not a multiple of the
data alignment factor, a `negate_ra_state` (a procedure starts with its return address
unsigned, as `as` keeps the toggle in the FDE) or a rule for the signing state's column
(`raIssue`). (The augmentation `"zR"` and the FDE pointer encoding `0x1b` are
constants of the writer, not the convention's; register numbers and CFA offsets are LEB128,
which holds any.) -/
def CfiConvention.issue (cc : CfiConvention) : Option String :=
  if cc.codeAlign == 0 then some "the CFI convention's code alignment factor is 0"
  else if cc.dataAlign == 0 then some "the CFI convention's data alignment factor is 0"
  else if cc.raColumn ≥ 256 then
    some s!"the CFI convention's return address column {cc.raColumn} does not fit the CIE's one-byte field (version 1)"
  else if cc.initial.any (fun d => d == .startproc || d == .endproc) then
    some "the CIE's initial instructions include a .cfi_startproc or .cfi_endproc"
  else if let .error _ := stateDepth 0 cc.initial then
    some "the CIE's initial instructions restore a state nothing remembered"
  else if let some d := (Cfi.resolveFrom { cfa := 0 } cc.initial).find? cc.badData then
    some s!"the CIE's initial instruction {repr d} has an offset that is not a multiple of the data alignment factor {cc.dataAlign}"
  else if cc.initial.contains .negateRaState then
    some ("the CIE's initial instructions toggle the return-address signing state " ++
      "(a procedure starts unsigned)")
  else if let some e := cc.initial.findSome? cc.raIssue then
    some s!"the CIE's initial instructions: {e}"
  else none

/-- Why a procedure's CFI cannot be encoded exactly under the convention `cc`, if it cannot:
the convention's own issue (`CfiConvention.issue`); a procedure ending before it starts, or
whose size does not fit the FDE's 4-byte address range (the CIE's `DW_EH_PE_sdata4` makes it
a signed 4-byte value: below `2 ^ 31`); a directive before the procedure's start, before the
directive preceding it or after the procedure's end; a directive whose distance from the
start is not a multiple of the code alignment factor; a factored offset (`factoredOffset`)
that is not a multiple of the data alignment factor, a relative directive checked as the
absolute one it resolves to (`Fde.resolve`); a `startproc`/`endproc` among the directives
(they delimit the FDE and have no encoding); a `restore_state` with nothing remembered
since the procedure's start (or in the CIE's initial instructions), which an unwinder cannot
execute; or a directive the return-address signing state does not allow (`raIssue`). `cfaOps`
would otherwise round, drop or pass them on, and the unwind rules would silently differ from
the directives. -/
def fdeIssue (cc : CfiConvention) (f : Fde) : Option String :=
  if let some e := cc.issue then some e
  else if f.stop < f.start then
    some s!"{f.sec}+{f.start}: a procedure ending before it starts (at {f.stop})"
  else if f.stop - f.start ≥ 2 ^ 31 then
    some s!"{f.sec}+{f.start}: a procedure of {f.stop - f.start} bytes, more than the FDE's signed 4-byte (sdata4) address range holds"
  else
  let rec go (loc depth : Nat) : List (Nat × CfiDirective) → Option String
    | [] => none
    | (off, d) :: rest =>
      if off < loc then
        some s!"{f.sec}+{off}: a CFI directive before the previous one (at {loc})"
      else if off > f.stop then
        some s!"{f.sec}+{off}: a CFI directive after the procedure's end (at {f.stop})"
      else if (off - f.start) % cc.codeAlign != 0 then
        some s!"{f.sec}+{off}: a CFI directive {off - f.start} bytes after the procedure's start, not a multiple of the code alignment factor {cc.codeAlign}"
      else if cc.badData d then
        some s!"{f.sec}+{off}: the CFI directive {repr d} has an offset that is not a multiple of the data alignment factor {cc.dataAlign}"
      else if d == .startproc || d == .endproc then
        some s!"{f.sec}+{off}: a {repr d} among a procedure's CFI directives"
      else if let some e := cc.raIssue d then some s!"{f.sec}+{off}: {e}"
      else match stateDepth depth [d] with
        | .ok depth => go off depth rest
        | .error _ => some s!"{f.sec}+{off}: a .cfi_restore_state with no state remembered"
  -- The directives as `as` writes them, the relative ones resolved (`Fde.resolve`), from the
  -- state stack the CIE's initial instructions leave.
  go f.start ((stateDepth 0 cc.initial).toOption.getD 0) (f.resolve cc).ops

/-- Whether `as` may move a directive at a procedure's start into its CIE's initial
instructions: every directive but `remember_state`/`restore_state` and `negate_ra_state`
(`as` 2.46 on AArch64 keeps a leading `.cfi_negate_ra_state` in the FDE, and procedures with
and without one share the CIE: black box). -/
def foldable : CfiDirective → Bool
  | .rememberState | .restoreState | .negateRaState | .startproc | .endproc => false
  | _ => true

/-- The CFA state after a CIE's initial instructions: the convention's
(`CfiConvention.initialState`), then `extra`. -/
def cieState (cc : CfiConvention) (extra : List CfiDirective) : Cfi.State :=
  extra.foldl Cfi.step cc.initialState

/-- A CIE with the convention's initial instructions followed by `extra` (see the module
documentation), padded to 4 bytes. Relative directives are resolved from the state the
instructions before them leave (`extra`'s from the convention's initial state). -/
def cie (cc : CfiConvention) (extra : List CfiDirective := []) : ByteArray :=
  let body : List UInt8 :=
    le 4 0 ++                     -- CIE id
    [1] ++                        -- version
    [0x7a, 0x52, 0] ++            -- augmentation "zR"
    uleb cc.codeAlign ++          -- code alignment factor
    sleb cc.dataAlign ++          -- data alignment factor
    [cc.raColumn.toUInt8] ++      -- return address register (a byte in version 1)
    uleb 1 ++ [0x1b] ++           -- augmentation data: FDE pointer encoding pcrel|sdata4
    ((cc.initial ++ extra).foldl (init := (({ cfa := 0 } : Cfi.State), (#[] : Array UInt8)))
      fun (s, out) d => (Cfi.step s d, out ++ (cfaOp cc s.cfa d).toArray)).2.toList
  let len := alignUp (body.length + 4) 4 - 4
  (ByteArray.empty.pushLe 4 len).pushList (body ++ List.replicate (len - body.length) 0)

/-- The CIE a procedure uses, as `as` chooses it: its leading directives are those at its
start offset before the first one `foldable` rejects and before any alignment item. The most recently written CIE whose
extra initial instructions are a prefix of them is used, else a new CIE whose extra
instructions are all of them follows. The directives the CIE holds are left out of the FDE.
Returns the CIE (its offset if it exists, or its extra instructions if it is new) and the
FDE's remaining directives. -/
def chooseCie (cies : List (Nat × List CfiDirective)) (f : Fde) :
    (Option Nat × List CfiDirective) × List (Nat × CfiDirective) :=
  let early := match f.beforeAlign with | some n => f.ops.take n | none => f.ops
  let lead := (early.takeWhile fun (off, d) => off == f.start && foldable d).map (·.2)
  match cies.find? fun (_, e) => e.isPrefixOf lead with
  | some (at_, e) => ((some at_, e), f.ops.drop e.length)
  | none => ((none, lead), f.ops.drop lead.length)

/-- `.eh_frame` for the given procedures (none: no section), under the convention `cc`,
**unchecked**: CFI that `fdeIssue` rejects is silently rounded (`cfaOps` divides by the
factors). Only for procedures already validated; `ehFrame` is the checked entry point. -/
def ehFrameUnchecked (cc : CfiConvention) (fdes : List Fde) : Option DebugSection :=
  if fdes.isEmpty then none else
  let last := fdes.length - 1
  -- The CIEs written so far, most recent first: offset and extra initial instructions.
  let init := (ByteArray.empty, (#[] : Array Reloc), ([] : List (Nat × List CfiDirective)))
  let (data, relocs, _) := fdes.zipIdx.foldl (init := init) fun (out, rs, cies) (f, i) =>
    -- `as` resolves the relative directives before it chooses the CIE (it compares the absolute
    -- forms).
    let f := f.resolve cc
    let ((known, extra), ops) := chooseCie cies f
    let (out, cieAt, cies) := match known with
      | some at_ => (out, at_, cies)
      | none => (out ++ cie cc extra, out.size, (out.size, extra) :: cies)
    let at_ := out.size
    -- Augmentation data length 0, then the program (from the state the CIE leaves).
    let insns := [0] ++ cfaOps cc f.start (cieState cc extra) ops
    let bodyLen := 4 + 4 + 4 + insns.length    -- CIE pointer, initial location, range
    -- Padded to 4 bytes, the last to the section's alignment, 8.
    let len := if i == last then alignUp (at_ + bodyLen + 4) 8 - at_ - 4
      else alignUp (bodyLen + 4) 4 - 4
    let out := out.pushLe 4 len
    let out := out.pushLe 4 (at_ + 4 - cieAt)  -- back to the CIE
    let rs := rs.push { offset := out.size, type := cc.pcrel32, target := .sec f.sec,
                        addend := f.start }
    let out := out.pushLe 4 0
    let out := out.pushLe 4 (f.stop - f.start)
    let out := out.pushList insns
    (out.pushN (len - bodyLen), rs, cies)
  some { name := ".eh_frame", flags := shfAlloc, addralign := 8, data, relocs }

/-- `.eh_frame` for the given procedures (none: no section), under the convention `cc`: an
error, the first procedure's `fdeIssue`, if the convention cannot encode some procedure's CFI
exactly. -/
def ehFrame (cc : CfiConvention) (fdes : List Fde) : Except String (Option DebugSection) :=
  match fdes.findSome? (fdeIssue cc) with
  | some e => .error e
  | none => .ok (ehFrameUnchecked cc fdes)

/-! ## Line information -/

/-- A line row: at offset `addr` of its section, the source position `file:line:col`. -/
structure Row where
  addr : Nat
  file : Nat
  line : Nat
  col : Nat
  deriving Inhabited, Repr

/-- The rows of one code section, and the section's size. -/
structure Sequence where
  sec : String
  size : Nat
  rows : List Row
  deriving Inhabited

/-- `name` split at its last `/`: the directory and the file name. Without a `/`, or with only a
leading one (`/root.c`), there is no directory and the name is kept whole, as `as` does (an
empty directory name would end the directory table). -/
def splitPath (name : String) : Option String × String :=
  let cs := name.toList
  match cs.reverse.findIdx? (· == '/') with
  | none => (none, name)
  | some k =>
    let i := cs.length - 1 - k
    if i = 0 then (none, name)
    else (some (String.ofList (cs.take i)), String.ofList (cs.drop (i + 1)))

#guard splitPath "/root.c" == (none, "/root.c") && splitPath "//x.c" == (some "/", "x.c") &&
  splitPath "a//b.c" == (some "a/", "b.c") && splitPath "x.c" == (none, "x.c")

/-- The line program parameters (see the module documentation). -/
def lineBase : Int := -5
def lineRange : Nat := 14
def opcodeBase : Nat := 13

/-- The opcodes moving from line `l` and address `a` to a row at `l'` and `a'` (the row is
appended), chosen as `as` chooses them: a line step outside the special opcodes' range is a
`DW_LNS_advance_line` first; no step at all is `DW_LNS_copy`; otherwise a special opcode,
or `DW_LNS_const_add_pc` and a special opcode, or `DW_LNS_advance_pc` and a special opcode
for the line step (`DW_LNS_copy` if the line was already advanced). -/
def advanceRow (l l' a a' : Nat) : List UInt8 :=
  let dl : Int := (l' : Int) - l
  let da := a' - a
  let advanced := !(lineBase ≤ dl ∧ dl < lineBase + lineRange)
  let (pre, dl) := if advanced then (0x03 :: sleb dl, 0) else ([], dl)
  let adj := (dl - lineBase).toNat
  let special (da : Nat) := adj + lineRange * da + opcodeBase
  -- `DW_LNS_const_add_pc` advances by the address step of special opcode 255.
  let constPc := (255 - opcodeBase) / lineRange
  if dl = 0 ∧ da = 0 then pre ++ [0x01]
  else if special da ≤ 255 then pre ++ [(special da).toUInt8]
  else if constPc ≤ da ∧ special (da - constPc) ≤ 255 then
    pre ++ [0x08, (special (da - constPc)).toUInt8]
  else pre ++ 0x02 :: uleb da ++ [if advanced then 0x01 else (special 0).toUInt8]

/-- The line program of one sequence, from the section's start: its bytes and the offset of
the `DW_LNE_set_address` operand. -/
def lineProgram (s : Sequence) : List UInt8 × Nat := Id.run do
  let mut out : List UInt8 := []
  let mut file := 1
  let mut line := 1
  let mut col := 0
  let mut addr := 0
  let mut addrAt := 0
  let mut first := true
  for r in s.rows do
    if r.file != file then out := out ++ 0x04 :: uleb r.file; file := r.file
    if r.col != col then out := out ++ 0x05 :: uleb r.col; col := r.col
    if first then
      addrAt := out.length + 3
      out := out ++ [0x00, 9, 0x02] ++ le 8 0
      addr := r.addr
      first := false
    out := out ++ advanceRow line r.line addr r.addr
    line := r.line
    addr := r.addr
  -- To the section's end (`DW_LNS_const_add_pc` when it is exactly that step, as `as` does).
  if s.size = addr + (255 - opcodeBase) / lineRange then out := out ++ [0x08]
  else if s.size > addr then out := out ++ 0x02 :: uleb (s.size - addr)
  return (out ++ [0x00, 1, 0x01], addrAt)

/-- `.debug_line` for the files and sequences. -/
def debugLine (r : DebugRelocs) (files : List String) (seqs : List Sequence) : DebugSection :=
    Id.run do
  let split := files.map splitPath
  let dirs := split.foldl (init := (#[] : Array String)) fun ds (d, _) =>
    match d with
    | some d => if ds.contains d then ds else ds.push d
    | none => ds
  let dirIndex (d : Option String) : Nat := match d with
    | some d => (dirs.findIdx? (· == d)).map (· + 1) |>.getD 0
    | none => 0
  let mut hdr : List UInt8 := [1, 1, (lineBase % 256).toNat.toUInt8, lineRange.toUInt8,
    opcodeBase.toUInt8, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]
  for d in dirs do hdr := hdr ++ d.toUTF8.toList ++ [0]
  hdr := hdr ++ [0]
  for (d, n) in split do hdr := hdr ++ n.toUTF8.toList ++ [0] ++ uleb (dirIndex d) ++ [0, 0]
  hdr := hdr ++ [0]
  -- unit_length (4), version (2), header_length (4), then the header and the programs.
  let progStart := 4 + 2 + 4 + hdr.length
  let mut prog : List UInt8 := []
  let mut relocs : Array Reloc := #[]
  for s in seqs do
    let (bs, at_) := lineProgram s
    let first := s.rows.head?.map (·.addr) |>.getD 0
    relocs := relocs.push { offset := progStart + prog.length + at_, type := r.abs64,
                            target := .sec s.sec, addend := first }
    prog := prog ++ bs
  let data := ByteArray.empty.pushLe 4 (2 + 4 + hdr.length + prog.length)
  let data := ((data.pushLe 2 3).pushLe 4 hdr.length).pushList (hdr ++ prog)
  return { name := ".debug_line", data, relocs }

/-- The producer named in the compilation unit. -/
def producer : String := "lean-verified-asm"

/-- `DW_LANG_Mips_Assembler`. -/
def langAssembler : Nat := 0x8001

/-- The compilation unit and its tables (see the module documentation), for the code
sections `ranges` (name and size, at least one) whose lines `.debug_line` describes. -/
def compileUnit (r : DebugRelocs) (name : String) (compDir : Option String)
    (ranges : List (String × Nat)) : List DebugSection := Id.run do
  -- `.debug_str`: the name, the directory, the producer.
  let strs := [name] ++ compDir.toList ++ [producer]
  let (str, strOffs) := strs.foldl (init := (ByteArray.empty, (#[] : Array Nat)))
    fun (b, os) s => (b.pushCStr s, os.push b.size)
  let multi := ranges.length > 1
  -- The abbreviation of the unit: attribute and form pairs (DW_FORM_data4 6, addr 1,
  -- strp 0x0e, data2 5).
  let attrs : List (Nat × Nat) :=
    [(0x10, 6)] ++ (if multi then [(0x55, 6)] else [(0x11, 1), (0x12, 1)]) ++
    [(0x03, 0x0e)] ++ (if compDir.isSome then [(0x1b, 0x0e)] else []) ++
    [(0x25, 0x0e), (0x13, 5)]
  let abbr := ByteArray.empty.pushList <|
    [1, 0x11, 0] ++ attrs.flatMap (fun (a, f) => uleb a ++ uleb f) ++ [0, 0, 0]
  -- `.debug_info`: unit header, then the DIE.
  let mut info := ByteArray.empty.pushN 4
  info := info.pushLe 2 3
  let abbrevRel : Reloc :=
    { offset := info.size, type := r.abs32, target := .sec ".debug_abbrev", addend := 0 }
  let mut infoRel : Array Reloc := #[abbrevRel]
  info := (info.pushLe 4 0).push 8
  info := info.push 1
  infoRel := infoRel.push { offset := info.size, type := r.abs32, target := .sec ".debug_line",
                            addend := 0 }
  info := info.pushLe 4 0
  if multi then
    infoRel := infoRel.push { offset := info.size, type := r.abs32, target := .sec ".debug_ranges",
                              addend := 0 }
    info := info.pushLe 4 0
  else
    let (s, size) := ranges.headD ("", 0)
    infoRel := infoRel.push { offset := info.size, type := r.abs64, target := .sec s, addend := 0 }
    info := info.pushLe 8 0
    infoRel := infoRel.push { offset := info.size, type := r.abs64, target := .sec s,
                              addend := size }
    info := info.pushLe 8 0
  for o in strOffs do
    infoRel := infoRel.push { offset := info.size, type := r.abs32, target := .sec ".debug_str",
                              addend := o }
    info := info.pushLe 4 0
  info := info.pushLe 2 langAssembler
  let len := info.size - 4
  info := (ByteArray.empty.pushLe 4 len) ++ info.extract 4 info.size
  -- `.debug_aranges`: header (12 bytes), padding to 16, (address, length) pairs, terminator.
  let mut ar := ByteArray.empty.pushN 4
  ar := ar.pushLe 2 2
  let infoRef : Reloc :=
    { offset := ar.size, type := r.abs32, target := .sec ".debug_info", addend := 0 }
  let mut arRel : Array Reloc := #[infoRef]
  ar := ((ar.pushLe 4 0).push 8).push 0
  ar := ar.pushN 4
  for (s, size) in ranges do
    arRel := arRel.push { offset := ar.size, type := r.abs64, target := .sec s, addend := 0 }
    ar := (ar.pushLe 8 0).pushLe 8 size
  ar := ar.pushN 16
  ar := (ByteArray.empty.pushLe 4 (ar.size - 4)) ++ ar.extract 4 ar.size
  let base : List DebugSection :=
    [{ name := ".debug_info", data := info, relocs := infoRel },
     { name := ".debug_abbrev", data := abbr },
     { name := ".debug_aranges", addralign := 16, data := ar, relocs := arRel },
     { name := ".debug_str", flags := shfMerge ||| shfStrings, entsize := 1, data := str }]
  if !multi then return base
  -- `.debug_ranges`: a base address selection entry (base 0), the pairs, the terminator.
  let mut rg := ByteArray.empty.pushLe 8 (-1)
  rg := rg.pushLe 8 0
  let mut rgRel : Array Reloc := #[]
  for (s, size) in ranges do
    rgRel := rgRel.push { offset := rg.size, type := r.abs64, target := .sec s, addend := 0 }
    rg := rg.pushLe 8 0
    rgRel := rgRel.push { offset := rg.size, type := r.abs64, target := .sec s, addend := size }
    rg := rg.pushLe 8 0
  rg := rg.pushN 16
  return base ++ [{ name := ".debug_ranges", addralign := 16, data := rg, relocs := rgRel }]

/-- Every line-information section: `.debug_line` and the compilation unit; nothing when no
section has a row. -/
def lineSections (r : DebugRelocs) (files : List String) (compDir : Option String)
    (seqs : List Sequence) : List DebugSection :=
  let seqs := seqs.filter (!·.rows.isEmpty)
  if seqs.isEmpty then [] else
  debugLine r files seqs ::
    compileUnit r (files.head?.getD "") compDir (seqs.map fun s => (s.sec, s.size))

end VerifiedAsm.Elf
