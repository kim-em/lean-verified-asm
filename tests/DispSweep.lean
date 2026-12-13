/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import ElfOut

/-!
# The displacement and `moffs` sweep

Every memory operand form whose length `as` might pick differently from the encoder: loads,
stores, `lea` into 16-, 32- and 64-bit registers, an immediate after the displacement, and
accumulator moves (the `moffs` forms), at 64- and 32-bit address sizes, with every base (none
with and without an index, `%rax`, `%rsp`, `%rbp`, `%r12`, `%r13`, `%rip`), every displacement
at the boundaries of the `disp8`, `disp32` and narrowing ranges (written signed and unsigned),
and symbolic displacements, with and without a `%fs:` override. (64-bit mode has no 16-bit
address size: `as` rejects `addr16` operands, and the encoder refuses them.)

Each instruction, followed by `ret`, is one program; those `Program.check` accepts (the
writer's precondition: it rejects, for instance, a `%rip`-relative symbol not written relative
to the instruction's end) are written by the object writer
(`Program.encodeObject`), which either accepts or refuses each. Writes to OUTDIR:

* `accepted.s` and `accepted.lxa.o`: every accepted instruction in one program, which the
  writer must accept too; `tests/elf/dispsweep.sh` checks that its `.text` is byte-identical
  to `as`'s and compares the objects (`tests/elf/compare.py --pairs`);
* `refused/N.s` and `refused/N.len`, for each refused one: its source and the length of the
  encoder's encoding (`-` when it cannot encode it); the script checks that `as` rejects the
  source or encodes the instruction with another length, so that the writer refuses only
  instructions whose length `as` would change.

Usage: `disp-sweep OUTDIR`.
-/

open LeanX86Asm Kraken.X64

namespace DispSweep

def ins (aw w : Width) (op : Operation w) : Item x86_64 := .instr (.regular aw w op false)

def solo (it : Item x86_64) : Program x86_64 where
  sections := [{ name := .text, items := [it, ins .W64 .W64 .ret] },
    { name := .data, items := [.label ".Ldat", .zero 8] }]
  symbols := []

/-- The constant displacements: around 0, the `disp8` and signed 32-bit bounds, and the
unsigned and negative spellings that narrow to them. -/
def values : List Int64 :=
  [0, 1, -1, 127, 128, -128, -129, 2147483647, -2147483648, 2147483648, -2147483649,
   4294967295, 4294967168, 4294967167, -4294967295, -4294967168, -4294967169, -4294967289]

def disps : List ConstExpr :=
  values.map .int64 ++ [.label ".Ldat", .add (.label ".Ldat") (.int64 4),
    -- the `%rip`-relative form of a symbol (`Program.check` rejects a bare one)
    .sub (.label ".Ldat") .after_current_instruction,
    .sub (.add (.label ".Ldat") (.int64 4)) .after_current_instruction]

def bases : List (Option RegOrRip × Option AddrIndex) :=
  [(none, none), (none, some ⟨.rcx, .W16⟩), (some (.reg .rax), none), (some (.reg .rsp), none),
   (some (.reg .rbp), none), (some (.reg .r12), none), (some (.reg .r13), none),
   (some (.reg .rax), some ⟨.rcx, .W64⟩), (some .rip, none)]

def r (x : Reg64) (w : Width) : Reg w := .low x w

/-- The instruction forms of a memory operand `a` at address size `aw`. -/
def forms (aw : Width) (a : AddrExpr) : List (Item x86_64) :=
  [ins aw .W32 (.mov (.reg (r .rcx .W32)) (.regOrMem (.mem a))),
   ins aw .W32 (.mov (.mem a) (.regOrMem (.reg (r .rcx .W32)))),
   ins aw .W32 (.lea (r .rcx .W32) a), ins aw .W16 (.lea (r .rcx .W16) a),
   ins aw .W64 (.lea (r .rcx .W64) a),
   ins aw .W32 (.add (.mem a) (.imm (.int64 1000))),
   ins aw .W32 (.mov (.reg (r .rax .W32)) (.regOrMem (.mem a))),
   ins aw .W32 (.mov (.mem a) (.regOrMem (.reg (r .rax .W32)))),
   ins aw .W8 (.mov (.reg (r .rax .W8)) (.regOrMem (.mem a))),
   ins aw .W16 (.mov (.mem a) (.regOrMem (.reg (r .rax .W16)))),
   ins aw .W64 (.mov (.reg (r .rax .W64)) (.regOrMem (.mem a)))]

def cases : List (Item x86_64) := Id.run do
  let mut out := []
  for aw in [Width.W64, .W32] do
    for (base, idx) in bases do
      for d in disps do
        for seg in [none, some Segment.fs] do
          -- The override only on absolute and symbolic operands, to keep the sweep small.
          if seg.isSome && !(base.isNone || d matches .label _) then continue
          out := out ++ forms aw { base, idx, disp := d, seg }
  return out

def main (args : List String) : IO UInt32 := do
  let some dir := args.head? | IO.eprintln "usage: disp-sweep OUTDIR"; return 2
  IO.FS.createDirAll (dir ++ "/refused")
  let mut acc : Array (Item x86_64) := #[]
  let mut nref := 0
  let mut unchecked := 0
  for it in cases do
    -- Only programs `Program.check` accepts (the writer's precondition).
    if (solo it).check != [] then
      unchecked := unchecked + 1
      continue
    match (solo it).encodeObject {} with
    | .ok _ => acc := acc.push it
    | .error e =>
      unless (e.splitOn "use the `as` path").length > 1 do
        IO.eprintln s!"disp-sweep: the writer failed without naming the `as` path: {e}"
        return 1
      let len := match it with
        | .instr i => match Elf.encodeAs i .near with
          | .ok f => toString f.bytes.length
          | .error _ => "-"
        | _ => "-"
      let base := s!"{dir}/refused/{nref}"
      IO.FS.writeFile (base ++ ".s") ((solo it).print {})
      IO.FS.writeFile (base ++ ".len") (len ++ "\n")
      nref := nref + 1
  let p := solo (.label ".Lstart")
  let p := { p with sections := p.sections.map fun s =>
    if s.name == .text then { s with items := acc.toList ++ s.items } else s }
  ElfOut.writeProgram s!"{dir}/accepted" p
  IO.println s!"disp-sweep: {cases.length} instructions, {unchecked} rejected by `check`, \
    {acc.size} accepted, {nref} refused"
  return 0

end DispSweep

def main (args : List String) : IO UInt32 := DispSweep.main args
