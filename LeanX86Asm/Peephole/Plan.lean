/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import LeanX86Asm.Peephole.Basic
public import Std.Data.HashSet.Lemmas
public import Std.Data.HashMap

/-!
# Peephole: kinds, windows, liveness and plans

The pass works on a Kraken program (a list of directives) at a time. Every directive gets a
`Kind` from `classify`:

* a label;
* `run i`: an instruction the pass understands (`RInstr`);
* `jcc cc l` and `jmp l`: a conditional or direct jump to a label `l` *of the program*;
* `stop`: everything else: `call`, `ret`, indirect jumps, jumps out of the program, memory
  accesses, instructions that read a code address (`%rip`, labels, `.`), data, and every
  instruction the pass does not model.

The observation relation compares states at stops (`docs/ASM.md`, "The peephole pass"). The
pass rewrites *windows*: short runs of non-label, non-stop directives, replaced by other such
directives (`Block.rw`). `Win ks s e t` is the run of a window: from `s` it reaches the exit `e`
(falling through, or a jump to a label) in state `t`.

**Flag liveness** is computed by an untrusted fixed point (`Peephole.Planner`), and *checked*:
`Plan.ok` verifies at every index the constraint `liveAt`, which the proofs use. Flags are
tracked one by one, AF and PF included. At a stop every flag is live, except at a `call` to one
of `Config.abiCallees` and, when `Config.abiRet` is set, at a `ret`: the System V ABI gives the
status flags no role across calls and returns (psABI 3.2.1, "The direction flag DF ... must be
clear on function entry and return. Other user flags have no specified role in the standard
calling sequence and are not preserved across calls"), so the observation relation then ignores
them there. Which calls and returns follow the ABI is decided on the whole program
(`Peephole.optimiseProgram`): calls to global or external functions, and returns from global
functions; a Kraken program on its own gets none of them by default.
-/

@[expose] public section

namespace LeanX86Asm.Peephole



/-! ## Configuration -/

/-- What the pass may assume and do. -/
structure Config where
  /-- Use the System V ABI's rule for the status flags (`Peephole.optimiseProgram` turns it into
  `abiCallees` and `abiRet` for each chunk; see the module documentation). -/
  abiFlags : Bool := true
  /-- The callees at whose `call` the status flags are dead (a hash set: a chunk may call many). -/
  abiCallees : Std.HashSet Label := {}
  /-- The status flags are dead at every `ret`. -/
  abiRet : Bool := false
  /-- Also apply the size rules (`add $1`/`sub $1` to `inc`/`dec`). -/
  size : Bool := false
  deriving Inhabited

instance : Repr Config where
  reprPrec c _ := .text s!"\{ abiFlags := {c.abiFlags}, abiCallees := {c.abiCallees.toList}, \
    abiRet := {c.abiRet}, size := {c.size} }"

/-! ## Kinds -/

/-- What the pass sees at a directive (see the module documentation). -/
inductive Kind where
  | label (l : Label)
  | run (i : RInstr)
  | jcc (cc : CondCode) (l : Label)
  | jmp (l : Label)
  | stop
  deriving DecidableEq, Repr

/-- The direct `jmp l`. -/
def jmpInstr (l : Label) : Instr :=
  .regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction)) false) false

/-- `jcc l`. -/
def jccInstr (cc : CondCode) (l : Label) : Instr := .regular .W64 .W64 (.jcc cc l) false

/-- The directive a (non-stop) kind stands for. -/
def Kind.toDirective : Kind → Directive
  | .label l => .label l
  | .run i => .instr i.toInstr
  | .jcc cc l => .instr (jccInstr cc l)
  | .jmp l => .instr (jmpInstr l)
  | .stop => .byteArray ByteArray.empty

/-- A kind that may appear in a window: neither a label nor a stop. -/
def Kind.inWindow : Kind → Bool
  | .run _ | .jcc .. | .jmp _ => true
  | .label _ | .stop => false

/-- The label a jump kind jumps to. -/
def Kind.target : Kind → Option Label
  | .jcc _ l | .jmp l => some l
  | _ => none

/-- A source operand the pass understands. -/
def srcOf {w : Width} : Operand w → Option (Src w)
  | .regOrMem (.reg r) => some (.reg r)
  | .imm (.int64 n) => some (.imm n)
  | _ => none

/-- A candidate for `recognise` (not trusted: `recognise` keeps it only if it stands for the
instruction). -/
def candidate : Instr → Option RInstr
  | .regular .W64 w op false =>
    match op with
    | .mov (.reg d) src => (srcOf src).map (.mov w d)
    | .add (.reg d) src => (srcOf src).map (.alu .add w d)
    | .sub (.reg d) src => (srcOf src).map (.alu .sub w d)
    | .and (.reg d) src => (srcOf src).map (.alu .and w d)
    | .or (.reg d) src => (srcOf src).map (.alu .or w d)
    | .xor (.reg d) src => (srcOf src).map (.alu .xor w d)
    | .cmp (.reg d) src => (srcOf src).map (.alu .cmp w d)
    | .test (.reg d) src => (srcOf src).map (.alu .test w d)
    | .inc (.reg d) => some (.inc w d)
    | .dec (.reg d) => some (.dec w d)
    | .lea d { base := some (.reg b), idx, disp := .int64 k, seg := none } =>
      some (.lea w d b (idx.map fun i => (i.reg, i.scale)) k)
    | .shl (.reg d) (.imm8 (.int64 n)) => some (.shl w d n)
    | .nop n => if w == .W64 then some (.nop n) else none
    | .endbr64 => if w == .W64 then some .endbr else none
    | _ => none
  | _ => none

/-- The recognised instruction, if `i` is one (checked: the candidate must stand for `i`). -/
def recognise (i : Instr) : Option RInstr :=
  (candidate i).filter fun r => r.toInstr == i

theorem recognise_sound {i : Instr} {r : RInstr} (h : recognise i = some r) : r.toInstr = i := by
  simp only [recognise, Option.filter_eq_some_iff] at h
  exact beq_iff_eq.mp h.2

/-- **The kind of a directive.** `mem l` says whether `l` is a label of the program. -/
def classify (mem : Label → Bool) : Directive → Kind
  | .label l => .label l
  | .instr i =>
    match recognise i with
    | some r => .run r
    | none =>
      match i with
      | .regular .W64 .W64 (.jcc cc l) false => if mem l then .jcc cc l else .stop
      | .regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction)) false)
          false => if mem l then .jmp l else .stop
      | _ => .stop
  | _ => .stop

theorem classify_label {mem : Label → Bool} {d : Directive} {l : Label}
    (h : classify mem d = .label l) : d = .label l := by
  unfold classify at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · split at h <;> (try split at h) <;> cases h
  · cases h

theorem classify_run {mem : Label → Bool} {d : Directive} {i : RInstr}
    (h : classify mem d = .run i) : d = .instr i.toInstr := by
  unfold classify at h
  split at h
  · cases h
  · split at h
    · cases h; rw [recognise_sound ‹_›]
    · split at h <;> (try split at h) <;> cases h
  · cases h

theorem classify_jcc {mem : Label → Bool} {d : Directive} {cc : CondCode} {l : Label}
    (h : classify mem d = .jcc cc l) : d = .instr (jccInstr cc l) ∧ mem l = true := by
  unfold classify at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h; exact ⟨rfl, ‹_›⟩
        · cases h
      · split at h <;> cases h
      · cases h
  · cases h

theorem classify_jmp {mem : Label → Bool} {d : Directive} {l : Label}
    (h : classify mem d = .jmp l) : d = .instr (jmpInstr l) ∧ mem l = true := by
  unfold classify at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h <;> cases h
      · split at h
        · cases h; exact ⟨rfl, ‹_›⟩
        · cases h
      · cases h
  · cases h

/-- The directive of a non-stop kind is the directive classified. -/
theorem classify_toDirective {mem : Label → Bool} {d : Directive} {k : Kind}
    (h : classify mem d = k) (hk : k ≠ .stop) : k.toDirective = d := by
  cases k with
  | label l => exact (classify_label h).symm
  | run i => exact (classify_run h).symm
  | jcc cc l => exact (classify_jcc h).1.symm
  | jmp l => exact (classify_jmp h).1.symm
  | stop => exact absurd rfl hk

/-- The labels of a program, as a set. -/
def labelSet (p : _root_.Program) : Std.HashSet Label := Std.HashSet.ofList (Kraken.Program.labels p)

theorem labelSet_contains (p : _root_.Program) (l : Label) :
    (labelSet p).contains l = (Kraken.Program.labels p).contains l := by
  simp [labelSet]

/-- **The stops of a program**: the directives `classify` calls `stop`. The pass's theorem is
about runs that stop at the first of them. -/
def isStop (p : _root_.Program) (d : Directive) : Bool :=
  classify (labelSet p).contains d == .stop

/-! ## Windows -/

/-- How a window is left. -/
inductive Exit where
  | fall
  | jump (l : Label)
  deriving DecidableEq, Repr

/-- `Win ks s e t`: running the window `ks` from `s` can leave it by `e` in state `t`. -/
inductive Win : List Kind → MachineData → Exit → MachineData → Prop where
  | nil (s : MachineData) : Win [] s .fall s
  | run {i : RInstr} {ks : List Kind} {s : MachineData} {e : Exit} {t : MachineData}
      (x : StatusFlags) : Win ks (i.run s x) e t → Win (.run i :: ks) s e t
  | jccTaken {cc : CondCode} {l : Label} {ks : List Kind} {s : MachineData} :
      cc.interp s.status = true → Win (.jcc cc l :: ks) s (.jump l) s
  | jccFall {cc : CondCode} {l : Label} {ks : List Kind} {s : MachineData} {e : Exit}
      {t : MachineData} :
      cc.interp s.status = false → Win ks s e t → Win (.jcc cc l :: ks) s e t
  | jmp {l : Label} {ks : List Kind} {s : MachineData} : Win (.jmp l :: ks) s (.jump l) s

/-! ## Liveness -/

/-- The label a call through its GOT slot names (`*l@GOTPCREL(%rip)`, at the 64-bit address
size: `CodeModel.call`'s form for a preemptible or nullable name; its target is `l`'s binding,
as for `l@PLT`). -/
def gotSlot? (aw : Width) : RelRegOrMem → Option Label
  | .mem a =>
    match a.disp with
    | .sub (.sym .got l) .after_current_instruction =>
      if aw == .W64 && a.base == some RegOrRip.rip && a.idx.isNone && a.seg.isNone then some l
      else none
    | _ => none
  | _ => none

/-- The label a `call` names: direct (`call l`, `call l@PLT`) or through its GOT slot
(`call *l@GOTPCREL(%rip)`, `gotSlot?`). -/
def callTarget? : Instr → Option Label
  | .regular _ _ (.call (.rel (.sub (.label l) .after_current_instruction)) _) _ => some l
  | .regular _ _ (.call (.rel (.sub (.sym .plt l) .after_current_instruction)) _) _ => some l
  | .regular aw _ (.call t _) _ => gotSlot? aw t
  | _ => none

/-- `ret`. -/
def isRet : Instr → Bool
  | .regular _ _ .ret _ => true
  | _ => false

/-- The flags live at a stop (see the module documentation). -/
def stopLive (cfg : Config) (d : Directive) : Flags :=
  match d with
  | .instr i =>
    if isRet i then (if cfg.abiRet then .none else .all) else
    match callTarget? i with
    | some l => if cfg.abiCallees.contains l then .none else .all
    | none => .all
  | _ => .all

/-- **The liveness constraint** of a non-stop kind at index `k`, with `L` the live flags at every
index and `T l` those at the label `l`. -/
def KindLive (K : Kind) (Lk Lnext : Flags) (T : Label → Flags) : Bool :=
  match K with
  | .label _ => Lnext.sub Lk
  | .run i => (Lnext \ i.writes).sub Lk
  | .jcc cc l => (Flags.ofCond cc ∪ Lnext ∪ T l).sub Lk
  | .jmp l => (T l).sub Lk
  | .stop => true

/-- The flag liveness certificate: the live flags at every index (`Flags.all` beyond the
program, and at its end). -/
def liveAt (live : Array Flags) (n k : Nat) : Flags :=
  if k < n then live.getD k .all else .all

/-! ## Plans -/

/-- A block of a plan: a directive kept, or a window rewritten. -/
inductive Block where
  | keep (d : Directive)
  | rw (old new : List Kind)
  deriving Repr

/-- The directives a block replaces. -/
def Block.src : Block → List Directive
  | .keep d => [d]
  | .rw old _ => old.map Kind.toDirective

/-- The directives a block emits. -/
def Block.tgt : Block → List Directive
  | .keep d => [d]
  | .rw _ new => new.map Kind.toDirective

/-- A plan: the blocks, the live flags at every index of the original program, and the index of
every label. -/
structure Plan where
  blocks : List Block
  live : Array Flags
  index : Std.HashMap Label Nat

/-- The program a plan produces. -/
def Plan.output (pl : Plan) : _root_.Program := pl.blocks.flatMap Block.tgt

end LeanX86Asm.Peephole
