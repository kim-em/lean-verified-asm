/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Config
public import AArch64Asm.Encode.BitMask

/-!
# AArch64 frame geometry

The frame of a function with configuration `cfg`, entered with `sp = E` (16-byte aligned,
AAPCS64 "The stack"; `E` is also the CFA), from `E` down:

    E - G ... E                 the general-purpose save area of a variadic function:
                                x_NGRN ... x7, G = 8 × (8 − NGRN) bytes, ending at the CFA
    E - G - Sv ... E - G        the callee-saved registers (`saves`, in register order),
                                Sv = 8 × |saves| bytes
                                padding to a multiple of 16 (0 or 8 bytes)
    E - P ... E - P + 16        the frame record (x29, x30), if there is one
                                (in `onePush`, the record is at the bottom instead: see below)
    B + bodyBase ...            the body area: A_b bytes, the outgoing arguments at its bottom
                                (offset 0), the locals above them from `outPad` (`out` rounded
                                up to 16), and with a stack protector the canary, its top
                                8 bytes (`canaryOff = A_b − 8`)
    B                           sp in the body

`P` (at most 160) is the save-and-record area, `A_b` the body area rounded up to 16, and
`N = P + A_b` the frame. With realignment (an over-aligned slot), `sp` is rounded down to the
largest slot alignment `2 ^ k` after the record and the saves, so `B = alignDown (E − N) 2^k`
and a gap of `gap E` bytes lies between the body area and the save area.

There are five shapes (`Shape`, `shape`; `shape_spec` states their conditions):

| Shape | Condition | Prologue (sp moves) | B | Record | body base |
|---|---|---|---|---|---|
| `empty` | `N = 0` | nothing | E | — | B |
| `noRecord` | no record, `N > 0` | `sub sp, sp, #P`, `alloc A_b` | E − N | — | B |
| `onePush` | record, no realignment, no protector or dynamic area, no outgoing area, `N ≤ 504` | `stp x29, x30, [sp, #-N]!` | E − N | B | B + 16 |
| `twoStep` | record, no realignment, otherwise | `stp x29, x30, [sp, #-P]!`, `alloc A_b` | E − N | E − P | B |
| `realigned` | realignment | `stp x29, x30, [sp, #-P]!`, then x16 := sp − A_b (`Adjust.fromSp`, `mov x16, sp` when `A_b = 0`) and `and sp, x16, #-2^k` | alignDown (E − N) 2^k | E − P | B |

A function has a frame record when it has a frame pointer, makes calls or has a stack protector
(`record`): the plan's decision that non-leaf functions always save `x29` and `x30` as a pair,
and protected ones too, so that the failure call unwinds exactly. A dynamic area forces a frame
pointer (`fp`). Protected and dynamic frames are never `onePush` (`noOnePush`): there the record
is at `B`, below the body area, where a dynamic block overflowing upwards would reach the saved
`x30` with no canary in between (CVE-2023-4039's shape). The callee-saved
registers and the general-purpose save area are stored after the record push (or after
`sub sp, sp, #P`), at fixed offsets from `sp` (`storeDepth`), and `add x29, sp, #0` makes the
record the frame pointer when there is one.

`Geometry` (`geometry cfg`) holds every address the emitter (step 17.4), the CFI, `va_start`
(step 17.7) and the contracts (step 17.5) read, so none of them recomputes one. Its `prologue`
and `epilogue` are the instructions that move `sp` or set the frame pointer (`Step`), with the
CFA after each (`cfaAt`, `cfaLeaveAt`). Each step carries its operands, so the emitter lowers
the steps without going back to the configuration: `Adjust` gives how `sp` is moved by a
constant (one 12-bit immediate, a shifted immediate and a second one, or `movz`/`movk x16` and
an extended-register `sub`/`add`), and `Step.realign a k` the computation of `x16` and the
mask `-2^k`. The slot offsets are computed once, in one tail-recursive pass (`slotOffsets`,
indexed by slot; `Geometry.slotOff` and `layout` read it), and `geometry` computes every
quantity that walks the slots once (the largest alignment, `out`, `A_b`, the offset table and
the table of the outgoing-argument slots, `slotOut`),
and builds the shape, the steps and the record and CFA fields from those through `shapeOf`,
`prologueOf` and `epilogueOf`, which `FrameConfig.shape`, `prologue` and `epilogue` also use.
`Geometry.start` carries a variadic function's `Start`, for `va_start`. The geometry's
functions (`slotOff`, `slotOut`, `bodyFromE`, `gap`, `gpSlot`, `cfaAt`, `cfaLeaveAt`) close
over those values, so resolving every slot's address is linear.

Proved here, for every configuration:
* shapes and geometry: `shape_spec` and `geometry_spec`;
* slots: `slots_disjoint`, `slot_aligned`, `slot_within`, `slot_addr_aligned` (from `B`, for
  every 16-aligned `E`), `outgoing_first`, `slot_ge_out`;
* alignment: `A_b_mod16`, `P_mod16`, `steps_mod16`, and from them `prologue_aligned` and
  `epilogue_aligned` (the distance from `E` to `sp` is a multiple of 16 after every step, so `sp`
  is 16-byte aligned after every prologue and epilogue instruction, adjustments with no `sp`
  access included); `realign_aligned` for the realigned `sp`; `epilogue_returns` (the epilogue
  undoes the prologue exactly: no upward move passes the entry `sp`); `realign_step` (the
  realignment's operands, its mask an encodable logical immediate); `bodyBase_spec`;
* encodability: `push_imm_ok`, `save_offsets_ok`, `alloc_encodable`, `realignMask_encodable`;
* the extent: `gpSave_end` and `areas_disjoint` (the areas and the padding tile `[B, E)`);
* realignment: `realignGap_le`, `realignGap_max`;
* no wrap: `noWrap`;
* the outgoing area's room: `outPad_spec`, `slot_ge_outPad`, `out_slot_within`, `bodyParts`;
* protected and dynamic frames (step 21.2): `fp_spec`, `dynamic_fp`, `protector_record`,
  `noOnePush_shape`, `protected_shape`, `dynamic_shape`; the canary: `canary_top`,
  `slot_below_canary`, `outPad_le_canary`, `canary_aligned`, `canary_addr_aligned`,
  `canary_below_record`, `canary_between`, `canary_fp`, `canary_dyn`, `geometry_canaryOff`;
* the checks: `checkLayout_spec`, `check_spec`, `valid_layoutValid`.

Stack-clash probes (step 21.3): `descentSteps`, `probedDescent`, `headerProbe` and
`realignProbed`. What they touch is proved in `AArch64Asm.Frame.Proof.EnterTouches` (step 21.6).
-/

@[expose] public section
open VerifiedAsm.Frame

namespace AArch64Asm.Frame

/-- `x` rounded down to a multiple of `a`. -/
def alignDown (x a : Nat) : Nat := x - x % a

/-! ## Moving `sp` by a constant -/

/-- How a constant `n` is subtracted from or added to `sp`, in place (`Step.down`, `Step.up`):
* `none`: `n = 0`, nothing;
* `imm n`: `n < 2^12`, `sub sp, sp, #n` (or `add`);
* `shifted hi lo`: `n < 2^24`, `sub sp, sp, #hi, lsl #12`, then `sub sp, sp, #lo`, the second
  omitted when `lo = 0` (a deallocation runs them in reverse, with `add`);
* `reg n`: `movz`/`movk x16` (`movParts n`), then `sub sp, sp, x16, uxtx` (or `add`).

In the realignment (`Step.realign`) an `Adjust` computes `x16 := sp − n` instead, and is never
`none` (`fromSp`):
* `imm n`: `sub x16, sp, #n`, which for `n = 0` is `mov x16, sp`;
* `shifted hi lo`: `sub x16, sp, #hi, lsl #12`, then `sub x16, x16, #lo` unless `lo = 0`;
* `reg n`: `movz`/`movk x16` (`movParts n`), then `sub x16, sp, x16, uxtx`. -/
inductive Adjust where
  | none
  | imm (n : Nat)
  | shifted (hi lo : Nat)
  | reg (n : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Adjust

/-- The adjustment of `n` bytes. -/
def of (n : Nat) : Adjust :=
  if n = 0 then .none
  else if n < 2 ^ 12 then .imm n
  else if n < 2 ^ 24 then .shifted (n / 2 ^ 12) (n % 2 ^ 12)
  else .reg n

/-- The amounts by which `sp` moves, in allocation order (a deallocation runs them in
reverse). -/
def pieces : Adjust → List Nat
  | .none => []
  | .imm n => [n]
  | .shifted hi lo => hi * 2 ^ 12 :: (if lo = 0 then [] else [lo])
  | .reg n => [n]

/-- The `movk` of the halfword of `n` at shift `s`, unless it is zero. -/
def movPart (n s : Nat) : List (Nat × Nat) :=
  if n / 2 ^ s % 2 ^ 16 = 0 then [] else [(n / 2 ^ s % 2 ^ 16, s)]

/-- The `movz` (the first) and `movk` (the rest) halfwords that put `n` into a register, as
`(value, shift)`: halfword 0 always, then each nonzero halfword above it. -/
def movParts (n : Nat) : List (Nat × Nat) :=
  (n % 2 ^ 16, 0) :: (movPart n 16 ++ movPart n 32 ++ movPart n 48)

/-- The value a `movz`/`movk` sequence leaves in its register, for distinct shifts. -/
def movValue (ps : List (Nat × Nat)) : Nat := ps.foldr (fun p acc => p.1 * 2 ^ p.2 + acc) 0

/-- The adjustment's immediates are encodable (Arm ARM, ADD/SUB (immediate): a 12-bit unsigned
immediate, optionally shifted left by 12; MOVZ/MOVK: a 16-bit immediate at a shift of 0, 16,
32 or 48), and they make the amount. -/
def Encodable : Adjust → Prop
  | .none => True
  | .imm n => n < 2 ^ 12
  | .shifted hi lo => 0 < hi ∧ hi < 2 ^ 12 ∧ lo < 2 ^ 12
  | .reg n => (∀ p ∈ movParts n, p.1 < 2 ^ 16 ∧ p.2 ∈ [0, 16, 32, 48]) ∧ movValue (movParts n) = n

theorem movPart_value (n s : Nat) (l : List (Nat × Nat)) :
    movValue (movPart n s ++ l) = n / 2 ^ s % 2 ^ 16 * 2 ^ s + movValue l := by
  unfold movPart; split
  · rename_i h; rw [h]; simp
  · simp [movValue]

theorem movValue_movParts {n : Nat} (h : n < 2 ^ 64) : movValue (movParts n) = n := by
  have e : movValue (movParts n) =
      n % 2 ^ 16 * 2 ^ 0 + movValue (movPart n 16 ++ movPart n 32 ++ movPart n 48) := rfl
  rw [e, List.append_assoc, movPart_value, movPart_value, ← List.append_nil (movPart n 48),
    movPart_value]
  have h' : n < 18446744073709551616 := h
  show n % 65536 * 1 + (n / 65536 % 65536 * 65536 + (n / 4294967296 % 65536 * 4294967296 +
    (n / 281474976710656 % 65536 * 281474976710656 + 0))) = n
  omega

/-- The pieces of an adjustment add up to it. -/
theorem pieces_sum (n : Nat) : (of n).pieces.sum = n := by
  unfold of
  split
  · subst_vars; rfl
  split
  · simp [pieces]
  split
  · simp only [pieces]
    split <;> simp <;> omega
  · simp [pieces]

/-- **Every adjustment is encodable.** -/
theorem alloc_encodable {n : Nat} (h : n < 2 ^ 64) : (of n).Encodable := by
  unfold of
  split
  · exact trivial
  split
  · exact (by assumption : n < 2 ^ 12)
  split
  · exact ⟨by omega, by omega, by omega⟩
  · refine ⟨fun p hp => ?_, movValue_movParts h⟩
    simp only [movParts, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | ((hp | hp) | hp)
    · exact ⟨Nat.mod_lt _ (by decide), by simp⟩
    all_goals
      unfold movPart at hp
      split at hp
      · simp at hp
      · simp only [List.mem_singleton] at hp; subst hp
        exact ⟨Nat.mod_lt _ (by decide), by simp⟩

/-- The pieces of a multiple of 16 are multiples of 16, so `sp` stays 16-byte aligned between
them. -/
theorem pieces_mod16 {n : Nat} (h : n % 16 = 0) : ∀ d ∈ (of n).pieces, d % 16 = 0 := by
  intro d hd
  unfold of at hd
  split at hd
  · simp [pieces] at hd
  split at hd
  · simp only [pieces, List.mem_singleton] at hd; omega
  split at hd
  · simp only [pieces, List.mem_cons] at hd
    rcases hd with rfl | hd
    · omega
    · split at hd
      · simp at hd
      · simp only [List.mem_singleton] at hd; omega
  · simp only [pieces, List.mem_singleton] at hd; omega

/-- The adjustment that computes `x16 := sp − n` in the realignment: `of n`, but `imm 0`
(`sub x16, sp, #0`, that is `mov x16, sp`) for `n = 0`, so that `x16` always holds the value to
realign. -/
def fromSp (n : Nat) : Adjust := if n = 0 then .imm 0 else of n

theorem fromSp_ne_none (n : Nat) : fromSp n ≠ .none := by
  unfold fromSp of; split <;> (repeat' split) <;> simp_all

theorem fromSp_encodable {n : Nat} (h : n < 2 ^ 64) : (fromSp n).Encodable := by
  unfold fromSp; split
  · exact (by decide : (0 : Nat) < 2 ^ 12)
  · exact alloc_encodable h

theorem fromSp_pieces_sum (n : Nat) : (fromSp n).pieces.sum = n := by
  unfold fromSp; split
  · subst_vars; rfl
  · exact pieces_sum n

end Adjust

/-- The offsets of `stp`/`ldp` (signed offset, pre- and post-index) are a 7-bit signed multiple of
8 (Arm ARM, STP/LDP): `n` is encodable both as `#-n` and as `#n`. It is also an encodable
offset of `str`/`ldr` (unsigned offset, a 12-bit multiple of 8). -/
def Imm7x8 (n : Nat) : Prop := n % 8 = 0 ∧ n ≤ 504

/-! ## Stack probes

Stack-clash protection (milestone 21, step 21.3). The bounds are over the touches that extend
the touched stack downward, each a new lowest address (the most recent touch need not be the
lowest: the saves follow the record's push at higher addresses). The caller convention bounds the
incoming touch by `E + 1024`; the first gap, from it to the prologue's first new lowest, is at
most 1024 + `probeInterval` (a recordless leaf with a 4096-byte body area first probes at
`E − 4096`); every later new lowest is at most `probeInterval` (a page) below the previous one.
A descent of `probeMin` (1 KiB) or more ends with a touch at the new `sp`, so that at every call
`sp` is within 1 KiB of the lowest touched address (the caller's guard, GCC's convention), not
at every prologue exit. A body area `A_b` of `loopMin` (64 KiB) or more descends in a loop, with the CFA on `x29`
(a frame pointer is forced there: `FrameConfig.fp`). -/

/-- The probe interval: a page. -/
def probeInterval : Nat := 4096

/-- A descent of this much or more ends with a probe: the caller's guard, 1 KiB. -/
def probeMin : Nat := 1024

/-- A body area of this much or more is allocated by a loop, with a frame pointer: 64 KiB. -/
def loopMin : Nat := 2 ^ 16

/-! ## The frame's steps and the CFA -/

/-- The CFA rule: the CFA is `reg + offset` (`reg` a DWARF register number, `dwarfSp` or
`dwarfFp`). -/
structure Cfa where
  reg : Nat
  offset : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The state tracked across the prologue and the epilogue: `depth`, the entry `sp` (`E`, the
CFA) minus `sp`, and the CFA rule. After a `realign` step `sp` is the realigned body base
(`FrameConfig.bodyFromE`), not `E − depth`; the CFA is then based on `x29`, and `fromFp`
recovers the depth. -/
structure Track where
  depth : Nat
  cfa : Cfa
  deriving DecidableEq, Repr, Inhabited

/-- On entry: `sp = E`, and the CFA is `sp + 0` (the CIE's rule). -/
def Track.entry : Track := ⟨0, ⟨dwarfSp, 0⟩⟩

/-- An instruction of the prologue or the epilogue that moves `sp` or sets `x29`. The stores
and reloads of the saved registers do neither, and come between these. -/
inductive Step where
  /-- `stp x29, x30, [sp, #-n]!`: store the frame record and move `sp` down by `n`. -/
  | pushRecord (n : Nat)
  /-- `sub sp, sp, …`: move `sp` down by `n`. -/
  | down (n : Nat)
  /-- `add x29, sp, #0`: the frame pointer. -/
  | setFp
  /-- `x16 := sp − n` by the adjustment `a` (`Adjust.fromSp n`, never `none`: `mov x16, sp`
  when `n = 0`), then `and sp, x16, #-2^k`, that is `sp := alignDown (sp − n) (2^k)`. The mask
  `-2^k` is the logical immediate of 64 − `k` ones and `k` zeros. -/
  | realign (a : Adjust) (k : Nat)
  /-- `ldr xzr, [sp]`: a stack probe, an 8-byte read at `sp` that writes nothing; `sp` does not
  move. -/
  | probe
  /-- `movz`/`movk x16, #q`, then `q` times `sub sp, sp, #1, lsl #12; ldr xzr, [sp];
  sub x16, x16, #1; cbnz x16` back to a label before the `sub`: move `sp` down by `q` pages,
  probing each (`q · probeInterval` bytes). Emitted only with the CFA on `x29`
  (`FrameConfig.probeLoop_fp`), so the loop changes no CFA (`FrameConfig.probeLoop_cfa`) and
  its code carries no CFI (`Geometry.enterStep_loop_cfi`). -/
  | probeLoop (q : Nat)
  /-- `add sp, x29, #0`. -/
  | fromFp
  /-- `add sp, sp, …`: move `sp` up by `n`. -/
  | up (n : Nat)
  /-- `ldp x29, x30, [sp], #n`: reload the frame record and move `sp` up by `n`. -/
  | popRecord (n : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Step

/-- How far the step moves `sp` (0 for the steps that move it to a register's value or do not
move it). -/
def amount : Step → Nat
  | .pushRecord n | .down n | .up n | .popRecord n => n
  | .probeLoop q => q * probeInterval
  | .setFp | .realign .. | .probe | .fromFp => 0

/-- The step's effect on the tracked state. While the CFA is `sp`-based, its offset follows
`sp`; `setFp` bases it on `x29`, and `fromFp` and `popRecord` (which reloads `x29`) back on
`sp`. -/
def apply : Step → Track → Track
  | .pushRecord n, t | .down n, t =>
    ⟨t.depth + n, if t.cfa.reg = dwarfSp then ⟨dwarfSp, t.depth + n⟩ else t.cfa⟩
  | .up n, t => ⟨t.depth - n, if t.cfa.reg = dwarfSp then ⟨dwarfSp, t.depth - n⟩ else t.cfa⟩
  | .probeLoop q, t => ⟨t.depth + q * probeInterval,
      if t.cfa.reg = dwarfSp then ⟨dwarfSp, t.depth + q * probeInterval⟩ else t.cfa⟩
  | .setFp, t => ⟨t.depth, ⟨dwarfFp, t.depth⟩⟩
  | .realign .., t | .probe, t => t
  | .fromFp, t => ⟨t.cfa.offset, ⟨dwarfSp, t.cfa.offset⟩⟩
  | .popRecord n, t => ⟨t.depth - n, ⟨dwarfSp, t.depth - n⟩⟩

/-- The state after a sequence of steps. -/
def run (l : List Step) (t : Track) : Track := l.foldl (fun t s => s.apply t) t

@[simp] theorem run_nil (t : Track) : run [] t = t := rfl
@[simp] theorem run_cons (s : Step) (l : List Step) (t : Track) :
    run (s :: l) t = run l (s.apply t) := rfl
theorem run_append (l₁ l₂ : List Step) (t : Track) : run (l₁ ++ l₂) t = run l₂ (run l₁ t) := by
  simp [run, List.foldl_append]

theorem run_down_sp (l : List Nat) (d : Nat) :
    run (l.map .down) ⟨d, ⟨dwarfSp, d⟩⟩ = ⟨d + l.sum, ⟨dwarfSp, d + l.sum⟩⟩ := by
  induction l generalizing d with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, run_cons, apply, ↓reduceIte, List.sum_cons]
    rw [ih]; simp [Nat.add_assoc]

theorem run_down_fp (l : List Nat) (d f : Nat) :
    run (l.map .down) ⟨d, ⟨dwarfFp, f⟩⟩ = ⟨d + l.sum, ⟨dwarfFp, f⟩⟩ := by
  induction l generalizing d with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, run_cons, apply, List.sum_cons]
    have hne : ¬dwarfFp = dwarfSp := by decide
    simp only [hne, ↓reduceIte]; rw [ih]; simp [Nat.add_assoc]

theorem run_up_sp (l : List Nat) (d : Nat) :
    run (l.map .up) ⟨d, ⟨dwarfSp, d⟩⟩ = ⟨d - l.sum, ⟨dwarfSp, d - l.sum⟩⟩ := by
  induction l generalizing d with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, run_cons, apply, ↓reduceIte, List.sum_cons]
    rw [ih]; simp [Nat.sub_add_eq]

theorem run_up_fp (l : List Nat) (d f : Nat) :
    run (l.map .up) ⟨d, ⟨dwarfFp, f⟩⟩ = ⟨d - l.sum, ⟨dwarfFp, f⟩⟩ := by
  induction l generalizing d with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, run_cons, apply, List.sum_cons]
    have hne : ¬dwarfFp = dwarfSp := by decide
    simp only [hne, ↓reduceIte]; rw [ih]; simp [Nat.sub_add_eq]

/-- **Steps by multiples of 16 keep `sp` aligned**: from a state whose depth and CFA offset are
multiples of 16, every state reached is one too. -/
theorem run_aligned (l : List Step) (hl : ∀ s ∈ l, s.amount % 16 = 0) (t : Track)
    (hd : t.depth % 16 = 0) (hc : t.cfa.offset % 16 = 0) :
    (run l t).depth % 16 = 0 ∧ (run l t).cfa.offset % 16 = 0 := by
  induction l generalizing t with
  | nil => exact ⟨hd, hc⟩
  | cons s l ih =>
    have hs := hl s (List.mem_cons_self ..)
    have h1 : (s.apply t).depth % 16 = 0 ∧ (s.apply t).cfa.offset % 16 = 0 := by
      cases s <;> simp only [apply, amount] at hs ⊢ <;> (try split) <;> (try dsimp only) <;>
        exact ⟨by omega, by omega⟩
    exact ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) _ h1.1 h1.2

/-- The step runs as `apply` models it from `t`: an upward move by at most the depth, so that
`sp` never passes `E` (`apply`'s subtraction never truncates), and `fromFp` only while the CFA
is `x29`-based, so that `x29 = E − offset`. -/
def Fits : Step → Track → Prop
  | .up n, t | .popRecord n, t => n ≤ t.depth
  | .fromFp, t => t.cfa.reg = dwarfFp
  | _, _ => True

/-- Every step of a sequence fits, from the state the earlier ones reach. -/
def RunFits : List Step → Track → Prop
  | [], _ => True
  | s :: l, t => s.Fits t ∧ RunFits l (s.apply t)

theorem runFits_append (l₁ l₂ : List Step) (t : Track) :
    RunFits (l₁ ++ l₂) t ↔ RunFits l₁ t ∧ RunFits l₂ (run l₁ t) := by
  induction l₁ generalizing t with
  | nil => simp [RunFits]
  | cons s l ih => simp [RunFits, ih, and_assoc]

theorem runFits_up_sp (l : List Nat) (d : Nat) (h : l.sum ≤ d) :
    RunFits (l.map .up) ⟨d, ⟨dwarfSp, d⟩⟩ := by
  induction l generalizing d with
  | nil => trivial
  | cons x l ih =>
    simp only [List.sum_cons] at h
    refine ⟨show x ≤ d by omega, ?_⟩
    simp only [apply, ↓reduceIte]
    exact ih _ (by omega)

theorem runFits_up_fp (l : List Nat) (d f : Nat) (h : l.sum ≤ d) :
    RunFits (l.map .up) ⟨d, ⟨dwarfFp, f⟩⟩ := by
  have hne : ¬dwarfFp = dwarfSp := by decide
  induction l generalizing d with
  | nil => trivial
  | cons x l ih =>
    simp only [List.sum_cons] at h
    refine ⟨show x ≤ d by omega, ?_⟩
    simp only [apply, hne, ↓reduceIte]
    exact ih _ (by omega)

end Step

/-! ## Shapes and sizes -/

/-- The frame's shape (see the module docstring); exactly one applies (`shape_spec`). -/
inductive Shape where
  | empty | noRecord | onePush | twoStep | realigned
  deriving DecidableEq, Repr, Inhabited

/-- What each part of `[B, E)` holds (`FrameConfig.areas`). -/
inductive Area where
  | record | body | gap | pad | saves | gp
  deriving DecidableEq, Repr, Inhabited

/-- `areas` lie end to end from `a` to `b`: each starts where the previous one ends. -/
def Tiles : List (Area × Nat × Nat) → Nat → Nat → Prop
  | [], a, b => a = b
  | (_, s, n) :: rest, a, b => s = a ∧ Tiles rest (s + n) b

/-! ## Placing the slots in linear time -/

/-- `place` over slots given with their indices: each at the next multiple of its alignment,
accumulating the placements in reverse in `acc`. It is tail-recursive and reads no list by index,
so placing `n` slots takes `O(n)` steps and constant stack (`placeSpecs_map`: it is the core's
`place`). -/
def placeSpecsAux : List (Nat × SlotSpec) → Nat → List (Nat × Nat) → List (Nat × Nat)
  | [], _, acc => acc.reverse
  | (i, s) :: ps, cur, acc =>
    placeSpecsAux ps (alignUp cur s.align + s.size) ((i, alignUp cur s.align) :: acc)

/-- The placements of `ps` from `cur`. -/
def placeSpecs (ps : List (Nat × SlotSpec)) (cur : Nat) : List (Nat × Nat) :=
  placeSpecsAux ps cur []

/-- The end of `placeSpecs`. -/
def placeEndSpecs : List (Nat × SlotSpec) → Nat → Nat
  | [], cur => cur
  | (_, s) :: ps, cur => placeEndSpecs ps (alignUp cur s.align + s.size)

theorem placeSpecsAux_map (slots : List SlotSpec) (l : List Nat) (cur : Nat)
    (acc : List (Nat × Nat)) :
    placeSpecsAux (l.map fun i => (i, slotAt slots i)) cur acc = acc.reverse ++ place slots l cur := by
  induction l generalizing cur acc with
  | nil => simp [placeSpecsAux, place]
  | cons i l ih => simp [placeSpecsAux, place, ih]

theorem placeSpecs_map (slots : List SlotSpec) (l : List Nat) (cur : Nat) :
    placeSpecs (l.map fun i => (i, slotAt slots i)) cur = place slots l cur := by
  simp [placeSpecs, placeSpecsAux_map]

theorem placeEndSpecs_map (slots : List SlotSpec) (l : List Nat) (cur : Nat) :
    placeEndSpecs (l.map fun i => (i, slotAt slots i)) cur = placeEnd slots l cur := by
  induction l generalizing cur with
  | nil => rfl
  | cons i l ih => simp [placeEndSpecs, placeEnd, ih]

theorem foldr_set_size (l : List (Nat × Nat)) (a : Array Nat) :
    (l.foldr (fun p a => a.setIfInBounds p.1 p.2) a).size = a.size := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [ih]

theorem foldr_set_getD (l : List (Nat × Nat)) (a : Array Nat) (hk : ∀ p ∈ l, p.1 < a.size)
    (i : Nat) :
    (l.foldr (fun p a => a.setIfInBounds p.1 p.2) a).getD i 0 = (l.lookup i).getD (a.getD i 0) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨j, o⟩ := p
    have hj := hk _ List.mem_cons_self
    have ih := ih (fun p hp => hk p (List.mem_cons_of_mem _ hp))
    simp only [List.foldr_cons, List.lookup]
    by_cases hij : i = j
    · subst hij
      simp [Array.getD, foldr_set_size, hj]
    · have : (i == j) = false := by simpa using hij
      simp only [this]
      rw [← ih]
      simp only [Array.getD, Array.size_setIfInBounds]
      split
      · rename_i h; exact Array.getElem_setIfInBounds_ne h (Ne.symm hij)
      · rfl

/-- The offset table of a placement: entry `i` is slot `i`'s offset (the first placement of `i`,
0 if none), for `n` slots. One pass. -/
def offsetTable (n : Nat) (placement : List (Nat × Nat)) : Array Nat :=
  placement.reverse.foldl (fun a p => a.setIfInBounds p.1 p.2) (Array.replicate n 0)

theorem placeEndSpecs_append (l₁ l₂ : List (Nat × SlotSpec)) (cur : Nat) :
    placeEndSpecs (l₁ ++ l₂) cur = placeEndSpecs l₂ (placeEndSpecs l₁ cur) := by
  induction l₁ generalizing cur with
  | nil => rfl
  | cons p l ih => obtain ⟨i, s⟩ := p; simp [placeEndSpecs, ih]

/-! ## Shapes and steps from the sizes

The shape and the steps depend on the configuration only through a few flags and sizes; these
functions take them, so that `geometry` builds them from values it computes once.
`FrameConfig.shape`, `prologue` and `epilogue` are these at the configuration's values. -/

/-- The shape, from whether there is a record, whether `sp` is realigned, whether `onePush` is
excluded (`noOnePush`: a stack protector or a dynamic area), `N` and `out`. -/
def shapeOf (record realign noOnePush : Bool) (N out : Nat) : Shape :=
  if !record then (if N = 0 then .empty else .noRecord)
  else if realign then .realigned
  else if noOnePush = false ∧ out = 0 ∧ N ≤ 504 then .onePush
  else .twoStep

/-- The pages of a probed descent of `d` bytes: whole pages, then the rest if any. -/
def probedPieces (d : Nat) : List Nat :=
  List.replicate (d / probeInterval) probeInterval ++
    (if d % probeInterval = 0 then [] else [d % probeInterval])

/-- **A probed descent of `d` bytes**: below `loopMin`, each piece of `probedPieces d` (a page or
the rest) a `sub sp` followed by a probe; from `loopMin` on, the page loop (`probeLoop`), then the
rest and its probe. Every `sp` move is at most a page and is followed by a probe. -/
def probedDescent (d : Nat) : List Step :=
  if d < loopMin then (probedPieces d).flatMap fun n => [.down n, .probe]
  else .probeLoop (d / probeInterval) ::
    (if d % probeInterval = 0 then [] else [.down (d % probeInterval), .probe])

/-- **The descent of the body area, `d` bytes**: below `probeMin`, the pieces of `Adjust.of d`
with no probe (the move is under 1 KiB: at a call `sp` stays within the caller's guard of the
record's touch, and a recordless leaf, which makes no call, stays within the first gap's bound,
1024 + 4096 below the caller's touch); otherwise probed (`probedDescent`). -/
def descentSteps (d : Nat) : List Step :=
  if d < probeMin then (Adjust.of d).pieces.map .down else probedDescent d

/-- **The realigned prologue has a separate probed descent before the alignment.** The record's
push is the lowest touch before the descent (the saves come after it, at higher addresses), and
from it `sp` may move by `A_b` and up to `2^k − 16` of gap. When that reaches `probeMin`, the
body area is descended with probes first (`probedDescent A_b`) and then aligned; otherwise the
alignment alone moves `sp` (`Adjust.fromSp A_b`). Either way the realigned `sp` gets a final
probe. -/
def realignProbed (A_b k : Nat) : Bool := decide (probeMin ≤ A_b + (2 ^ k - 16))

namespace Step

/-- The probe loop, the only step whose code branches. -/
def isLoop : Step → Bool
  | .probeLoop _ => true
  | _ => false

/-- A step that only moves `sp` down (or not at all): `sub sp`, a probe, the probe loop. -/
def Descends : Step → Prop
  | .down _ | .probe | .probeLoop _ => True
  | _ => False

/-- The total amount of a list of steps. -/
def total (l : List Step) : Nat := (l.map amount).sum

@[simp] theorem total_nil : total [] = 0 := rfl
@[simp] theorem total_cons (s : Step) (l : List Step) : total (s :: l) = s.amount + total l := by
  simp [total]
theorem total_append (l₁ l₂ : List Step) : total (l₁ ++ l₂) = total l₁ + total l₂ := by
  simp [total]

/-- **Descending steps from an `sp`-based CFA**: the depth and the CFA offset grow by the total. -/
theorem run_descends_sp : ∀ (l : List Step), (∀ s ∈ l, s.Descends) → ∀ d,
    run l ⟨d, ⟨dwarfSp, d⟩⟩ = ⟨d + total l, ⟨dwarfSp, d + total l⟩⟩
  | [], _, d => rfl
  | s :: l, h, d => by
    have hs := h s (List.mem_cons_self ..)
    have ih := run_descends_sp l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [run_cons, total_cons]
    cases s <;> simp only [Descends] at hs <;> simp only [apply, amount, ↓reduceIte] <;>
      rw [ih] <;> simp [Nat.add_assoc]

/-- **Descending steps from an `x29`-based CFA**: the depth grows by the total, the CFA stays. -/
theorem run_descends_fp : ∀ (l : List Step), (∀ s ∈ l, s.Descends) → ∀ d f,
    run l ⟨d, ⟨dwarfFp, f⟩⟩ = ⟨d + total l, ⟨dwarfFp, f⟩⟩
  | [], _, d, _ => rfl
  | s :: l, h, d, f => by
    have hs := h s (List.mem_cons_self ..)
    have ih := run_descends_fp l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hne : ¬dwarfFp = dwarfSp := by decide
    rw [run_cons, total_cons]
    cases s <;> simp only [Descends] at hs <;> simp only [apply, amount, hne, ↓reduceIte] <;>
      rw [ih] <;> simp [Nat.add_assoc]

end Step

theorem probedPieces_sum (d : Nat) : (probedPieces d).sum = d := by
  unfold probedPieces
  have := Nat.div_add_mod d probeInterval
  split <;> simp [List.sum_replicate_nat] <;> unfold probeInterval at * <;> omega

theorem probedPieces_mod16 {d : Nat} (h : d % 16 = 0) : ∀ n ∈ probedPieces d, n % 16 = 0 := by
  intro n hn
  simp only [probedPieces, List.mem_append, List.mem_replicate] at hn
  rcases hn with ⟨-, rfl⟩ | hn
  · rfl
  · split at hn
    · simp at hn
    · simp only [List.mem_singleton] at hn; subst hn; unfold probeInterval; omega

theorem probedPieces_pos (d : Nat) : ∀ n ∈ probedPieces d, 0 < n := by
  intro n hn
  simp only [probedPieces, List.mem_append, List.mem_replicate] at hn
  rcases hn with ⟨-, rfl⟩ | hn
  · decide
  · split at hn
    · cases hn
    · simp only [List.mem_singleton] at hn; omega

theorem probedPieces_le (d : Nat) : ∀ n ∈ probedPieces d, n ≤ probeInterval := by
  intro n hn
  simp only [probedPieces, List.mem_append, List.mem_replicate] at hn
  rcases hn with ⟨-, rfl⟩ | hn
  · exact Nat.le_refl _
  · split at hn
    · simp at hn
    · simp only [List.mem_singleton] at hn; subst hn; exact Nat.le_of_lt (Nat.mod_lt _ (by decide))

theorem total_probes (l : List Nat) :
    Step.total (l.flatMap fun n => [Step.down n, .probe]) = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [Step.total] at ih ⊢; simp [ih, Step.amount]

/-- **A probed descent moves `sp` by `d`.** -/
theorem probedDescent_total (d : Nat) : Step.total (probedDescent d) = d := by
  unfold probedDescent
  split
  · rw [total_probes, probedPieces_sum]
  · have := Nat.div_add_mod d probeInterval
    have hc : d / probeInterval * probeInterval = probeInterval * (d / probeInterval) :=
      Nat.mul_comm _ _
    split <;> simp [Step.amount] <;> omega

theorem total_downs (l : List Nat) : Step.total (l.map .down) = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, Step.total_cons, ih, Step.amount, List.sum_cons]

/-- **The body area's descent moves `sp` by `d`.** -/
theorem descentSteps_total (d : Nat) : Step.total (descentSteps d) = d := by
  unfold descentSteps
  split
  · rw [total_downs, Adjust.pieces_sum]
  · exact probedDescent_total d

/-- A descending step is not the record's push. -/
theorem Step.Descends.ne_push {s : Step} (h : s.Descends) (n : Nat) : s ≠ .pushRecord n := by
  rintro rfl; exact h

theorem probedDescent_descends (d : Nat) : ∀ s ∈ probedDescent d, s.Descends := by
  intro s hs
  unfold probedDescent at hs
  split at hs
  · obtain ⟨n, -, hn⟩ := List.mem_flatMap.mp hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with rfl | rfl <;> trivial
  · simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · trivial
    · split at hs
      · simp at hs
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
        rcases hs with rfl | rfl <;> trivial

theorem descentSteps_descends (d : Nat) : ∀ s ∈ descentSteps d, s.Descends := by
  intro s hs
  unfold descentSteps at hs
  split at hs
  · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hs; trivial
  · exact probedDescent_descends d s hs

theorem probedDescent_mod16 {d : Nat} (h : d % 16 = 0) :
    ∀ s ∈ probedDescent d, s.amount % 16 = 0 := by
  intro s hs
  unfold probedDescent at hs
  split at hs
  · obtain ⟨n, hn, hs⟩ := List.mem_flatMap.mp hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl
    · exact probedPieces_mod16 h n hn
    · rfl
  · simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · simp only [Step.amount, probeInterval]; omega
    · split at hs
      · simp at hs
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
        rcases hs with rfl | rfl
        · simp only [Step.amount, probeInterval]; omega
        · rfl

theorem descentSteps_mod16 {d : Nat} (h : d % 16 = 0) :
    ∀ s ∈ descentSteps d, s.amount % 16 = 0 := by
  intro s hs
  unfold descentSteps at hs
  split at hs
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hs; exact Adjust.pieces_mod16 h n hn
  · exact probedDescent_mod16 h s hs

namespace Step

/-- A step that keeps an `x29`-based CFA on `x29`: every step but `fromFp` and `popRecord`. -/
def KeepsFp : Step → Prop
  | .fromFp | .popRecord _ => False
  | _ => True

/-- A descending step keeps an `x29`-based CFA. -/
theorem Descends.keepsFp {s : Step} (h : s.Descends) : s.KeepsFp := by
  cases s <;> first | trivial | exact absurd h id

/-- One step keeps an `x29`-based CFA on `x29`. -/
theorem apply_fp {s : Step} (hs : s.KeepsFp) {t : Track} (ht : t.cfa.reg = dwarfFp) :
    (s.apply t).cfa.reg = dwarfFp := by
  have hne : ¬dwarfFp = dwarfSp := by decide
  cases s <;> simp_all [apply, KeepsFp]

/-- **An `x29`-based CFA stays on `x29`** through steps that keep it. -/
theorem run_fp : ∀ (l : List Step), (∀ s ∈ l, s.KeepsFp) → ∀ t : Track, t.cfa.reg = dwarfFp →
    (run l t).cfa.reg = dwarfFp
  | [], _, _, ht => ht
  | s :: l, h, _, ht => run_fp l (fun x hx => h x (List.mem_cons_of_mem _ hx)) _
      (apply_fp (h s (List.mem_cons_self ..)) ht)

/-- **A loop after `setFp` runs with the CFA on `x29`**: in `a ++ setFp :: b`, with no loop in
`a` and every step of `b` keeping an `x29`-based CFA, the steps before a loop leave the CFA on
`x29`. -/
theorem loop_after_setFp {a b : List Step} (ha : ∀ s ∈ a, s.isLoop = false)
    (hb : ∀ s ∈ b, s.KeepsFp) {k q : Nat} (hk : (a ++ .setFp :: b)[k]? = some (.probeLoop q))
    (t : Track) : (run ((a ++ .setFp :: b).take k) t).cfa.reg = dwarfFp := by
  by_cases hlt : k < a.length
  · rw [List.getElem?_append_left hlt] at hk
    have := ha _ (List.mem_of_getElem? hk); simp [isLoop] at this
  by_cases heq : k = a.length
  · subst heq; simp at hk
  obtain ⟨m, hm⟩ : ∃ m, k - a.length = m + 1 := ⟨k - a.length - 1, by omega⟩
  rw [List.take_append, List.take_of_length_le (by omega), hm, List.take_succ_cons, run_append,
    run_cons]
  exact run_fp _ (fun s hs => hb s (List.mem_of_mem_take hs)) _ rfl

/-- No loop step in a list without loops. -/
theorem not_loop {l : List Step} (hl : ∀ s ∈ l, s.isLoop = false) {k q : Nat}
    (hk : l[k]? = some (.probeLoop q)) : False := by
  have := hl _ (List.mem_of_getElem? hk); simp [isLoop] at this

end Step

/-- **A descent below `loopMin` does not loop.** -/
theorem descentSteps_noLoop {d : Nat} (h : d < loopMin) :
    ∀ s ∈ descentSteps d, s.isLoop = false := by
  intro s hs
  unfold descentSteps probedDescent at hs
  split at hs
  · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hs; rfl
  · try simp only [h, ↓reduceIte] at hs
    obtain ⟨n, -, hn⟩ := List.mem_flatMap.mp hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with rfl | rfl <;> rfl

/-- A descent keeps an `x29`-based CFA on `x29`. -/
theorem descentSteps_keepsFp (d : Nat) : ∀ s ∈ descentSteps d, s.KeepsFp :=
  fun s hs => (descentSteps_descends d s hs).keepsFp

/-- **A `twoStep` frame's body descent**: `descentSteps d`, or with a dynamic area (`dyn`)
`probedDescent d`, probed whatever its size, so that it ends with a probe of the body's `sp` `B`
(`probedDescent_last`; for `d = 0`, `B` is the record's address, which its push touched). A
dynamic body's first allocation probes at most a page below the `sp` it starts from
(`dynProbeAddrs_chain`), so the 4 KiB stride then holds from the prologue's last touch on. -/
def bodyDescent (dyn : Bool) (d : Nat) : List Step :=
  if dyn then probedDescent d else descentSteps d

theorem probedDescent_noLoop {d : Nat} (h : d < loopMin) :
    ∀ s ∈ probedDescent d, s.isLoop = false := by
  intro s hs
  unfold probedDescent at hs
  simp only [h, ↓reduceIte] at hs
  obtain ⟨n, -, hn⟩ := List.mem_flatMap.mp hs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl <;> rfl

theorem bodyDescent_total (dyn : Bool) (d : Nat) : Step.total (bodyDescent dyn d) = d := by
  unfold bodyDescent; split
  · exact probedDescent_total d
  · exact descentSteps_total d

theorem bodyDescent_descends (dyn : Bool) (d : Nat) : ∀ s ∈ bodyDescent dyn d, s.Descends := by
  unfold bodyDescent; split
  · exact probedDescent_descends d
  · exact descentSteps_descends d

theorem bodyDescent_mod16 (dyn : Bool) {d : Nat} (h : d % 16 = 0) :
    ∀ s ∈ bodyDescent dyn d, s.amount % 16 = 0 := by
  unfold bodyDescent; split
  · exact probedDescent_mod16 h
  · exact descentSteps_mod16 h

theorem bodyDescent_noLoop (dyn : Bool) {d : Nat} (h : d < loopMin) :
    ∀ s ∈ bodyDescent dyn d, s.isLoop = false := by
  unfold bodyDescent; split
  · exact probedDescent_noLoop h
  · exact descentSteps_noLoop h

theorem bodyDescent_keepsFp (dyn : Bool) (d : Nat) : ∀ s ∈ bodyDescent dyn d, s.KeepsFp :=
  fun s hs => (bodyDescent_descends dyn d s hs).keepsFp

/-- **A probed descent ends with a probe of the new `sp`**: for `d > 0` its last step is
`probe` (after the last page or piece, every step before it moving `sp` by `d` in all), or the
loop of exactly `d / 4096` pages, whose every iteration moves `sp` a page and then probes it, so
the last one probes the bottom. -/
theorem probedDescent_last {d : Nat} (hd : 0 < d) :
    (∃ l, probedDescent d = l ++ [.probe] ∧ Step.total l = d) ∨
      (d % probeInterval = 0 ∧ probedDescent d = [.probeLoop (d / probeInterval)]) := by
  unfold probedDescent
  split
  · refine .inl ?_
    have hs := probedPieces_sum d
    rcases List.eq_nil_or_concat (probedPieces d) with h | ⟨L, n, h⟩
    · rw [h] at hs; simp at hs; omega
    · rw [h, List.concat_eq_append, List.sum_append] at hs
      refine ⟨L.flatMap (fun n => [Step.down n, .probe]) ++ [.down n], by
        simp [h, List.flatMap_append], ?_⟩
      rw [Step.total_append, total_probes]
      simp [Step.total, Step.amount] at hs ⊢
      omega
  · split
    · exact .inr ⟨by assumption, rfl⟩
    · refine .inl ⟨[.probeLoop (d / probeInterval), .down (d % probeInterval)], rfl, ?_⟩
      have := Nat.div_add_mod d probeInterval
      simp [Step.total, Step.amount]
      rw [Nat.mul_comm]; omega

/-- The header's probe of a recordless frame: with 8 bytes of padding at the bottom of the save
area (`pad ≠ 0`, at `E − P`) and a probed body area, a probe of the padding after the saves, so
that the first page of the body area is at most a page below a touched address (the lowest save
is 8 bytes above `E − P`). -/
def headerProbe (pad A_b : Nat) : List Step := if pad ≠ 0 ∧ probeMin ≤ A_b then [.probe] else []

theorem headerProbe_run (pad A_b : Nat) (t : Track) : Step.run (headerProbe pad A_b) t = t := by
  unfold headerProbe; split <;> rfl

theorem headerProbe_mem {pad A_b : Nat} {s : Step} (h : s ∈ headerProbe pad A_b) :
    s = .probe := by
  unfold headerProbe at h; split at h <;> simp_all

/-- The prologue's steps for a shape, the frame pointer flag, the dynamic-area flag (a dynamic
`twoStep` frame probes its body descent whatever its size, `bodyDescent`), `P`, `N`, `A_b`, the
realignment's `k` and the save area's padding `pad` (`headerProbe`). A realignment that moves
`sp` by `probeMin` or more (`realignProbed`) descends by `A_b` with probes first, then aligns
`sp` (`x16 := sp`, `and sp, x16, #-2^k`), at most `2^k − 16 < probeInterval` further; every
realignment ends with a probe of the realigned `sp`. -/
def prologueOf (shape : Shape) (fp dyn : Bool) (P N A_b k pad : Nat) : List Step :=
  match shape with
  | .empty => []
  | .noRecord => (if P = 0 then [] else .down P :: headerProbe pad A_b) ++ descentSteps A_b
  | .onePush => .pushRecord N :: (if fp then [.setFp] else [])
  | .twoStep => .pushRecord P :: ((if fp then [.setFp] else []) ++ bodyDescent dyn A_b)
  | .realigned =>
    if realignProbed A_b k then
      [.pushRecord P, .setFp] ++ probedDescent A_b ++ [.realign (Adjust.fromSp 0) k, .probe]
    else [.pushRecord P, .setFp, .realign (Adjust.fromSp A_b) k, .probe]

/-- The epilogue's steps for a shape, `P`, `N` and `A_b`. With `fromFp` (a dynamic area,
whose body moves `sp`) a `twoStep` epilogue restores `sp` from the frame pointer first
(`add sp, x29, #0`), as a realigned one does, so it starts from whatever `sp` the body left. -/
def epilogueOf (shape : Shape) (fromFp : Bool) (P N A_b : Nat) : List Step :=
  match shape with
  | .empty => []
  | .noRecord => (Adjust.of A_b).pieces.reverse.map .up ++ (if P = 0 then [] else [.up P])
  | .onePush => [.popRecord N]
  | .twoStep =>
    if fromFp then [.fromFp, .popRecord P]
    else (Adjust.of A_b).pieces.reverse.map .up ++ [.popRecord P]
  | .realigned => [.fromFp, .popRecord P]

namespace FrameConfig

variable (cfg : FrameConfig)

/-- The stack protector's canary takes 8 bytes at the top of the body area. -/
def canaryBytes : Nat := if cfg.stackProtector then 8 else 0

/-- `onePush` is excluded: in it the record is at `B`, below the body area, so a dynamic block
(below `B`) overflowing upwards would reach the saved `x30` with no canary in between (the shape
of CVE-2023-4039). Protected and dynamic frames keep the record above the body area. -/
def noOnePush : Bool := cfg.stackProtector || cfg.dynamic

/-- `sp` is rounded down to the largest slot alignment. -/
def realign : Bool := cfg.overAligned

/-- The callee-saved registers the prologue saves, in register order, without duplicates. -/
def saves : List CalleeSaved := CalleeSaved.all.filter fun r => decide (r ∈ cfg.saved)

/-- The general-purpose argument registers of the named parameters (8, so no save area, for a
function that is not variadic). -/
def ngrn : Nat := match cfg.start with
  | some s => s.ngrn
  | none => 8

/-- The named parameters' stack arguments, in bytes (0 for a function that is not variadic):
`va_start`'s `__stack` is `E` plus this. AAPCS64 rounds each stacked argument to 8 bytes
("Parameter passing rules", C.16), so `check` requires a multiple of 8. -/
def namedStack : Nat := match cfg.start with
  | some s => s.stackOffset
  | none => 0

/-- The general-purpose save area's size, `8 × (8 − NGRN)` (0 unless variadic). -/
def G : Nat := match cfg.start with
  | some s => s.gpSize
  | none => 0

/-- The callee-saved registers' size. -/
def Sv : Nat := 8 * cfg.saves.length

/-- The outgoing-argument slots, in index order. -/
def outOrder : List Nat :=
  (List.range cfg.slots.length).filter fun i => (slotAt cfg.slots i).purpose == .outgoingArgs

/-- The other slots, in index order. -/
def localOrder : List Nat :=
  (List.range cfg.slots.length).filter fun i => (slotAt cfg.slots i).purpose != .outgoingArgs

/-- The placement order: the outgoing-argument slots first (so the first is at the body area's
bottom), then the others. -/
def order : List Nat := cfg.outOrder ++ cfg.localOrder

/-- The slots with their indices, in index order. -/
def indexed : List (Nat × SlotSpec) := cfg.slots.zipIdx.map fun p => (p.2, p.1)

/-- The outgoing-argument slots, with their indices (`outSpecs_eq`: `outOrder`'s). -/
def outSpecs : List (Nat × SlotSpec) :=
  cfg.indexed.filter fun p => p.2.purpose == .outgoingArgs

/-- The other slots, with their indices. -/
def localSpecs : List (Nat × SlotSpec) :=
  cfg.indexed.filter fun p => p.2.purpose != .outgoingArgs

/-- The outgoing-argument extent: the end of the outgoing-argument slots. -/
def out : Nat := placeEndSpecs cfg.outSpecs 0

/-- The room for the outgoing area: `out` rounded up to 16, as `sp` is 16-byte aligned at every
call (GCC rounds its outgoing-argument size the same way). The locals are placed from here, so
`[B, B + outPad)` holds only outgoing-argument slots and padding, in every frame; a dynamic
frame's outgoing area at its current `sp` (milestone 21) takes these `outPad` bytes. -/
def outPad : Nat := alignUp cfg.out 16

/-- `(index, offset)` of every slot, offsets from the body base, in placement order (`order`):
the outgoing-argument slots from 0, then the others from `outPad` (`placement_def`: the core's
`place` over each). -/
def placement : List (Nat × Nat) :=
  placeSpecs cfg.outSpecs 0 ++ placeSpecs cfg.localSpecs cfg.outPad

/-- The end of the body's slots. -/
def bodyEnd : Nat := placeEndSpecs cfg.localSpecs cfg.outPad

/-- The end of the body's slots and the canary. -/
def bodyTop : Nat := cfg.bodyEnd + cfg.canaryBytes

/-- The offset of slot `i` from the body base (0 out of range). This is the specification;
`slotOffsets` holds all of them, computed once. -/
def slotOff (i : Nat) : Nat := (cfg.placement.lookup i).getD 0

/-- Every slot's offset from the body base, indexed by slot (`slotOffsets_getD`: `slotOff`).
One pass over the placement. -/
def slotOffsets : Array Nat := offsetTable cfg.slots.length cfg.placement

/-- The body area: its slots, outgoing area included, and the canary, rounded up to 16. -/
def A_b : Nat := alignUp cfg.bodyTop 16

/-- The stack protector's canary, at `B + canaryOff` (offset from the body base, which is `B`
in every protected frame): the top 8 bytes of the body area, above every slot and below the
realignment gap, the record and the saves. Without a gap it is just below the record, at
`x29 − 8` when there is a frame pointer. Meaningful only with `stackProtector`. -/
def canaryOff : Nat := cfg.A_b - 8

/-- A frame pointer is kept in `x29`: requested, or forced by over-aligned slots or a dynamic
area (whose body moves `sp`, so the slots and the CFA are on `x29`), or by a body area of
`loopMin` (64 KiB) or more, which the prologue allocates by a loop (`probeLoop`) with the CFA on
`x29`. -/
def fp : Bool := cfg.framePointer || cfg.overAligned || cfg.dynamic || decide (loopMin ≤ cfg.A_b)

/-- The frame record (`x29`, `x30`) is stored: with a frame pointer, in a function that makes
calls (which overwrite `x30`), or with a stack protector (so the failure call unwinds exactly). -/
def record : Bool := cfg.fp || !cfg.leaf || cfg.stackProtector

/-- The frame record's size. -/
def recordSize : Nat := if cfg.record then 16 else 0

/-- The save-and-record area: the save areas rounded up to 16, and the record. -/
def P : Nat := alignUp (cfg.G + cfg.Sv) 16 + cfg.recordSize

/-- The frame's size (without the realignment gap). -/
def N : Nat := cfg.P + cfg.A_b

/-- The stack the frame needs below `E`, without the realignment gap (at most `realignMax`). -/
def frameBytes : Nat := cfg.N

/-- The most stack the realignment can skip: `2^k − 16`, as `E − N` is 16-byte aligned. -/
def realignMax : Nat := if cfg.realign then 2 ^ cfg.maxLog2Align - 16 else 0

/-- The frame's shape. -/
def shape : Shape := shapeOf cfg.record cfg.realign cfg.noOnePush cfg.N cfg.out

/-! ### Addresses -/

/-- The body area's offset from `B`: above the record in `onePush`, at `B` otherwise. -/
def bodyBase : Nat := if cfg.shape = .onePush then 16 else 0

/-- The frame record is at `E − r` (`none` without a record). -/
def recordFromE : Option Nat :=
  if cfg.record then some (if cfg.shape = .onePush then cfg.N else cfg.P) else none

/-- `E − x29` in the body (`none` without a frame pointer): `x29` points at the record. -/
def fpToCfa : Option Nat := if cfg.fp then cfg.recordFromE else none

/-- `E − sp` when the saved registers are stored and reloaded: just after the record push (or
`sub sp, sp, #P`), and just before the record is reloaded (or `add sp, sp, #P`). -/
def storeDepth : Nat := if cfg.shape = .onePush then cfg.N else cfg.P

/-- Each saved register and `r` such that it is saved at `E − r`: register order upwards from
the bottom of the save area. -/
def saveSlots : List (CalleeSaved × Nat) :=
  cfg.saves.zipIdx.map fun p => (p.1, cfg.G + cfg.Sv - 8 * p.2)

/-- `x_(NGRN+i)` is saved at `E − gpSlot i`, for `i < 8 − NGRN`: the save area is
`[E − G, E)`. -/
def gpSlot (i : Nat) : Nat := cfg.G - 8 * i

/-- `B`, the body's `sp`, for the entry `sp` `E`. -/
def bodyFromE (E : Nat) : Nat :=
  if cfg.realign then alignDown (E - cfg.N) (2 ^ cfg.maxLog2Align) else E - cfg.N

/-- The realignment gap, between the body area and the save area. -/
def gap (E : Nat) : Nat := if cfg.realign then (E - cfg.N) % 2 ^ cfg.maxLog2Align else 0

/-- The prologue's steps. Between the first and the rest come the stores of the saved registers
and of the general-purpose save area. -/
def prologue : List Step :=
  prologueOf cfg.shape cfg.fp cfg.dynamic cfg.P cfg.N cfg.A_b cfg.maxLog2Align
    (cfg.P - cfg.recordSize - cfg.Sv - cfg.G)

/-- The epilogue's steps (the `ret` aside). The saved registers are reloaded before the last. A
dynamic frame's starts with `add sp, x29, #0` (`fromFp`). -/
def epilogue : List Step := epilogueOf cfg.shape cfg.dynamic cfg.P cfg.N cfg.A_b

/-- The state in the body. -/
def bodyTrack : Track := Step.run cfg.prologue .entry

/-- The CFA after the first `k` steps of the prologue. -/
def cfaAt (k : Nat) : Cfa := (Step.run (cfg.prologue.take k) .entry).cfa

/-- The CFA after the first `k` steps of the epilogue (from the body). -/
def cfaLeaveAt (k : Nat) : Cfa := (Step.run (cfg.epilogue.take k) cfg.bodyTrack).cfa

/-- The parts of `[B, E)`, from `B` up, as `(area, start, size)`. -/
def areas (E : Nat) : List (Area × Nat × Nat) :=
  let B := cfg.bodyFromE E
  let pad := cfg.P - cfg.recordSize - cfg.Sv - cfg.G
  if cfg.shape = .onePush then
    [(.record, B, 16), (.body, B + 16, cfg.A_b), (.pad, E - cfg.P + 16, pad),
      (.saves, E - cfg.G - cfg.Sv, cfg.Sv), (.gp, E - cfg.G, cfg.G)]
  else
    [(.body, B, cfg.A_b), (.gap, B + cfg.A_b, cfg.gap E), (.record, E - cfg.P, cfg.recordSize),
      (.pad, E - cfg.P + cfg.recordSize, pad), (.saves, E - cfg.G - cfg.Sv, cfg.Sv),
      (.gp, E - cfg.G, cfg.G)]

/-! ### The check -/

/-- The layout's own rules, which hold whatever the frame code supports:
* slot alignments up to a page (`2 ^ 12`);
* at most 8 named general-purpose argument registers, and named stack arguments of a multiple
  of 8 bytes;
* no dynamic area with over-aligned slots (as on x86-64: the body's `sp` moves, so the slots
  are addressed from `x29`, which a realignment gap would put at an unknown distance);
* `alloca` only with a dynamic area;
* a frame, with the realignment gap, below 2 GiB (`N + realignMax < 2^31`). -/
def checkLayout : Except String Unit :=
  if cfg.maxLog2Align > 12 then
    .error s!"FrameConfig: slot alignment 2^{cfg.maxLog2Align} is above a page (2^12)"
  else if cfg.ngrn > 8 then
    .error s!"FrameConfig: {cfg.ngrn} named general-purpose argument registers (at most 8)"
  else if cfg.namedStack % 8 ≠ 0 then
    .error s!"FrameConfig: the named stack arguments' size {cfg.namedStack} is not a multiple of 8"
  else if cfg.dynamic && cfg.overAligned then
    .error "FrameConfig: a dynamic area with over-aligned slots is not supported"
  else if cfg.alloca && !cfg.dynamic then
    .error "FrameConfig: alloca needs a dynamic area (FrameConfig.dynamic)"
  else if cfg.N + cfg.realignMax < 2 ^ 31 then .ok ()
  else .error s!"FrameConfig: the frame ({cfg.N} bytes) is too large (2^31 bytes or more)"

/-- `checkLayout` passes. -/
def layoutValid : Bool := match cfg.checkLayout with
  | .ok _ => true
  | .error _ => false

/-- The configurations the frame code supports: the layout's rules (`checkLayout`), with a
dynamic area (and `alloca`, steps 21.4 and 21.5a) or a stack protector (step 21.7), but not
both: the protector's check addresses the canary from `sp`, which a dynamic body moves, and its
dynamic form (from `x29`) is step 21.5b's. -/
def check : Except String Unit :=
  if cfg.dynamic && cfg.stackProtector then
    .error "FrameConfig: a stack protector with a dynamic area is not supported on AArch64 yet"
  else cfg.checkLayout

/-- `check` passes. -/
def valid : Bool := match cfg.check with
  | .ok _ => true
  | .error _ => false

/-! ## Theorems -/

theorem realign_fp (h : cfg.realign = true) : cfg.fp = true := by
  simp [realign, fp] at *; simp [h]

theorem fp_record (h : cfg.fp = true) : cfg.record = true := by simp [record, h]

theorem P_mod16 : cfg.P % 16 = 0 := by
  have := alignUp_mod (cfg.G + cfg.Sv) 16
  unfold P recordSize; split <;> omega

theorem A_b_mod16 : cfg.A_b % 16 = 0 := alignUp_mod _ _

theorem N_mod16 : cfg.N % 16 = 0 := by
  have := cfg.P_mod16; have := cfg.A_b_mod16; unfold N; omega

theorem G_le : cfg.G ≤ 64 ∧ cfg.G % 8 = 0 := by
  unfold G; split
  · exact ⟨Varargs.Start.gpSize_le _, Varargs.Start.gpSize_mod8 _⟩
  · decide

theorem saves_length : cfg.saves.length ≤ 10 :=
  Nat.le_trans (List.length_filter_le _ _) (by decide)

theorem saves_le : cfg.G + cfg.Sv ≤ alignUp (cfg.G + cfg.Sv) 16 :=
  le_alignUp _ (by decide)

/-- **The save-and-record area is at most 160 bytes.** -/
theorem P_le : cfg.P ≤ 160 := by
  have h1 := cfg.G_le; have h2 := cfg.saves_length
  have h3 := alignUp_lt (cfg.G + cfg.Sv) (show 0 < 16 by decide)
  have h4 := alignUp_mod (cfg.G + cfg.Sv) 16
  unfold P recordSize Sv at *; split <;> omega

theorem P_ge : cfg.G + cfg.Sv + cfg.recordSize ≤ cfg.P := by
  have := cfg.saves_le; unfold P; omega

theorem record_P (h : cfg.record = true) : 16 ≤ cfg.P := by
  have := cfg.P_ge; simp only [recordSize, h, ↓reduceIte] at this; omega

/-- **The shapes' conditions**, exclusive (`shape` is a function) and exhaustive (`Shape` has
these five constructors). -/
theorem shape_spec :
    (cfg.shape = .empty ↔ cfg.N = 0) ∧
    (cfg.shape = .noRecord ↔ cfg.record = false ∧ cfg.N ≠ 0) ∧
    (cfg.shape = .onePush ↔ cfg.record = true ∧ cfg.realign = false ∧
      cfg.noOnePush = false ∧ cfg.out = 0 ∧ cfg.N ≤ 504) ∧
    (cfg.shape = .twoStep ↔ cfg.record = true ∧ cfg.realign = false ∧
      ¬(cfg.noOnePush = false ∧ cfg.out = 0 ∧ cfg.N ≤ 504)) ∧
    (cfg.shape = .realigned ↔ cfg.realign = true) := by
  have hN : cfg.record = true → cfg.N ≠ 0 := fun h => by
    have := cfg.record_P h; unfold N; omega
  have hr := cfg.realign_fp
  have hf := cfg.fp_record
  unfold shape shapeOf
  cases hrec : cfg.record <;> cases hre : cfg.realign <;> simp_all <;>
    (try split) <;> simp_all

theorem shape_onePush (h : cfg.shape = .onePush) :
    cfg.record = true ∧ cfg.realign = false ∧ cfg.noOnePush = false ∧ cfg.out = 0 ∧
      cfg.N ≤ 504 :=
  (cfg.shape_spec.2.2.1).1 h

theorem shape_twoStep (h : cfg.shape = .twoStep) :
    cfg.record = true ∧ cfg.realign = false ∧
      ¬(cfg.noOnePush = false ∧ cfg.out = 0 ∧ cfg.N ≤ 504) :=
  (cfg.shape_spec.2.2.2.1).1 h

theorem shape_realigned (h : cfg.shape = .realigned) : cfg.realign = true :=
  (cfg.shape_spec.2.2.2.2).1 h

theorem shape_noRecord (h : cfg.shape = .noRecord) : cfg.record = false ∧ cfg.N ≠ 0 :=
  (cfg.shape_spec.2.1).1 h

theorem shape_empty (h : cfg.shape = .empty) : cfg.N = 0 := (cfg.shape_spec.1).1 h

theorem realign_shape (h : cfg.realign = true) : cfg.shape = .realigned :=
  (cfg.shape_spec.2.2.2.2).2 h

theorem record_false_shape (h : cfg.record = false) :
    cfg.shape = .empty ∨ cfg.shape = .noRecord := by
  by_cases hN : cfg.N = 0
  · exact .inl ((cfg.shape_spec.1).2 hN)
  · exact .inr ((cfg.shape_spec.2.1).2 ⟨h, hN⟩)

/-! ### Slots -/

theorem place_append (slots : List SlotSpec) (l₁ l₂ : List Nat) (cur : Nat) :
    place slots (l₁ ++ l₂) cur = place slots l₁ cur ++ place slots l₂ (placeEnd slots l₁ cur) := by
  induction l₁ generalizing cur with
  | nil => rfl
  | cons i is ih => simp [place, placeEnd, ih]

theorem placeEnd_append (slots : List SlotSpec) (l₁ l₂ : List Nat) (cur : Nat) :
    placeEnd slots (l₁ ++ l₂) cur = placeEnd slots l₂ (placeEnd slots l₁ cur) := by
  induction l₁ generalizing cur with
  | nil => rfl
  | cons i is ih => simp [placeEnd, ih]

/-- The placement: the outgoing-argument slots from 0, then the others from `out`. -/
theorem indexed_eq : cfg.indexed = (List.range cfg.slots.length).map fun i => (i, slotAt cfg.slots i) := by
  apply List.ext_getElem
  · simp [indexed]
  · intro n h₁ h₂
    simp [indexed, slotAt, List.getElem?_eq_getElem (by simpa [indexed] using h₁)]

theorem outSpecs_eq : cfg.outSpecs = cfg.outOrder.map fun i => (i, slotAt cfg.slots i) := by
  rw [outSpecs, indexed_eq, List.filter_map]; rfl

theorem localSpecs_eq : cfg.localSpecs = cfg.localOrder.map fun i => (i, slotAt cfg.slots i) := by
  rw [localSpecs, indexed_eq, List.filter_map]; rfl

/-- The placement: the outgoing-argument slots from 0, then the others from `outPad`. -/
theorem placement_def :
    cfg.placement =
      place cfg.slots cfg.outOrder 0 ++ place cfg.slots cfg.localOrder cfg.outPad := by
  rw [placement, outSpecs_eq, localSpecs_eq, placeSpecs_map, placeSpecs_map]

theorem out_def : cfg.out = placeEnd cfg.slots cfg.outOrder 0 := by
  rw [out, outSpecs_eq, placeEndSpecs_map]

theorem bodyEnd_def : cfg.bodyEnd = placeEnd cfg.slots cfg.localOrder cfg.outPad := by
  rw [bodyEnd, localSpecs_eq, placeEndSpecs_map]

/-- The placement: the outgoing-argument slots from 0, then the others from `outPad`. -/
theorem placement_eq :
    cfg.placement =
      place cfg.slots cfg.outOrder 0 ++ place cfg.slots cfg.localOrder cfg.outPad :=
  cfg.placement_def

theorem placement_fst : cfg.placement.map Prod.fst = cfg.order := by
  rw [placement_def, List.map_append, place_fst, place_fst]; rfl

theorem out_le_outPad : cfg.out ≤ cfg.outPad := le_alignUp _ (by decide)

theorem outPad_le_bodyEnd : cfg.outPad ≤ cfg.bodyEnd := by
  rw [bodyEnd_def]; exact le_placeEnd _ _ _

/-- Every placed slot is aligned and ends at or below `bodyEnd`. -/
theorem placement_bounds : ∀ p ∈ cfg.placement,
    p.2 % (slotAt cfg.slots p.1).align = 0 ∧ p.2 + (slotAt cfg.slots p.1).size ≤ cfg.bodyEnd := by
  intro p hp
  rw [placement_def, List.mem_append] at hp
  rcases hp with hp | hp
  · obtain ⟨-, h2, h3⟩ := mem_place _ _ _ _ hp
    have := cfg.out_le_outPad; have := cfg.outPad_le_bodyEnd
    rw [← out_def] at h3
    exact ⟨h2, by omega⟩
  · obtain ⟨-, h2, h3⟩ := mem_place _ _ _ _ hp
    rw [bodyEnd_def]; exact ⟨h2, h3⟩

/-- Placed slots don't overlap: each ends before every later one starts. Across the two
segments, an outgoing-argument slot ends at or below `out ≤ outPad`, where every local starts. -/
theorem placement_pairwise :
    cfg.placement.Pairwise fun a b => a.2 + (slotAt cfg.slots a.1).size ≤ b.2 := by
  rw [placement_def, List.pairwise_append]
  refine ⟨place_pairwise _ _ _, place_pairwise _ _ _, fun a ha b hb => ?_⟩
  have h1 := (mem_place _ _ _ _ ha).2.2
  have h2 := (mem_place _ _ _ _ hb).1
  have := cfg.out_le_outPad
  rw [← out_def] at h1
  omega

theorem order_mem {i : Nat} (hi : i < cfg.slots.length) : i ∈ cfg.order := by
  simp only [order, outOrder, localOrder, List.mem_append, List.mem_filter, List.mem_range]
  by_cases h : (slotAt cfg.slots i).purpose = .outgoingArgs <;> simp [h, hi]

theorem mem_placement {i : Nat} (hi : i < cfg.slots.length) :
    (i, cfg.slotOff i) ∈ cfg.placement := by
  have hs := lookup_isSome (l := cfg.placement) (i := i)
    (by rw [placement_fst]; exact cfg.order_mem hi)
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
  rw [slotOff, ho]
  exact mem_of_lookup ho

/-- **Slots don't overlap.** -/
theorem slots_disjoint {i j : Nat} (hi : i < cfg.slots.length) (hj : j < cfg.slots.length)
    (hij : i ≠ j) :
    cfg.slotOff i + (slotAt cfg.slots i).size ≤ cfg.slotOff j ∨
      cfg.slotOff j + (slotAt cfg.slots j).size ≤ cfg.slotOff i :=
  pairwise_or cfg.placement_pairwise (cfg.mem_placement hi) (cfg.mem_placement hj)
    (fun h => hij (Prod.mk.inj h).1)

/-- **Each slot offset is aligned.** -/
theorem slot_aligned {i : Nat} (hi : i < cfg.slots.length) :
    cfg.slotOff i % (slotAt cfg.slots i).align = 0 :=
  (cfg.placement_bounds _ (cfg.mem_placement hi)).1

theorem bodyEnd_le_bodyTop : cfg.bodyEnd ≤ cfg.bodyTop := Nat.le_add_right _ _

theorem bodyTop_le : cfg.bodyTop ≤ cfg.A_b := le_alignUp _ (by decide)

theorem bodyEnd_le : cfg.bodyEnd ≤ cfg.A_b := Nat.le_trans cfg.bodyEnd_le_bodyTop cfg.bodyTop_le

/-- **Each slot lies within the body area.** -/
theorem slot_within {i : Nat} (hi : i < cfg.slots.length) :
    cfg.slotOff i + (slotAt cfg.slots i).size ≤ cfg.A_b :=
  Nat.le_trans (cfg.placement_bounds _ (cfg.mem_placement hi)).2 cfg.bodyEnd_le

/-- **The locals are above the outgoing area's room**: every slot that is not an
outgoing-argument slot is at or above `outPad`, so `[B, B + outPad)` holds only outgoing-argument
slots and padding. -/
theorem slot_ge_outPad {i : Nat} (hi : i < cfg.slots.length)
    (hp : (slotAt cfg.slots i).purpose ≠ .outgoingArgs) : cfg.outPad ≤ cfg.slotOff i := by
  have hm := cfg.mem_placement hi
  rw [placement_eq, List.mem_append] at hm
  rcases hm with hm | hm
  · have := List.mem_map_of_mem (f := Prod.fst) hm
    rw [place_fst] at this
    simp only [outOrder, List.mem_filter, beq_iff_eq] at this
    exact absurd this.2 hp
  · exact (mem_place _ _ _ _ hm).1

/-- **The locals are above the outgoing area**: every slot that is not an outgoing-argument slot
is at or above `out`. -/
theorem slot_ge_out {i : Nat} (hi : i < cfg.slots.length)
    (hp : (slotAt cfg.slots i).purpose ≠ .outgoingArgs) : cfg.out ≤ cfg.slotOff i :=
  Nat.le_trans cfg.out_le_outPad (cfg.slot_ge_outPad hi hp)

/-- **The outgoing-argument slots are in the outgoing area**: each ends at or below `out`. -/
theorem out_slot_within {i : Nat} (hi : i < cfg.slots.length)
    (hp : (slotAt cfg.slots i).purpose = .outgoingArgs) :
    cfg.slotOff i + (slotAt cfg.slots i).size ≤ cfg.out := by
  have hm := cfg.mem_placement hi
  rw [placement_eq, List.mem_append] at hm
  rcases hm with hm | hm
  · have := (mem_place _ _ _ _ hm).2.2
    rw [← out_def] at this; exact this
  · have := List.mem_map_of_mem (f := Prod.fst) hm
    rw [place_fst] at this
    simp only [localOrder, List.mem_filter, bne_iff_ne, ne_eq] at this
    exact absurd hp this.2

/-- **The outgoing area's room**: `outPad` is `out` rounded up to 16, at most 15 more. -/
theorem outPad_spec : cfg.outPad % 16 = 0 ∧ cfg.out ≤ cfg.outPad ∧ cfg.outPad < cfg.out + 16 :=
  ⟨alignUp_mod _ _, cfg.out_le_outPad, alignUp_lt _ (by decide)⟩

theorem outPad_le_A_b : cfg.outPad ≤ cfg.A_b := Nat.le_trans cfg.outPad_le_bodyEnd cfg.bodyEnd_le

theorem out_le_A_b : cfg.out ≤ cfg.A_b := Nat.le_trans cfg.out_le_outPad cfg.outPad_le_A_b

theorem placement_lt : ∀ p ∈ cfg.placement, p.1 < cfg.slots.length := by
  intro p hp
  have := List.mem_map_of_mem (f := Prod.fst) hp
  rw [placement_fst] at this
  simp only [order, outOrder, localOrder, List.mem_append, List.mem_filter, List.mem_range] at this
  omega

/-- **The offset table is `slotOff`**: `slotOffsets` has an entry per slot, and entry `i` is
slot `i`'s offset (0 out of range, as `slotOff`). -/
theorem slotOffsets_size : cfg.slotOffsets.size = cfg.slots.length := by
  simp [slotOffsets, offsetTable, List.foldl_reverse, foldr_set_size]

theorem slotOffsets_getD (i : Nat) : cfg.slotOffsets.getD i 0 = cfg.slotOff i := by
  rw [slotOffsets, offsetTable, List.foldl_reverse, foldr_set_getD _ _ (by simpa using cfg.placement_lt), slotOff]
  congr 1
  simp only [Array.getD, Array.size_replicate]
  split <;> simp

/-- **Outgoing arguments at the bottom.** The first outgoing-argument slot is at offset 0 from
the body base, where `sp` points in every shape that has an outgoing area. -/
theorem outgoing_first {i : Nat}
    (h : (List.range cfg.slots.length).find? (fun i => (slotAt cfg.slots i).purpose ==
      .outgoingArgs) = some i) : cfg.slotOff i = 0 := by
  have hl : cfg.outOrder.head? = some i := by
    rw [outOrder, List.head?_filter, h]
  obtain ⟨rest, hrest⟩ : ∃ rest, cfg.outOrder = i :: rest := by
    cases ho : cfg.outOrder with
    | nil => rw [ho] at hl; cases hl
    | cons j rest => rw [ho] at hl; cases hl; exact ⟨rest, rfl⟩
  have : cfg.placement.lookup i = some 0 := by
    have ha := (slotAt cfg.slots i).align_pos
    have h0 : alignUp 0 (slotAt cfg.slots i).align = 0 := by
      rw [alignUp, Nat.zero_add, Nat.div_eq_of_lt (by omega), Nat.zero_mul]
    rw [placement_def, hrest]
    simp [place, h0]
  rw [slotOff, this]; rfl

theorem slot_log2Align_le {i : Nat} (hi : i < cfg.slots.length) :
    (slotAt cfg.slots i).log2Align ≤ cfg.maxLog2Align := by
  have mono : ∀ (l : List SlotSpec) (m : Nat), m ≤ l.foldl (fun m s => max m s.log2Align) m := by
    intro l; induction l with
    | nil => intro m; exact Nat.le_refl _
    | cons y l ih => intro m; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  have key : ∀ (l : List SlotSpec) (m : Nat), ∀ s ∈ l,
      s.log2Align ≤ l.foldl (fun m s => max m s.log2Align) m := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons x l ih =>
      intro m s hs
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hs with rfl | hs
      · exact Nat.le_trans (Nat.le_max_right _ _) (mono _ _)
      · exact ih _ _ hs
  exact key _ _ _ (by simp [slotAt, List.getElem?_eq_getElem hi])

/-! ### Realignment -/

theorem realign_pow (h : cfg.realign = true) :
    32 ≤ 2 ^ cfg.maxLog2Align ∧ 2 ^ cfg.maxLog2Align % 16 = 0 := by
  simp only [realign, FrameDesc.overAligned, decide_eq_true_eq] at h
  obtain ⟨k, hk⟩ : ∃ k, cfg.maxLog2Align = k + 5 := ⟨cfg.maxLog2Align - 5, by omega⟩
  rw [hk, Nat.pow_add]
  have := Nat.two_pow_pos k
  constructor <;> omega

/-- **The realignment gap is at most `realignMax`**: from any 16-aligned entry `sp`. -/
theorem realignGap_le {E : Nat} (hE : E % 16 = 0) (hN : cfg.N ≤ E) : cfg.gap E ≤ cfg.realignMax := by
  unfold gap realignMax
  split
  · rename_i h
    obtain ⟨h32, h16⟩ := cfg.realign_pow h
    have hlt := Nat.mod_lt (E - cfg.N) (show 0 < 2 ^ cfg.maxLog2Align by omega)
    have hmod : (E - cfg.N) % 2 ^ cfg.maxLog2Align % 16 = (E - cfg.N) % 16 :=
      Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h16)
    have := cfg.N_mod16
    omega
  · exact Nat.le_refl _

/-- **The realignment gap is a multiple of 16.** -/
theorem gap_mod16 {E : Nat} (hE : E % 16 = 0) (hN : cfg.N ≤ E) : cfg.gap E % 16 = 0 := by
  unfold gap
  split
  · rename_i h
    obtain ⟨h32, h16⟩ := cfg.realign_pow h
    have hmod : (E - cfg.N) % 2 ^ cfg.maxLog2Align % 16 = (E - cfg.N) % 16 :=
      Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h16)
    have := cfg.N_mod16
    omega
  · rfl

/-- **`realignMax` is reached**: some 16-aligned entry `sp` loses exactly `realignMax` bytes. -/
theorem realignGap_max (h : cfg.realign = true) :
    ∃ E, E % 16 = 0 ∧ cfg.N ≤ E ∧ cfg.gap E = cfg.realignMax := by
  obtain ⟨h32, h16⟩ := cfg.realign_pow h
  have := cfg.N_mod16
  refine ⟨cfg.N + cfg.realignMax, ?_, by omega, ?_⟩ <;> simp only [realignMax, gap, h, ↓reduceIte]
  · omega
  · rw [show cfg.N + (2 ^ cfg.maxLog2Align - 16) - cfg.N = 2 ^ cfg.maxLog2Align - 16 by omega]
    exact Nat.mod_eq_of_lt (by omega)

/-- **The realigned body base is aligned** to the largest slot alignment. -/
theorem realign_aligned (h : cfg.realign = true) (E : Nat) :
    cfg.bodyFromE E % 2 ^ cfg.maxLog2Align = 0 := by
  simp only [bodyFromE, h, ↓reduceIte, alignDown]
  exact Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm

/-- **The body's `sp`, the frame and the gap make up `E`**: `B + N + gap = E`, for `N ≤ E`.
The one place the realignment arithmetic (`bodyFromE`, `gap`, `alignDown`) is unfolded. -/
theorem bodyFromE_add {E : Nat} (h : cfg.N ≤ E) : cfg.bodyFromE E + cfg.N + cfg.gap E = E := by
  unfold bodyFromE gap alignDown
  split
  · have := Nat.mod_le (E - cfg.N) (2 ^ cfg.maxLog2Align); omega
  · omega

/-- **No wrap.** With `N + realignMax + e` bytes of stack below a 16-aligned entry `sp` (the
frame, its gap and `e` bytes for the body's callees), the body base is at least `e` and at
most `E`, so no address in `[B − e, E)` wraps: subtracting from `E` any distance down to
`B − e` gives the address without wrapping around. -/
theorem noWrap (E : BitVec 64) (e : Nat) (hE : E.toNat % 16 = 0)
    (h : cfg.N + cfg.realignMax + e ≤ E.toNat) :
    e ≤ cfg.bodyFromE E.toNat ∧ cfg.bodyFromE E.toNat ≤ E.toNat ∧
      ∀ d, d ≤ E.toNat - (cfg.bodyFromE E.toNat - e) →
        (E - BitVec.ofNat 64 d).toNat = E.toNat - d := by
  have hg := cfg.realignGap_le hE (by omega)
  have hB := cfg.bodyFromE_add (E := E.toNat) (by omega)
  refine ⟨by omega, by omega, fun d hd => ?_⟩
  have hlt := E.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
  omega

/-! ### Alignment -/

/-- Every step of `l` moves `sp` by a multiple of 16. -/
def Aligned (l : List Step) : Prop := ∀ s ∈ l, s.amount % 16 = 0

theorem aligned_nil : Aligned [] := fun _ h => by cases h

theorem aligned_cons {s : Step} {l : List Step} :
    Aligned (s :: l) ↔ s.amount % 16 = 0 ∧ Aligned l := by
  simp [Aligned]

theorem aligned_append {l₁ l₂ : List Step} : Aligned (l₁ ++ l₂) ↔ Aligned l₁ ∧ Aligned l₂ := by
  simp only [Aligned, List.mem_append]
  exact ⟨fun h => ⟨fun s hs => h s (.inl hs), fun s hs => h s (.inr hs)⟩,
    fun h s hs => hs.elim (h.1 s) (h.2 s)⟩

theorem aligned_down {l : List Nat} (h : ∀ d ∈ l, d % 16 = 0) : Aligned (l.map .down) := by
  intro s hs
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
  exact h d hd

theorem aligned_up {l : List Nat} (h : ∀ d ∈ l, d % 16 = 0) : Aligned (l.reverse.map .up) := by
  intro s hs
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
  exact h d (List.mem_reverse.mp hd)

/-- **Every step moves `sp` by a multiple of 16.** -/
theorem steps_mod16 : ∀ s ∈ cfg.prologue ++ cfg.epilogue, s.amount % 16 = 0 := by
  have hP := cfg.P_mod16; have hN := cfg.N_mod16
  have hd : Aligned (descentSteps cfg.A_b) := descentSteps_mod16 cfg.A_b_mod16
  have hpd : Aligned (probedDescent cfg.A_b) := probedDescent_mod16 cfg.A_b_mod16
  have hbd : Aligned (bodyDescent cfg.dynamic cfg.A_b) := bodyDescent_mod16 _ cfg.A_b_mod16
  have hh : ∀ pad, Aligned (headerProbe pad cfg.A_b) := fun _ s hs => by
    rw [headerProbe_mem hs]; rfl
  have hu := aligned_up (Adjust.pieces_mod16 cfg.A_b_mod16)
  show Aligned _
  rw [aligned_append]
  constructor
  · unfold prologue prologueOf; split <;> (repeat' split) <;>
      simp only [aligned_append, aligned_cons, aligned_nil, Step.amount, hP, hN, hd, hpd, hbd, hh,
        Nat.zero_mod, and_self, List.nil_append, List.cons_append]
  · unfold epilogue epilogueOf; split <;> (repeat' split) <;>
      simp only [aligned_append, aligned_cons, aligned_nil, Step.amount, hP, hN, hu,
        Nat.zero_mod, and_self, List.append_nil]

theorem entry_aligned : Track.entry.depth % 16 = 0 ∧ Track.entry.cfa.offset % 16 = 0 := ⟨rfl, rfl⟩

/-- **`sp` is 16-byte aligned throughout the prologue**: after its first `k` steps, `E − sp`
and the CFA offset are multiples of 16 (before the realignment step; after it, `sp` is the
realigned body base, `realign_aligned`). Every other instruction of the prologue (the stores,
`movz`/`movk x16`, the computation of `x16`) leaves `sp` unchanged. -/
theorem prologue_aligned (k : Nat) :
    (Step.run (cfg.prologue.take k) .entry).depth % 16 = 0 ∧ (cfg.cfaAt k).offset % 16 = 0 :=
  Step.run_aligned _ (fun s hs => cfg.steps_mod16 s
    (List.mem_append_left _ (List.mem_of_mem_take hs))) _ rfl rfl

theorem bodyTrack_aligned : cfg.bodyTrack.depth % 16 = 0 ∧ cfg.bodyTrack.cfa.offset % 16 = 0 :=
  Step.run_aligned _ (fun s hs => cfg.steps_mod16 s (List.mem_append_left _ hs)) _ rfl rfl

/-- **`sp` is 16-byte aligned throughout the epilogue.** -/
theorem epilogue_aligned (k : Nat) :
    (Step.run (cfg.epilogue.take k) cfg.bodyTrack).depth % 16 = 0 ∧
      (cfg.cfaLeaveAt k).offset % 16 = 0 :=
  Step.run_aligned _ (fun s hs => cfg.steps_mod16 s
    (List.mem_append_right _ (List.mem_of_mem_take hs))) _
    cfg.bodyTrack_aligned.1 cfg.bodyTrack_aligned.2

/-- The state in the body, per shape: `sp` is `N` below `E` (in `realigned`, `N` after the
probed descent and `P` without it, the realignment then moving `sp` to `bodyFromE E`), and the
CFA is `sp + N`, or `x29 + fpToCfa` with a frame pointer. -/
theorem bodyTrack_spec :
    cfg.bodyTrack =
      match cfg.shape with
      | .empty => .entry
      | .noRecord => ⟨cfg.N, ⟨dwarfSp, cfg.N⟩⟩
      | .onePush => ⟨cfg.N, if cfg.fp then ⟨dwarfFp, cfg.N⟩ else ⟨dwarfSp, cfg.N⟩⟩
      | .twoStep => ⟨cfg.N, if cfg.fp then ⟨dwarfFp, cfg.P⟩ else ⟨dwarfSp, cfg.N⟩⟩
      | .realigned =>
        ⟨if realignProbed cfg.A_b cfg.maxLog2Align then cfg.N else cfg.P, ⟨dwarfFp, cfg.P⟩⟩ := by
  have hA := descentSteps_total cfg.A_b
  have hD := descentSteps_descends cfg.A_b
  have hA' := bodyDescent_total cfg.dynamic cfg.A_b
  have hD' := bodyDescent_descends cfg.dynamic cfg.A_b
  have hN : cfg.N = cfg.P + cfg.A_b := rfl
  unfold bodyTrack prologue prologueOf
  cases cfg.shape
  · rfl
  · dsimp only
    split
    · rw [List.nil_append, show Track.entry = ⟨0, ⟨dwarfSp, 0⟩⟩ from rfl,
        Step.run_descends_sp _ hD]
      congr 2 <;> omega
    · rw [Step.run_append]
      simp only [Step.run_cons, Step.apply, Track.entry, ↓reduceIte, Nat.zero_add]
      rw [headerProbe_run, Step.run_descends_sp _ hD, hA]; rfl
  · dsimp only
    split <;> simp [Step.run, Step.apply, Track.entry, *]
  · dsimp only
    rw [Step.run_cons]
    simp only [Step.apply, Track.entry, ↓reduceIte, Nat.zero_add]
    split
    · rw [List.cons_append, Step.run_cons, List.nil_append]
      simp only [Step.apply]
      rw [Step.run_descends_fp _ hD', hA']; rfl
    · rw [List.nil_append, Step.run_descends_sp _ hD', hA']; rfl
  · dsimp only
    by_cases hpr : realignProbed cfg.A_b cfg.maxLog2Align = true
    · simp only [hpr, ↓reduceIte, List.cons_append, List.nil_append, Step.run_cons]
      simp only [Step.apply, Track.entry, ↓reduceIte, Nat.zero_add]
      rw [Step.run_append, Step.run_descends_fp _ (probedDescent_descends _),
        probedDescent_total]
      simp [Step.run, Step.apply, hN]
    · simp only [hpr, Bool.false_eq_true, ↓reduceIte]
      simp [Step.run, Step.apply, Track.entry]

/-- **When there is a frame pointer**: requested, or forced by over-aligned slots or a dynamic
area. -/
theorem fp_spec : cfg.fp = true ↔
    cfg.framePointer = true ∨ cfg.overAligned = true ∨ cfg.dynamic = true ∨ loopMin ≤ cfg.A_b := by
  simp [fp, Bool.or_eq_true, or_assoc]

/-- **A dynamic area forces a frame pointer.** -/
theorem dynamic_fp (h : cfg.dynamic = true) : cfg.fp = true :=
  cfg.fp_spec.2 (.inr (.inr (.inl h)))

theorem dwarfFp_ne : ¬dwarfFp = dwarfSp := by decide

theorem epilogue_run : Step.run cfg.epilogue cfg.bodyTrack = .entry := by
  have hA := Adjust.pieces_sum cfg.A_b
  have hN : cfg.N = cfg.P + cfg.A_b := rfl
  rw [bodyTrack_spec]
  unfold epilogue epilogueOf
  cases cfg.shape
  · rfl
  · dsimp only
    rw [Step.run_append, Step.run_up_sp, List.sum_reverse, hA]
    split
    · simp only [Step.run_nil, Track.entry]; congr 2 <;> omega
    · simp only [Step.run_cons, Step.run_nil, Step.apply, ↓reduceIte, Track.entry]
      congr 2 <;> omega
  · dsimp only
    split <;> simp [Step.run, Step.apply, Track.entry]
  · dsimp only
    cases hd : cfg.dynamic
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rw [Step.run_append, Step.run_up_fp]
        simp only [Step.run_cons, Step.run_nil, Step.apply, Track.entry, List.sum_reverse, hA]
        congr 2 <;> omega
      · rw [Step.run_append, Step.run_up_sp]
        simp only [Step.run_cons, Step.run_nil, Step.apply, Track.entry, List.sum_reverse, hA]
        congr 2 <;> omega
    · simp [cfg.dynamic_fp hd, Step.run, Step.apply, Track.entry]
  · simp [Step.run, Step.apply, Track.entry]

/-- Every step of the epilogue fits: no upward move passes `E`, and `add sp, x29, #0` runs while
the CFA is `x29`-based. -/
theorem epilogue_fits : Step.RunFits cfg.epilogue cfg.bodyTrack := by
  have hA := Adjust.pieces_sum cfg.A_b
  have hN : cfg.N = cfg.P + cfg.A_b := rfl
  rw [bodyTrack_spec]
  unfold epilogue epilogueOf
  cases cfg.shape
  · trivial
  · dsimp only
    rw [Step.runFits_append, Step.run_up_sp, List.sum_reverse, hA]
    refine ⟨Step.runFits_up_sp _ _ (by rw [List.sum_reverse, hA]; omega), ?_⟩
    split
    · trivial
    · exact ⟨show cfg.P ≤ cfg.N - cfg.A_b by omega, trivial⟩
  · exact ⟨Nat.le_refl _, trivial⟩
  · dsimp only
    cases hd : cfg.dynamic
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rw [Step.runFits_append, Step.run_up_fp, List.sum_reverse, hA]
        exact ⟨Step.runFits_up_fp _ _ _ (by rw [List.sum_reverse, hA]; omega),
          show cfg.P ≤ cfg.N - cfg.A_b by omega, trivial⟩
      · rw [Step.runFits_append, Step.run_up_sp, List.sum_reverse, hA]
        exact ⟨Step.runFits_up_sp _ _ (by rw [List.sum_reverse, hA]; omega),
          show cfg.P ≤ cfg.N - cfg.A_b by omega, trivial⟩
    · simp only [cfg.dynamic_fp hd, ↓reduceIte]
      exact ⟨rfl, Nat.le_refl _, trivial⟩
  · exact ⟨rfl, Nat.le_refl _, trivial⟩

/-- **The epilogue undoes the prologue, exactly**: from the body's state, every step fits (no
upward move passes `E`, so none is truncated), and the epilogue returns `sp` to `E`, with the
CFA `sp + 0`. -/
theorem epilogue_returns :
    Step.RunFits cfg.epilogue cfg.bodyTrack ∧ Step.run cfg.epilogue cfg.bodyTrack = .entry :=
  ⟨cfg.epilogue_fits, cfg.epilogue_run⟩

/-- **The body base**: `B + 16` in `onePush`, where the record is at `B`, and `B` otherwise. -/
theorem bodyBase_spec : cfg.bodyBase = if cfg.shape = .onePush then 16 else 0 := rfl

theorem bodyFromE_static (h : cfg.realign = false) (E : Nat) : cfg.bodyFromE E = E - cfg.N := by
  simp [bodyFromE, h]

/-- **Each slot is aligned**, for every 16-aligned entry `sp`: the body base is 16-byte aligned,
and aligned to the largest slot alignment after the realignment. -/
theorem slot_addr_aligned {i : Nat} (hi : i < cfg.slots.length) {E : Nat} (hE : E % 16 = 0) :
    (cfg.bodyFromE E + cfg.bodyBase + cfg.slotOff i) % (slotAt cfg.slots i).align = 0 := by
  have hdvd : (slotAt cfg.slots i).align ∣ 2 ^ cfg.maxLog2Align :=
    Nat.pow_dvd_pow 2 (cfg.slot_log2Align_le hi)
  have hs := Nat.dvd_of_mod_eq_zero (cfg.slot_aligned hi)
  refine Nat.mod_eq_zero_of_dvd (Nat.dvd_add ?_ hs)
  cases hre : cfg.realign
  · have hk : cfg.maxLog2Align ≤ 4 := by
      simp only [realign, FrameDesc.overAligned, decide_eq_false_iff_not] at hre; omega
    have h16 : (slotAt cfg.slots i).align ∣ 16 :=
      Nat.dvd_trans hdvd (by simpa using Nat.pow_dvd_pow 2 hk)
    refine Nat.dvd_trans h16 (Nat.dvd_of_mod_eq_zero ?_)
    have := cfg.N_mod16
    rw [cfg.bodyFromE_static hre, bodyBase_spec]
    split <;> omega
  · have hb : cfg.bodyBase = 0 := by simp [bodyBase, cfg.realign_shape hre]
    rw [hb, Nat.add_zero]
    exact Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero (cfg.realign_aligned hre E))

/-! ### Encodability -/

/-- **The record's push and pop are encodable** (`stp x29, x30, [sp, #-n]!` and
`ldp x29, x30, [sp], #n`), and so is `noRecord`'s `sub sp, sp, #P`. -/
theorem push_imm_ok :
    (∀ n, (Step.pushRecord n ∈ cfg.prologue ∨ Step.popRecord n ∈ cfg.epilogue) → Imm7x8 n) ∧
    (cfg.shape = .noRecord → cfg.P < 2 ^ 12) := by
  have hP := cfg.P_mod16; have hN := cfg.N_mod16; have hle := cfg.P_le
  refine ⟨fun n hn => ?_, fun _ => by omega⟩
  have h1 := cfg.shape_onePush
  have hd : Step.pushRecord n ∉ descentSteps cfg.A_b := fun h =>
    (descentSteps_descends _ _ h).ne_push n rfl
  have hpd : Step.pushRecord n ∉ probedDescent cfg.A_b := fun h =>
    (probedDescent_descends _ _ h).ne_push n rfl
  have hbd : Step.pushRecord n ∉ bodyDescent cfg.dynamic cfg.A_b := fun h =>
    (bodyDescent_descends _ _ _ h).ne_push n rfl
  have hh : ∀ pad, Step.pushRecord n ∉ headerProbe pad cfg.A_b := fun _ h => by
    cases headerProbe_mem h
  have hite : ∀ (c : Prop) [Decidable c] (A B : List Step) (x : Step),
      x ∈ (if c then A else B) → x ∈ A ∨ x ∈ B := fun c _ A B x h => by
    split at h
    · exact .inl h
    · exact .inr h
  unfold prologue prologueOf epilogue epilogueOf at hn
  cases hsh : cfg.shape <;> rw [hsh] at hn <;> dsimp only at hn <;>
    (try replace hn := hn.imp_left (hite _ _ _ _)) <;>
    (try replace hn := hn.imp_right (hite _ _ _ _)) <;>
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_reverse, hd, hpd, hbd, hh,
      List.mem_ite_nil_left, List.mem_ite_nil_right, List.not_mem_nil, reduceCtorEq,
      Step.pushRecord.injEq, Step.popRecord.injEq, and_false, exists_false, or_false,
      false_or, or_self] at hn
  all_goals first
    | (have := (h1 hsh).2.2.2; rcases hn with rfl | rfl <;> exact ⟨by omega, by omega⟩)
    | (rcases hn with rfl | rfl <;> exact ⟨by omega, by omega⟩)
    | (subst hn; exact ⟨by omega, by omega⟩)
    | (rcases hn with ⟨-, rfl⟩ | rfl <;> exact ⟨by omega, by omega⟩)
    | (rcases hn with rfl | ⟨-, rfl⟩ <;> exact ⟨by omega, by omega⟩)

/-- **The epilogue does not loop.** -/
theorem epilogue_noLoop : ∀ s ∈ cfg.epilogue, s.isLoop = false := by
  suffices h : cfg.epilogue.all (fun s => !s.isLoop) = true by
    intro s hs; simpa using List.all_eq_true.mp h s hs
  unfold epilogue epilogueOf
  split <;> (repeat' split) <;>
    simp [Step.isLoop, List.all_map, List.all_append, List.all_reverse, Function.comp_def]

theorem storeDepth_ge : cfg.P ≤ cfg.storeDepth ∧ cfg.storeDepth ≤ 504 ∧
    cfg.storeDepth % 16 = 0 := by
  have := cfg.P_le; have := cfg.P_mod16; have := cfg.N_mod16
  have hN : cfg.N = cfg.P + cfg.A_b := rfl
  unfold storeDepth; split
  · have := (cfg.shape_onePush ‹_›).2.2.2; omega
  · omega

theorem G_eq : cfg.G = 8 * (8 - cfg.ngrn) := by
  unfold G ngrn Varargs.Start.gpSize; split <;> rfl

theorem mem_saveSlots {p : CalleeSaved × Nat} (h : p ∈ cfg.saveSlots) :
    ∃ j, j < cfg.saves.length ∧ p.2 = cfg.G + cfg.Sv - 8 * j := by
  obtain ⟨⟨r, j⟩, hm, rfl⟩ := List.mem_map.mp h
  exact ⟨j, by have := List.mem_zipIdx hm; omega, rfl⟩

/-- **The saved registers' offsets are encodable**: each saved register, and each register of
the general-purpose save area, is stored at a multiple of 8 between 0 and 504 above `sp`
(`storeDepth` below `E`), an offset `stp`/`ldp` and `str`/`ldr` both encode. The saved
registers lie above the record and below the general-purpose save area. -/
theorem save_offsets_ok :
    (∀ p ∈ cfg.saveSlots, cfg.G + 8 ≤ p.2 ∧ p.2 + cfg.recordSize ≤ cfg.P ∧
      p.2 ≤ cfg.storeDepth ∧ Imm7x8 (cfg.storeDepth - p.2)) ∧
    (∀ i < 8 - cfg.ngrn, cfg.gpSlot i ≤ cfg.storeDepth ∧ Imm7x8 (cfg.storeDepth - cfg.gpSlot i)) := by
  have ⟨h1, h2, h3⟩ := cfg.storeDepth_ge
  have hG := cfg.G_le; have hP := cfg.P_ge
  have hGe := cfg.G_eq
  refine ⟨fun p hp => ?_, fun i hi => ?_⟩
  · obtain ⟨j, hj, he⟩ := cfg.mem_saveSlots hp
    have hSv : cfg.Sv = 8 * cfg.saves.length := rfl
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · have hSv : cfg.Sv = 8 * cfg.saves.length := rfl
    unfold gpSlot
    refine ⟨by omega, by omega, by omega⟩

/-- **The general-purpose save area ends at the CFA**: it is `8 × (8 − NGRN)` bytes,
`x_(NGRN+i)` is at `E − G + 8i`, and the last, `x7`, at `E − 8`. -/
theorem gpSave_end :
    cfg.G = 8 * (8 - cfg.ngrn) ∧
    (∀ i < 8 - cfg.ngrn, cfg.gpSlot i = cfg.G - 8 * i ∧ 8 ≤ cfg.gpSlot i) ∧
    (cfg.ngrn < 8 → cfg.gpSlot (7 - cfg.ngrn) = 8) := by
  have hGe := cfg.G_eq
  refine ⟨hGe, fun i hi => ⟨rfl, ?_⟩, fun h => ?_⟩ <;> unfold gpSlot <;> omega

/-! ### The extent -/

/-- **The areas tile the frame**: from the body's `sp` `B` up to the entry `sp` `E`, the
record (at the bottom in `onePush`), the body area, the realignment gap, the record (in the
other shapes), the padding, the saved registers and the general-purpose save area lie end to
end, so no two overlap and nothing else is in `[B, E)`. -/
theorem areas_disjoint {E : Nat} (hN : cfg.N ≤ E) :
    Tiles (cfg.areas E) (cfg.bodyFromE E) E := by
  have hP := cfg.P_ge
  have hNd : cfg.N = cfg.P + cfg.A_b := rfl
  unfold areas
  split
  · rename_i h
    obtain ⟨hrec, hre, -, -⟩ := cfg.shape_onePush h
    have hr : cfg.recordSize = 16 := by simp [recordSize, hrec]
    rw [cfg.bodyFromE_static hre]
    simp only [Tiles, true_and]
    and_intros <;> omega
  · have hB := cfg.bodyFromE_add hN
    simp only [Tiles, true_and]
    and_intros <;> omega

/-! ### The check -/

/-- **The check**: a valid configuration has no stack protector with a dynamic area, slot
alignments up to a page, at most 8 named general-purpose argument registers, named stack
arguments of a multiple of 8 bytes, no dynamic area with over-aligned slots, `alloca` only with a
dynamic area, and a frame below 2 GiB with its realignment gap; and every such configuration is
valid. -/
theorem check_spec :
    cfg.valid = true ↔
      (¬(cfg.dynamic = true ∧ cfg.stackProtector = true) ∧
        cfg.maxLog2Align ≤ 12 ∧ cfg.ngrn ≤ 8 ∧ cfg.namedStack % 8 = 0 ∧
        ¬(cfg.dynamic = true ∧ cfg.overAligned = true) ∧ (cfg.alloca = true → cfg.dynamic = true) ∧
        cfg.N + cfg.realignMax < 2 ^ 31) := by
  unfold valid check checkLayout
  by_cases h0 : cfg.stackProtector <;>
  by_cases h4 : cfg.maxLog2Align > 12 <;> by_cases h5 : cfg.ngrn > 8 <;>
    by_cases h6 : cfg.namedStack % 8 ≠ 0 <;>
    by_cases h1 : cfg.dynamic <;> by_cases h2 : cfg.overAligned <;> by_cases h3 : cfg.alloca <;>
    by_cases h7 : cfg.N + cfg.realignMax < 2 ^ 31 <;> simp [h0, h1, h2, h3, h4, h5, h6, h7] <;>
    omega

/-- **The layout's check**: `checkLayout` passes exactly when slot alignments are at most a page,
there are at most 8 named general-purpose argument registers, the named stack arguments take a
multiple of 8 bytes, a dynamic area has no over-aligned slots, `alloca` comes with a dynamic
area, and the frame with its realignment gap is below 2 GiB. -/
theorem checkLayout_spec :
    cfg.layoutValid = true ↔
      (cfg.maxLog2Align ≤ 12 ∧ cfg.ngrn ≤ 8 ∧ cfg.namedStack % 8 = 0 ∧
        ¬(cfg.dynamic = true ∧ cfg.overAligned = true) ∧ (cfg.alloca = true → cfg.dynamic = true) ∧
        cfg.N + cfg.realignMax < 2 ^ 31) := by
  unfold layoutValid checkLayout
  by_cases h4 : cfg.maxLog2Align > 12 <;> by_cases h5 : cfg.ngrn > 8 <;>
    by_cases h6 : cfg.namedStack % 8 ≠ 0 <;>
    by_cases h1 : cfg.dynamic <;> by_cases h2 : cfg.overAligned <;> by_cases h3 : cfg.alloca <;>
    by_cases h7 : cfg.N + cfg.realignMax < 2 ^ 31 <;> simp [h1, h2, h3, h4, h5, h6, h7] <;> omega

/-- **A valid configuration passes the layout's check** (`check` is `checkLayout` behind the
refusal of a protected dynamic frame). -/
theorem valid_layoutValid (h : cfg.valid = true) : cfg.layoutValid = true := by
  unfold valid at h; unfold layoutValid
  cases hc : cfg.checkLayout with
  | ok => rfl
  | error e =>
    revert h; unfold check; rw [hc]
    by_cases h1 : cfg.dynamic <;> by_cases h2 : cfg.stackProtector <;> simp [h1, h2]

/-- **A valid frame fits the bounds every adjustment needs**: `N < 2^31`, so every `alloc` and
`dealloc` is encodable (`Adjust.alloc_encodable`). -/
theorem valid_N (h : cfg.valid = true) : cfg.N < 2 ^ 31 := by
  have := (cfg.check_spec.1 h).2.2.2.2.2.2; omega

/-- A valid configuration's named stack arguments take a multiple of 8 bytes, so `va_start`'s
`__stack` is on an 8-byte stack-argument boundary. -/
theorem valid_namedStack (h : cfg.valid = true) : cfg.namedStack % 8 = 0 :=
  (cfg.check_spec.1 h).2.2.2.1


/-- The mask of `and sp, x16, #-2^k`: 64 − `k` ones, then `k` zeros. -/
def realignMask (k : Nat) : Nat := 2 ^ 64 - 2 ^ k

theorem realignMask_isSome : ∀ k, k < 13 → 5 ≤ k →
    (Encode.encodeBitMask .W64 (realignMask k)).isSome = true := by
  unfold realignMask; decide

/-- **The realignment mask is a logical immediate** for every `5 ≤ k ≤ 12`: the encoder gives
fields that decode to it (Arm ARM, AND (immediate)). -/
theorem realignMask_encodable {k : Nat} (h1 : 5 ≤ k) (h2 : k ≤ 12) :
    ∃ b, Encode.encodeBitMask .W64 (realignMask k) = some b ∧
      Encode.decodeBitMask .W64 b = some (realignMask k) := by
  have h := realignMask_isSome k (by omega) h1
  cases he : Encode.encodeBitMask .W64 (realignMask k) with
  | none => rw [he] at h; cases h
  | some b => exact ⟨b, rfl, Encode.decodeBitMask_encodeBitMask he⟩

/-- **The realignment step carries its operands**: in `realigned`, the prologue's last step
computes `x16 := sp − A_b` by `Adjust.fromSp A_b` (never `none`: `mov x16, sp` for an empty
body area, its pieces adding up to `A_b`, encodable) and masks with `-2^k` for the largest slot
alignment `2^k`, `5 ≤ k` (`k ≤ 12` in a valid configuration, where the mask is a logical
immediate, `realignMask_encodable`). -/
theorem realign_step (h : cfg.shape = .realigned)
    (hp : realignProbed cfg.A_b cfg.maxLog2Align = false) :
    cfg.prologue =
      [.pushRecord cfg.P, .setFp, .realign (Adjust.fromSp cfg.A_b) cfg.maxLog2Align, .probe] ∧
    Adjust.fromSp cfg.A_b ≠ .none ∧ (Adjust.fromSp cfg.A_b).pieces.sum = cfg.A_b ∧
    (cfg.A_b < 2 ^ 64 → (Adjust.fromSp cfg.A_b).Encodable) ∧
    5 ≤ cfg.maxLog2Align ∧ (cfg.valid = true → cfg.maxLog2Align ≤ 12) ∧
    (cfg.valid = true → ∃ b, Encode.encodeBitMask .W64 (realignMask cfg.maxLog2Align) = some b ∧
      Encode.decodeBitMask .W64 b = some (realignMask cfg.maxLog2Align)) := by
  have hre := cfg.shape_realigned h
  have h5 : 5 ≤ cfg.maxLog2Align := by
    simp only [realign, FrameDesc.overAligned, decide_eq_true_eq] at hre; omega
  refine ⟨by simp [prologue, prologueOf, h, hp], Adjust.fromSp_ne_none _,
    Adjust.fromSp_pieces_sum _, Adjust.fromSp_encodable, h5,
    fun hv => (cfg.check_spec.1 hv).2.1,
    fun hv => realignMask_encodable h5 (cfg.check_spec.1 hv).2.1⟩

/-- **The probed realignment's steps**: with `realignProbed`, the record's push and
`add x29, sp, #0`, the probed descent by `A_b`, then `x16 := sp` (`Adjust.fromSp 0`, `mov x16,
sp`) and `and sp, x16, #-2^k`, and a probe of the realigned `sp`. -/
theorem realignProbed_step (h : cfg.shape = .realigned)
    (hp : realignProbed cfg.A_b cfg.maxLog2Align = true) :
    cfg.prologue = [.pushRecord cfg.P, .setFp] ++ probedDescent cfg.A_b ++
      [.realign (Adjust.fromSp 0) cfg.maxLog2Align, .probe] := by
  simp [prologue, prologueOf, h, hp]

end FrameConfig

/-- Every address of a frame, for the emitter, the CFI, `va_start` and the contracts. Offsets
below `E` (the entry `sp`, the CFA) are for the record and the save areas; offsets from the body
base `B + bodyBase` for the slots. -/
structure Geometry where
  shape : Shape
  /-- The frame's size without the realignment gap, the save-and-record area, the body area and
  the outgoing-argument extent. -/
  N : Nat
  P : Nat
  A_b : Nat
  out : Nat
  /-- The outgoing area's room, `out` rounded up to 16: the locals start at `bodyBase + outPad`. -/
  outPad : Nat
  /-- With a stack protector, the canary is at `B + bodyBase + canaryOff` (the top 8 bytes of
  the body area); `none` without one. -/
  canaryOff : Option Nat
  /-- The body area is at `B + bodyBase`. -/
  bodyBase : Nat
  /-- Slot `i` is at `B + bodyBase + slotOff i`. -/
  slotOff : Nat → Nat
  /-- Slot `i` is an outgoing-argument slot (`SlotPurpose.outgoingArgs`), in the outgoing area
  even with no bytes (`geometry_slotOut`). -/
  slotOut : Nat → Bool
  /-- The outgoing-argument area is at `B + bodyBase + outOff`: 0. -/
  outOff : Nat
  /-- The record is at `E − r`, if there is one. -/
  recordFromE : Option Nat
  /-- Each saved register `r` and `k`, for its slot at `E − k`. -/
  saveSlots : List (CalleeSaved × Nat)
  /-- The general-purpose save area is `[E − gpFromE, E)`; `x_(NGRN+i)` is at `E − gpSlot i`. -/
  gpFromE : Nat
  gpSlot : Nat → Nat
  /-- `E − sp` while the saved registers are stored and reloaded. -/
  storeDepth : Nat
  /-- `E − x29` in the body, with a frame pointer. -/
  fpToCfa : Option Nat
  /-- A dynamic area: the body moves `sp`, so the static frame's cells are addressed from `x29`
  (`Geometry.slotAddr`). -/
  dynamic : Bool
  /-- `B`, from `E`. -/
  bodyFromE : Nat → Nat
  /-- The realignment gap, from `E`. -/
  gap : Nat → Nat
  /-- A variadic function's named parameters (`FrameConfig.start`): NGRN, and the named stack
  arguments' size, so that `va_start` sets `__stack` to `E + stackOffset` from the geometry
  alone. -/
  start : Option Varargs.Start
  /-- The steps of the prologue and the epilogue that move `sp` or set `x29`. -/
  prologue : List Step
  epilogue : List Step
  /-- The CFA after `k` steps of the prologue, and of the epilogue. -/
  cfaAt : Nat → Cfa
  cfaLeaveAt : Nat → Cfa
  /-- Return-address signing (`FrameConfig.pacRet`): how the epilogues authenticate. -/
  pacRet : Option PacRet := none

/-- The geometry of a frame. What walks the slots (the largest alignment, `out`, `A_b`, the
offset table) is computed once, here, and the shape, the steps and the record and CFA fields
are built from those (`shapeOf`, `prologueOf`, `epilogueOf`); the functions it holds (`slotOff`,
`bodyFromE`, `gap`, `gpSlot`, `cfaAt`, `cfaLeaveAt`) close over those values and never go
back to the configuration, so resolving every slot's address from `E` is linear. -/
def geometry (cfg : FrameConfig) : Geometry :=
  -- The slots, indexed and partitioned once; the extents and the offsets come from that one
  -- partition: `out` walks the outgoing slots, `bodyEnd` the others from `out`, and the
  -- placement and its table each walk all of them once. `k` is one more pass.
  let k := cfg.maxLog2Align
  let idx := cfg.indexed
  let outs := idx.filter fun p => p.2.purpose == .outgoingArgs
  let locs := idx.filter fun p => p.2.purpose != .outgoingArgs
  let out := placeEndSpecs outs 0
  let outPad := alignUp out 16
  let A_b := alignUp (placeEndSpecs locs outPad + (if cfg.stackProtector then 8 else 0)) 16
  let offs := offsetTable cfg.slots.length (placeSpecs outs 0 ++ placeSpecs locs outPad)
  let isOut := cfg.slots.toArray.map (·.purpose == .outgoingArgs)
  -- Constant work from here on.
  let over := decide (k > 4)
  let fp := cfg.framePointer || over || cfg.dynamic || decide (loopMin ≤ A_b)
  let record := fp || !cfg.leaf || cfg.stackProtector
  let G := cfg.G
  let Sv := cfg.Sv
  let P := alignUp (G + Sv) 16 + (if record then 16 else 0)
  let N := P + A_b
  let shape := shapeOf record over (cfg.stackProtector || cfg.dynamic) N out
  let align := 2 ^ k
  let recordFromE := if record then some (if shape = .onePush then N else P) else none
  let pro := prologueOf shape fp cfg.dynamic P N A_b k (P - (if record then 16 else 0) - Sv - G)
  let epi := epilogueOf shape cfg.dynamic P N A_b
  let body := Step.run pro .entry
  { shape := shape
    N := N
    P := P
    A_b := A_b
    out := out
    outPad := outPad
    canaryOff := if cfg.stackProtector then some (A_b - 8) else none
    bodyBase := if shape = .onePush then 16 else 0
    slotOff := fun i => offs.getD i 0
    slotOut := fun i => isOut.getD i false
    outOff := 0
    recordFromE := recordFromE
    saveSlots := cfg.saves.zipIdx.map fun p => (p.1, G + Sv - 8 * p.2)
    gpFromE := G
    gpSlot := fun i => G - 8 * i
    storeDepth := if shape = .onePush then N else P
    fpToCfa := if fp then recordFromE else none
    dynamic := cfg.dynamic
    start := cfg.start
    bodyFromE := fun E => if over then alignDown (E - N) align else E - N
    gap := fun E => if over then (E - N) % align else 0
    prologue := pro
    epilogue := epi
    cfaAt := fun k => (Step.run (pro.take k) .entry).cfa
    cfaLeaveAt := fun k => (Step.run (epi.take k) body).cfa
    pacRet := cfg.pacRet }

/-! The geometry's fields are the configuration's quantities. -/

section
variable (cfg : FrameConfig)
@[simp] theorem geometry_shape : (geometry cfg).shape = cfg.shape := rfl
@[simp] theorem geometry_N : (geometry cfg).N = cfg.N := rfl
@[simp] theorem geometry_P : (geometry cfg).P = cfg.P := rfl
@[simp] theorem geometry_A_b : (geometry cfg).A_b = cfg.A_b := rfl
@[simp] theorem geometry_out : (geometry cfg).out = cfg.out := rfl
@[simp] theorem geometry_outPad : (geometry cfg).outPad = cfg.outPad := rfl
@[simp] theorem geometry_pacRet : (geometry cfg).pacRet = cfg.pacRet := rfl
/-- The geometry's canary offset is `canaryOff`, with a stack protector. -/
@[simp] theorem geometry_canaryOff :
    (geometry cfg).canaryOff = if cfg.stackProtector then some cfg.canaryOff else none := rfl
@[simp] theorem geometry_bodyBase : (geometry cfg).bodyBase = cfg.bodyBase := rfl
@[simp] theorem geometry_outOff : (geometry cfg).outOff = 0 := rfl
@[simp] theorem geometry_recordFromE : (geometry cfg).recordFromE = cfg.recordFromE := rfl
@[simp] theorem geometry_saveSlots : (geometry cfg).saveSlots = cfg.saveSlots := rfl
@[simp] theorem geometry_gpFromE : (geometry cfg).gpFromE = cfg.G := rfl
@[simp] theorem geometry_gpSlot (i : Nat) : (geometry cfg).gpSlot i = cfg.gpSlot i := rfl
@[simp] theorem geometry_storeDepth : (geometry cfg).storeDepth = cfg.storeDepth := rfl
@[simp] theorem geometry_fpToCfa : (geometry cfg).fpToCfa = cfg.fpToCfa := rfl
@[simp] theorem geometry_dynamic : (geometry cfg).dynamic = cfg.dynamic := rfl
@[simp] theorem geometry_start : (geometry cfg).start = cfg.start := rfl
@[simp] theorem geometry_bodyFromE (E : Nat) : (geometry cfg).bodyFromE E = cfg.bodyFromE E := rfl
@[simp] theorem geometry_gap (E : Nat) : (geometry cfg).gap E = cfg.gap E := rfl
@[simp] theorem geometry_prologue : (geometry cfg).prologue = cfg.prologue := rfl
@[simp] theorem geometry_epilogue : (geometry cfg).epilogue = cfg.epilogue := rfl
@[simp] theorem geometry_cfaAt (k : Nat) : (geometry cfg).cfaAt k = cfg.cfaAt k := rfl
@[simp] theorem geometry_cfaLeaveAt (k : Nat) : (geometry cfg).cfaLeaveAt k = cfg.cfaLeaveAt k := rfl
end

@[simp] theorem geometry_slotOff (cfg : FrameConfig) (i : Nat) :
    (geometry cfg).slotOff i = cfg.slotOff i := cfg.slotOffsets_getD i

@[simp] theorem geometry_slotOut (cfg : FrameConfig) (i : Nat) :
    (geometry cfg).slotOut i = ((slotAt cfg.slots i).purpose == .outgoingArgs) := by
  show (cfg.slots.toArray.map (·.purpose == .outgoingArgs)).getD i false = _
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray, slotAt]
  cases cfg.slots[i]? <;> rfl

namespace FrameConfig

variable (cfg : FrameConfig)

theorem cfaAt_body : cfg.cfaAt cfg.prologue.length = cfg.bodyTrack.cfa := by
  simp [cfaAt, bodyTrack]

/-- **The geometry of each shape**, the table of the module docstring: for an entry `sp` `E`
with room for the frame, the body's `sp` `B`, the record, the body base, the depth at which the
saves are stored, `fpToCfa` and the CFA in the body. -/
theorem geometry_spec (E : Nat) :
    let g := geometry cfg
    (g.shape = .empty → g.bodyFromE E = E ∧ g.prologue = [] ∧ g.epilogue = [] ∧
      g.recordFromE = none ∧ g.fpToCfa = none) ∧
    (g.shape = .noRecord → g.bodyFromE E = E - g.N ∧ g.bodyBase = 0 ∧ g.recordFromE = none ∧
      g.fpToCfa = none ∧ g.storeDepth = g.P ∧ g.cfaAt g.prologue.length = ⟨dwarfSp, g.N⟩) ∧
    (g.shape = .onePush → g.bodyFromE E = E - g.N ∧ g.bodyBase = 16 ∧
      g.recordFromE = some g.N ∧ g.storeDepth = g.N ∧
      g.fpToCfa = (if cfg.fp then some g.N else none) ∧
      g.cfaAt g.prologue.length = (if cfg.fp then ⟨dwarfFp, g.N⟩ else ⟨dwarfSp, g.N⟩)) ∧
    (g.shape = .twoStep → g.bodyFromE E = E - g.N ∧ g.bodyBase = 0 ∧
      g.recordFromE = some g.P ∧ g.storeDepth = g.P ∧
      g.fpToCfa = (if cfg.fp then some g.P else none) ∧
      g.cfaAt g.prologue.length = (if cfg.fp then ⟨dwarfFp, g.P⟩ else ⟨dwarfSp, g.N⟩)) ∧
    (g.shape = .realigned →
      g.bodyFromE E = alignDown (E - g.N) (2 ^ cfg.maxLog2Align) ∧ g.bodyBase = 0 ∧
      g.recordFromE = some g.P ∧ g.storeDepth = g.P ∧ g.fpToCfa = some g.P ∧
      g.cfaAt g.prologue.length = ⟨dwarfFp, g.P⟩) := by
  have hb := cfg.bodyTrack_spec
  have hc := cfg.cfaAt_body
  simp only [geometry_shape, geometry_N, geometry_P, geometry_bodyBase, geometry_recordFromE,
    geometry_storeDepth, geometry_fpToCfa, geometry_bodyFromE, geometry_prologue,
    geometry_epilogue, geometry_cfaAt]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hN := cfg.shape_empty h
    have hrec : cfg.record = false := by
      cases hr : cfg.record
      · rfl
      · have := cfg.record_P hr; have : cfg.N = cfg.P + cfg.A_b := rfl; omega
    have hre : cfg.realign = false := by
      cases hr : cfg.realign
      · rfl
      · rw [cfg.fp_record (cfg.realign_fp hr)] at hrec; cases hrec
    have hfp : cfg.fp = false := by
      cases hf : cfg.fp
      · rfl
      · rw [cfg.fp_record hf] at hrec; cases hrec
    simp [bodyFromE, hre, hN, prologue, prologueOf, epilogue, epilogueOf, h, recordFromE, hrec, fpToCfa, hfp]
  · obtain ⟨hrec, -⟩ := cfg.shape_noRecord h
    have hre : cfg.realign = false := by
      cases hr : cfg.realign
      · rfl
      · rw [cfg.fp_record (cfg.realign_fp hr)] at hrec; cases hrec
    have hfp : cfg.fp = false := by
      cases hf : cfg.fp
      · rfl
      · rw [cfg.fp_record hf] at hrec; cases hrec
    rw [h] at hb
    simp [bodyFromE, hre, bodyBase, h, recordFromE, hrec, fpToCfa, hfp, storeDepth, hc, hb]
  · obtain ⟨hrec, hre, -, -⟩ := cfg.shape_onePush h
    rw [h] at hb
    refine ⟨by simp [bodyFromE, hre], by simp [bodyBase, h], by simp [recordFromE, hrec, h],
      by simp [storeDepth, h], ?_, ?_⟩
    · simp only [fpToCfa, recordFromE, hrec, h, ↓reduceIte]
    · rw [hc, hb]
  · obtain ⟨hrec, hre, -⟩ := cfg.shape_twoStep h
    rw [h] at hb
    refine ⟨by simp [bodyFromE, hre], by simp [bodyBase, h], by simp [recordFromE, hrec, h],
      by simp [storeDepth, h], ?_, ?_⟩
    · simp only [fpToCfa, recordFromE, hrec, h, reduceCtorEq, ↓reduceIte]
    · rw [hc, hb]
  · have hre := cfg.shape_realigned h
    have hfp := cfg.realign_fp hre
    have hrec := cfg.fp_record hfp
    rw [h] at hb
    refine ⟨by simp [bodyFromE, hre], by simp [bodyBase, h], by simp [recordFromE, hrec, h],
      by simp [storeDepth, h], by simp [fpToCfa, hfp, recordFromE, hrec, h], ?_⟩
    rw [hc, hb]

/-- **In `onePush`, the record does not overlap the slots**: the record is `[B, B + 16)`,
every slot is at or above `B + 16`, and `fpToCfa = N` with a frame pointer. -/
theorem onePush_record_below_slots (h : cfg.shape = .onePush) (i : Nat) :
    cfg.recordFromE = some cfg.N ∧ cfg.bodyBase = 16 ∧ 16 ≤ cfg.bodyBase + cfg.slotOff i ∧
      (cfg.fp = true → cfg.fpToCfa = some cfg.N) := by
  have hrec := (cfg.shape_onePush h).1
  refine ⟨by simp [recordFromE, hrec, h], by simp [bodyBase, h], by simp [bodyBase, h],
    fun hf => by simp [fpToCfa, hf, recordFromE, hrec, h]⟩

/-! ### The derived flags, the canary and the outgoing area's room (milestone 21)

The layout of protected and dynamic frames (step 21.2). `check` accepts the dynamic area and
`alloca` (step 21.5a) and the stack protector (step 21.7), but not both a protector and a dynamic
area; these theorems hold for every configuration (or every one that passes `checkLayout`). -/

/-- **A body area of 64 KiB or more forces a frame pointer** (Q7 a), so the prologue's probe
loop runs with the CFA on `x29`. -/
theorem large_fp (h : loopMin ≤ cfg.A_b) : cfg.fp = true :=
  cfg.fp_spec.2 (.inr (.inr (.inr h)))

/-- **And so a frame record.** -/
theorem large_record (h : loopMin ≤ cfg.A_b) : cfg.record = true :=
  cfg.fp_record (cfg.large_fp h)

/-- **The probe loop runs with the CFA on `x29`**: the CFA before every `probeLoop` step of the
prologue is `x29`-based (the loop comes after `setFp`: a frame of 64 KiB or more has a frame
pointer, `large_fp`, and a realigned one always has). -/
theorem probeLoop_fp {k q : Nat} (h : cfg.prologue[k]? = some (.probeLoop q)) :
    (cfg.cfaAt k).reg = dwarfFp := by
  unfold cfaAt
  unfold prologue prologueOf at h ⊢
  split at h
  · simp at h
  · rename_i hsh
    have hlt : cfg.A_b < loopMin := by
      have := (cfg.shape_noRecord hsh).1
      exact Nat.lt_of_not_le fun hc => by simp [cfg.large_record hc] at this
    refine (Step.not_loop (fun s hs => ?_) h).elim
    simp only [List.mem_append] at hs
    rcases hs with hs | hs
    · split at hs
      · simp at hs
      · simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · rfl
        · rw [headerProbe_mem hs]; rfl
    · exact descentSteps_noLoop hlt s hs
  · refine (Step.not_loop (fun s hs => ?_) h).elim
    split at hs <;> simp at hs <;> rcases hs with rfl | rfl <;> rfl
  · split at h
    · rename_i hfp
      simp only [hfp, ↓reduceIte] at h ⊢
      exact Step.loop_after_setFp (a := [.pushRecord cfg.P]) (by simp [Step.isLoop])
        (bodyDescent_keepsFp _ _) h _
    · rename_i hfp
      have hlt : cfg.A_b < loopMin := by
        exact Nat.lt_of_not_le fun hc => hfp (cfg.large_fp hc)
      refine (Step.not_loop (fun s hs => ?_) h).elim
      simp only [List.nil_append, List.mem_cons] at hs
      rcases hs with rfl | hs
      · rfl
      · exact bodyDescent_noLoop _ hlt s hs
  · split at h
    · rename_i hrp
      simp only [hrp, ↓reduceIte]
      have := Step.loop_after_setFp (a := [.pushRecord cfg.P])
        (b := probedDescent cfg.A_b ++ [.realign (Adjust.fromSp 0) cfg.maxLog2Align, .probe])
        (by simp [Step.isLoop]) (fun s hs => ?_) (by simpa using h) Track.entry
      · simpa using this
      · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hs
        rcases hs with hs | rfl | rfl
        · exact (probedDescent_descends _ s hs).keepsFp
        · trivial
        · trivial
    · refine (Step.not_loop (fun s hs => ?_) h).elim
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> rfl

/-- **The probe loop changes no CFA**: the CFA after a `probeLoop` step is the CFA before it. -/
theorem probeLoop_cfa {k q : Nat} (h : cfg.prologue[k]? = some (.probeLoop q)) :
    cfg.cfaAt (k + 1) = cfg.cfaAt k := by
  have hfp := cfg.probeLoop_fp h
  unfold cfaAt at hfp ⊢
  rw [List.take_add_one, h, Step.run_append]
  simp only [Option.toList_some, Step.run_cons, Step.run_nil, Step.apply]
  have hne : ¬dwarfFp = dwarfSp := by decide
  split
  · rename_i h'; rw [hfp] at h'; exact absurd h' hne
  · rfl

/-- **A stack protector forces a frame record**, leaf or not. -/
theorem protector_record (h : cfg.stackProtector = true) : cfg.record = true := by
  simp [record, h]

theorem dynamic_record (h : cfg.dynamic = true) : cfg.record = true :=
  cfg.fp_record (cfg.dynamic_fp h)

/-- **No `onePush` for protected or dynamic frames**: the record is never at `B`, below the
body area. -/
theorem noOnePush_shape (h : cfg.noOnePush = true) : cfg.shape ≠ .onePush := fun hs => by
  have := (cfg.shape_onePush hs).2.2.1
  rw [h] at this; cases this

theorem noOnePush_bodyBase (h : cfg.noOnePush = true) : cfg.bodyBase = 0 := by
  simp [bodyBase, cfg.noOnePush_shape h]

/-- **A protected frame is `twoStep` or `realigned`**: it has a record, above the body area. -/
theorem protected_shape (h : cfg.stackProtector = true) :
    cfg.shape = .twoStep ∨ cfg.shape = .realigned := by
  have hn : cfg.noOnePush = true := by simp [noOnePush, h]
  cases hre : cfg.realign
  · exact .inl ((cfg.shape_spec.2.2.2.1).2 ⟨cfg.protector_record h, hre, by simp [hn]⟩)
  · exact .inr (cfg.realign_shape hre)

/-- **A dynamic frame is `twoStep`**: `checkLayout` refuses over-aligned slots with a dynamic
area, so there is no realignment, and the record, `x29` and the CFA are fixed offsets from
`E`. -/
theorem dynamic_shape (h : cfg.dynamic = true) (hv : cfg.layoutValid = true) :
    cfg.shape = .twoStep := by
  have hn : cfg.noOnePush = true := by simp [noOnePush, h]
  have hre : cfg.realign = false := by
    have := (cfg.checkLayout_spec.1 hv).2.2.2.1
    cases hr : cfg.realign
    · rfl
    · exact absurd ⟨h, hr⟩ this
  exact (cfg.shape_spec.2.2.2.1).2 ⟨cfg.dynamic_record h, hre, by simp [hn]⟩

theorem canaryBytes_eq (h : cfg.stackProtector = true) : cfg.canaryBytes = 8 := by
  simp [canaryBytes, h]

/-- **The canary is the top 8 bytes of the body area.** -/
theorem canary_top (h : cfg.stackProtector = true) : cfg.canaryOff + 8 = cfg.A_b := by
  have h1 := cfg.bodyTop_le
  have h2 : cfg.bodyTop = cfg.bodyEnd + 8 := by simp [bodyTop, cfg.canaryBytes_eq h]
  unfold canaryOff; omega

/-- **The slots end at or below the canary.** -/
theorem bodyEnd_le_canary (h : cfg.stackProtector = true) : cfg.bodyEnd ≤ cfg.canaryOff := by
  have h1 := cfg.bodyTop_le
  have h2 : cfg.bodyTop = cfg.bodyEnd + 8 := by simp [bodyTop, cfg.canaryBytes_eq h]
  unfold canaryOff; omega

/-- **The canary is above every slot**, outgoing-argument slots included. -/
theorem slot_below_canary (h : cfg.stackProtector = true) {i : Nat}
    (hi : i < cfg.slots.length) :
    cfg.slotOff i + (slotAt cfg.slots i).size ≤ cfg.canaryOff :=
  Nat.le_trans (cfg.placement_bounds _ (cfg.mem_placement hi)).2 (cfg.bodyEnd_le_canary h)

/-- **The canary is above the outgoing area's room**: a callee writing its stack arguments
never reaches it. -/
theorem outPad_le_canary (h : cfg.stackProtector = true) : cfg.outPad ≤ cfg.canaryOff :=
  Nat.le_trans cfg.outPad_le_bodyEnd (cfg.bodyEnd_le_canary h)

/-- **The canary is 8-byte aligned** from the 16-aligned body base: its offset is `8 mod 16`. -/
theorem canary_aligned (h : cfg.stackProtector = true) : cfg.canaryOff % 16 = 8 := by
  have := cfg.A_b_mod16; have := cfg.canary_top h; omega

/-- **The body's parts**: the outgoing area's room, then the locals, then (with a protector)
the canary, in that order within the body area, with possible padding between them (they are
ordered and disjoint, not a partition). With `slot_ge_outPad`, `out_slot_within` and
`slot_below_canary`, no two of them overlap; with `areas_disjoint`, none overlaps the gap, the
record or the saves. -/
theorem bodyParts :
    cfg.outPad ≤ cfg.bodyEnd ∧ cfg.bodyEnd ≤ cfg.A_b ∧
      (cfg.stackProtector = true → cfg.bodyEnd ≤ cfg.canaryOff ∧ cfg.canaryOff + 8 = cfg.A_b) :=
  ⟨cfg.outPad_le_bodyEnd, cfg.bodyEnd_le, fun h => ⟨cfg.bodyEnd_le_canary h, cfg.canary_top h⟩⟩

/-- The body's `sp` is 16-byte aligned for every 16-aligned entry `sp`. -/
theorem bodyFromE_mod16 {E : Nat} (hE : E % 16 = 0) : cfg.bodyFromE E % 16 = 0 := by
  cases hre : cfg.realign
  · have := cfg.N_mod16; rw [cfg.bodyFromE_static hre]; omega
  · obtain ⟨-, h16⟩ := cfg.realign_pow hre
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h16)
      (Nat.dvd_of_mod_eq_zero (cfg.realign_aligned hre E)))

/-- **The canary's address is 8-byte aligned**, for every 16-aligned entry `sp`. -/
theorem canary_addr_aligned (h : cfg.stackProtector = true) {E : Nat} (hE : E % 16 = 0) :
    (cfg.bodyFromE E + cfg.canaryOff) % 8 = 0 := by
  have := cfg.bodyFromE_mod16 hE; have := cfg.canary_aligned h; omega

/-- **The canary is below the record**: from the canary's end, the realignment gap (if any)
reaches the record at `E − P`, and the saves lie above the record. No slot is involved, so this
holds for a frame with no static slots too. -/
theorem canary_below_record (h : cfg.stackProtector = true) {E : Nat} (hN : cfg.N ≤ E) :
    cfg.bodyFromE E + cfg.canaryOff + 8 + cfg.gap E = E - cfg.P ∧
      cfg.recordFromE = some cfg.P ∧ E - cfg.P + 16 ≤ E - cfg.G - cfg.Sv := by
  have hB := cfg.bodyFromE_add hN
  have hc := cfg.canary_top h
  have hrec := cfg.protector_record h
  have hP := cfg.P_ge
  have hr : cfg.recordSize = 16 := by simp [recordSize, hrec]
  have hNd : cfg.N = cfg.P + cfg.A_b := rfl
  have hsh := cfg.noOnePush_shape (by simp [noOnePush, h])
  refine ⟨by omega, by simp [recordFromE, hrec, hsh], by omega⟩

/-- **The canary lies between the locals and the frame record.** For a protected frame entered
with `sp = E` (`B = bodyFromE E`), every slot ends at or below the canary, the canary's end and
the realignment gap reach the record at `E − P` (which holds `x29` and the return address
`x30`), and the saved registers lie above the record. A contiguous overflow of a local towards
higher addresses therefore overwrites the canary before the record or any saved register. -/
theorem canary_between (h : cfg.stackProtector = true) {E : Nat} (hN : cfg.N ≤ E) {i : Nat}
    (hi : i < cfg.slots.length) :
    cfg.bodyFromE E + cfg.slotOff i + (slotAt cfg.slots i).size ≤
        cfg.bodyFromE E + cfg.canaryOff ∧
      cfg.bodyFromE E + cfg.canaryOff + 8 + cfg.gap E = E - cfg.P ∧
      cfg.recordFromE = some cfg.P ∧ E - cfg.P + 16 ≤ E - cfg.G - cfg.Sv := by
  have := cfg.slot_below_canary h hi
  exact ⟨by omega, cfg.canary_below_record h hN⟩

/-- **Without realignment the canary is just below the record**, at `E − P − 8`: `x29 − 8` when
there is a frame pointer (`fpToCfa = some P`). -/
theorem canary_fp (h : cfg.stackProtector = true) (hre : cfg.realign = false) {E : Nat}
    (hN : cfg.N ≤ E) :
    cfg.bodyFromE E + cfg.canaryOff = E - cfg.P - 8 ∧
      (cfg.fp = true → cfg.fpToCfa = some cfg.P) := by
  obtain ⟨h1, h2, -⟩ := cfg.canary_below_record h hN
  have hg : cfg.gap E = 0 := by simp [gap, hre]
  refine ⟨by omega, fun hf => by simp [fpToCfa, hf, h2]⟩

/-- **In a protected dynamic frame the canary is at `x29 − 8`**: there is a frame pointer, at
the record `E − P`, and the canary is the 8 bytes below it. -/
theorem canary_dyn (h : cfg.stackProtector = true) (hd : cfg.dynamic = true)
    (hv : cfg.layoutValid = true) {E : Nat} (hN : cfg.N ≤ E) :
    cfg.fpToCfa = some cfg.P ∧ cfg.bodyFromE E + cfg.canaryOff = E - cfg.P - 8 := by
  have hre : cfg.realign = false := by
    have hs := cfg.dynamic_shape hd hv
    cases hr : cfg.realign
    · rfl
    · rw [cfg.realign_shape hr] at hs; cases hs
  obtain ⟨h1, h2⟩ := cfg.canary_fp h hre hN
  exact ⟨h2 (cfg.dynamic_fp hd), h1⟩

end FrameConfig

/-- A frame configuration that passed `FrameConfig.check`. The frame code (step 17.4) takes
one, so it is never emitted for a configuration the check refuses. -/
structure CheckedFrameConfig where
  cfg : FrameConfig
  valid : cfg.valid = true

/-- The empty configuration, which is valid. -/
instance : Inhabited CheckedFrameConfig := ⟨⟨{}, by decide⟩⟩

/-- Check a configuration. -/
def FrameConfig.checked (cfg : FrameConfig) : Except String CheckedFrameConfig :=
  match h : cfg.check with
  | .ok _ => .ok ⟨cfg, by simp [FrameConfig.valid, h]⟩
  | .error e => .error e

/-- The layout of a frame, for consumers: its shape, where each slot is, and how big the frame
is. The properties are the `FrameConfig` theorems above. -/
structure FrameLayout where
  shape : Shape
  /-- A frame pointer is kept in `x29`. -/
  fp : Bool
  /-- The frame record is stored. -/
  record : Bool
  /-- `sp` is realigned to `2 ^ maxLog2Align`. -/
  realign : Bool
  /-- The callee-saved registers saved, in order. -/
  saves : List CalleeSaved
  /-- The stack the frame needs below the entry `sp`, without the realignment gap. -/
  frameBytes : Nat
  /-- Each slot's offset from `sp` in the body. -/
  spOffsets : List Nat
  deriving DecidableEq, Repr

/-- Lay out a frame. -/
def layout (cfg : FrameConfig) : FrameLayout where
  shape := cfg.shape
  fp := cfg.fp
  record := cfg.record
  realign := cfg.realign
  saves := cfg.saves
  frameBytes := cfg.frameBytes
  spOffsets := let b := cfg.bodyBase; cfg.slotOffsets.toList.map (b + ·)

/-- Each slot's offset from `sp` in the body: `bodyBase + slotOff i`. -/
theorem layout_spOffsets (cfg : FrameConfig) :
    (layout cfg).spOffsets = (List.range cfg.slots.length).map fun i => cfg.bodyBase + cfg.slotOff i := by
  apply List.ext_getElem
  · simp [layout, cfg.slotOffsets_size]
  · intro n h₁ h₂
    have hn : n < cfg.slotOffsets.size := by simpa [layout] using h₁
    simp only [layout, Array.getElem_toList, List.getElem_map, List.getElem_range]
    rw [← cfg.slotOffsets_getD n]
    simp [Array.getD, hn]

end AArch64Asm.Frame
