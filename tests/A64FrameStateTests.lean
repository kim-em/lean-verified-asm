/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Frame.Proof.FnStates
import A64FrameTraceTests

/-!
# The frame code's states on AArch64 (milestone 20, step 20.14d)

**The ghosts**, for a configuration of each shape and of each adjustment class (a 12-bit
immediate, a shifted immediate and a second one, `movz`/`movk x16` and a register `sub`), with
saved registers in pairs and an odd last one, a variadic function's general-purpose save
area, and the stack probes (milestone 21, step 21.3: probed page pieces below 64 KiB, the counted
probe loop from 64 KiB on, the realigned prologue's final probe):
* one op per executed instruction (`proOps_length`, `epiOps_length`, checked here on each): a
  prologue without a loop executes each instruction once, a looping one its loop's once per
  iteration;
* the ghost after each prologue and epilogue instruction, against the code (the instructions
  are listed beside each table);
* where `sp` is the entry's (`depth 0`): in the prologue, only before its first `sp` move; in
  the epilogue, only at its last index, the `ret`'s;
* what `x16` holds while it is live (the probe loop's count, the register class's
  `movz`/`movk x16` in the epilogue).

**The states**, at every state of every raw prefix:
* `CallExample`'s function through its trace decomposition (`ex_states`, from `ex_contractP`'s
  `FnSegments` by `FnSegments.states`), with each prologue state (`ex_pro`) and each epilogue
  state (`ex_epi`: at the `ldp`, at the `ret`, and the return after it, separately) read off;
  the entry's registers, `x16` included, from the zero-step prefix (`ex_entry`); and the linked
  activation's own prefixes (`ex_prefix`): each raw prefix's last state, through the split
  `FnStates` gives it, at each prologue and epilogue index, the `ret` and the return after it;
* a frame with saves (`twoVa_pro`, `twoVa_epi`: `sp`, the save slots and the general-purpose
  save area once stored, the pair right after its `stp`, the registers once reloaded), a
  realigned frame (`realVa_pro`, `realVa_epi`), a register-class epilogue (`twoBig_epi`: `sp`
  before and after the `add sp, sp, x16` that consumes the `movz`/`movk x16`) and a probe
  loop (`twoLoop_pro`: at every executed step of its 16 iterations, the instruction and `sp`),
  through `enter_states` and `leave_states` at any index of any unit.
-/

open AArch64Asm AArch64Asm.Frame Kraken.AArch64

namespace A64FrameStateTests

/-! ## The configurations -/

/-- `empty`: no frame, no code. -/
def emptyCfg : FrameConfig := { leaf := true }
/-- `noRecord` with saves: `sub sp, sp, #32`; `stp x19, x20, [sp, #8]`; `str x21, [sp, #24]`;
`sub sp, sp, #16`. -/
def leafSaves : FrameConfig := { leaf := true, saved := [.x21, .x19, .x20], slots := [{ size := 8 }] }
/-- `noRecord` without saves (`P = 0`), a body area beyond a page: `sub sp, sp, #1, lsl #12`;
`ldr xzr, [sp]`; `sub sp, sp, #560`; `ldr xzr, [sp]`. (A recordless frame's body area is below
64 KiB: at 64 KiB the frame pointer, so the record, is forced.) -/
def leafProbed : FrameConfig := { leaf := true, slots := [{ size := 0x1230 }] }
/-- `onePush`, `CallExample`'s frame: `stp x29, x30, [sp, #-16]!`; `add x29, sp, #0`. -/
def callEx : FrameConfig := { framePointer := true }
/-- `onePush` with saves: `stp x29, x30, [sp, #-32]!`; `stp x19, x20, [sp, #16]`. -/
def pushSaves : FrameConfig := { saved := [.x19, .x20] }
/-- `twoStep`, variadic, with a frame pointer and a probed body area:
`stp x29, x30, [sp, #-64]!`; `stp x19, x20`; `str x21`; `stp x6, x7`; `add x29, sp, #0`;
`sub sp, sp, #1, lsl #12`; `ldr xzr, [sp]`; `sub sp, sp, #912`; `ldr xzr, [sp]`. -/
def twoVa : FrameConfig :=
  { framePointer := true, saved := [.x19, .x20, .x21], slots := [{ size := 5000 }],
    start := some ⟨6, 0⟩ }
/-- `twoStep`, a register-class body area (the frame pointer forced): `stp x29, x30, [sp, #-32]!`;
`str x19`; `add x29, sp, #0`; `movz x16, #4097`; the probe loop; `sub sp, sp, #560`;
`ldr xzr, [sp]`. Its epilogue: `movz x16`; `movk x16`; `add sp, sp, x16, uxtx`; …. -/
def twoBig : FrameConfig := { saved := [.x19], slots := [{ size := 0x1001230 }] }
/-- `realigned`, variadic: `stp x29, x30, [sp, #-80]!`; `str x19`; three `stp`s of `x2`–`x7`;
`add x29, sp, #0`; `sub x16, sp, #64`; `and sp, x16, #-64`; `ldr xzr, [sp]`. -/
def realVa : FrameConfig :=
  { saved := [.x19], slots := [{ size := 64, log2Align := 6 }], start := some ⟨2, 0⟩ }
/-- `realigned`, a large body area, probed before the realignment: `stp x29, x30, [sp, #-16]!`;
`add x29, sp, #0`; `movz x16, #4097`; the probe loop; `sub sp, sp, #576`; `ldr xzr, [sp]`;
`sub x16, sp, #0`; `and sp, x16, #-4096`; `ldr xzr, [sp]`. -/
def realBig : FrameConfig := { slots := [{ size := 8, log2Align := 12 }, { size := 0x1001230 }] }

def cfgs : List FrameConfig :=
  [emptyCfg, leafSaves, leafProbed, callEx, pushSaves, twoVa, twoBig, realVa, realBig]

#guard cfgs.all (·.valid)
#guard cfgs.map (·.shape) == [.empty, .noRecord, .noRecord, .onePush, .onePush, .twoStep, .twoStep,
  .realigned, .realigned]

/-! ## One op per executed instruction -/

#guard cfgs.all fun c =>
  (geometry c).proOps.length == (geometry c).enterSteps &&
    ((geometry c).prologue.any Step.isLoop ||
      (geometry c).enterSteps == (geometry c).enterProg.length) &&
    (geometry c).epiOps.length == (geometry c).leaveProg.length
-- `twoBig`'s loop of 4097 pages: its four instructions executed each iteration, its label never.
#guard (geometry twoBig).enterSteps == (geometry twoBig).enterProg.length - 1 + 4 * 4096

/-! ## The ghost after each instruction -/

/-- A prologue ghost's `sp`, `x29`, record, saves and gp slots. -/
def proRow (g : ProGhost) : SpAt × Option SpAt × Bool × Nat × Nat :=
  (g.sp, g.fp, g.record, g.saves, g.gps)

/-- The prologue's ghosts at every index `0` to `L`: `Geometry.proGhosts`, one forward scan of
`proOps`, which is `proGhost` at every index (`Geometry.proGhosts_getElem?`, proved), where
mapping `proGhost` over every index would refold each prefix: quadratic, 16k indices for
`twoBig`'s 4097-page loop. -/
def proGhosts (c : FrameConfig) : List ProGhost := (geometry c).proGhosts

/-- The prologue's ghosts, at indices `0` to `L`, from the scan. -/
def proTable (c : FrameConfig) : List (SpAt × Option SpAt × Bool × Nat × Nat) :=
  (proGhosts c).map proRow

/-- The prologue's ghosts at the indices `ks` only (`proGhost`, one fold each). -/
def proRows (c : FrameConfig) (ks : List Nat) : List (SpAt × Option SpAt × Bool × Nat × Nat) :=
  ks.map fun k => proRow ((geometry c).proGhost k)

/-- The last four indices of the prologue, `L − 3` to `L`. -/
def lastFour (c : FrameConfig) : List Nat :=
  (List.range 4).map ((geometry c).enterSteps - 3 + ·)

/-- A 256 MiB leaf body area: a 65536-page probe loop. Its trace builds in constant stack
(`iterOps` and `iterPcs` evaluate as their tail-recursive forms, `@[csimp]`), so querying it
does not overflow an 8 MiB stack (Codex's PR #197 round-4 reproducer; the lakefile runs this
module with `--tstack=8192`). -/
def huge : FrameConfig := { leaf := true, slots := [{ size := 0x10000000 }] }

#guard ((geometry huge).proGhost 0).sp == .depth 0
#guard (geometry huge).proPc 0 == 0
#guard (geometry huge).enterSteps == (geometry huge).enterProg.length - 1 + 4 * 65535

/-- The epilogue's ghosts, at indices `0` to `Lℓ`: `sp`, the registers reloaded, the record. -/
def epiTable (c : FrameConfig) : List (SpAt × List CalleeSaved × Bool) :=
  (List.range ((geometry c).epiOps.length + 1)).map fun k =>
    let g := (geometry c).epiGhost k
    (g.sp, (geometry c).reloadedRegs g.reloads, g.popped)

open SpAt in
#guard proTable emptyCfg == [(depth 0, none, false, 0, 0)]
open SpAt in
#guard epiTable emptyCfg == [(depth 0, [], false)]

open SpAt in
#guard proTable leafSaves ==
  [(depth 0, none, false, 0, 0), (depth 32, none, false, 0, 0), (depth 32, none, false, 2, 0),
   (depth 32, none, false, 3, 0), (depth 48, none, false, 3, 0)]
-- `add sp, sp, #16`; `ldr x21`; `ldp x19, x20`; `add sp, sp, #32`.
open SpAt in
#guard epiTable leafSaves ==
  [(depth 48, [], false), (depth 32, [], false), (depth 32, [.x21], false),
   (depth 32, [.x21, .x19, .x20], false), (depth 0, [.x21, .x19, .x20], false)]

open SpAt in
#guard proTable leafProbed ==
  [(depth 0, none, false, 0, 0), (depth 4096, none, false, 0, 0), (depth 4096, none, false, 0, 0),
   (depth 4656, none, false, 0, 0), (depth 4656, none, false, 0, 0)]
-- `add sp, sp, #560`; `add sp, sp, #1, lsl #12`.
open SpAt in
#guard epiTable leafProbed ==
  [(depth 4656, [], false), (depth 4096, [], false), (depth 0, [], false)]

open SpAt in
#guard proTable callEx ==
  [(depth 0, none, false, 0, 0), (depth 16, none, true, 0, 0), (depth 16, some (depth 16), true, 0, 0)]
-- `ldp x29, x30, [sp], #16`.
open SpAt in
#guard epiTable callEx == [(depth 16, [], false), (depth 0, [], true)]

open SpAt in
#guard proTable pushSaves ==
  [(depth 0, none, false, 0, 0), (depth 32, none, true, 0, 0), (depth 32, none, true, 2, 0)]
-- `ldp x19, x20, [sp, #16]`; `ldp x29, x30, [sp], #32`.
open SpAt in
#guard epiTable pushSaves ==
  [(depth 32, [], false), (depth 32, [.x19, .x20], false), (depth 0, [.x19, .x20], true)]

open SpAt in
#guard proTable twoVa ==
  [(depth 0, none, false, 0, 0), (depth 64, none, true, 0, 0), (depth 64, none, true, 2, 0),
   (depth 64, none, true, 3, 0), (depth 64, none, true, 3, 2),
   (depth 64, some (depth 64), true, 3, 2), (depth 4160, some (depth 64), true, 3, 2),
   (depth 4160, some (depth 64), true, 3, 2), (depth 5072, some (depth 64), true, 3, 2),
   (depth 5072, some (depth 64), true, 3, 2)]
-- `add sp, sp, #912`; `add sp, sp, #1, lsl #12`; `ldr x21`; `ldp x19, x20`;
-- `ldp x29, x30, [sp], #64`.
open SpAt in
#guard epiTable twoVa ==
  [(depth 5072, [], false), (depth 4160, [], false), (depth 64, [], false),
   (depth 64, [.x21], false), (depth 64, [.x21, .x19, .x20], false),
   (depth 0, [.x21, .x19, .x20], true)]

-- The record, `str x19`, `add x29`, `movz x16`, then the loop: each iteration's
-- `sub sp, sp, #1, lsl #12` moves `sp` a page down, its probe, `sub x16` and `cbnz` do not.
open SpAt in
#guard proRows twoBig (List.range 8) ==
  [(depth 0, none, false, 0, 0), (depth 32, none, true, 0, 0), (depth 32, none, true, 1, 0),
   (depth 32, some (depth 32), true, 1, 0), (depth 32, some (depth 32), true, 1, 0),
   (depth 4128, some (depth 32), true, 1, 0), (depth 4128, some (depth 32), true, 1, 0),
   (depth 4128, some (depth 32), true, 1, 0)]
-- The last iteration's `cbnz`, `sub sp, sp, #560`, its probe, the end.
open SpAt in
#guard proRows twoBig (lastFour twoBig) ==
  [(depth 0x1001020, some (depth 32), true, 1, 0), (depth 0x1001020, some (depth 32), true, 1, 0),
   (depth 0x1001250, some (depth 32), true, 1, 0), (depth 0x1001250, some (depth 32), true, 1, 0)]
-- `movz x16`; `movk x16`; `add sp, sp, x16, uxtx`; `ldr x19`; `ldp x29, x30, [sp], #32`.
open SpAt in
#guard epiTable twoBig ==
  [(depth 0x1001250, [], false), (depth 0x1001250, [], false), (depth 0x1001250, [], false),
   (depth 32, [], false), (depth 32, [.x19], false), (depth 0, [.x19], true)]

open SpAt in
#guard proTable realVa ==
  [(depth 0, none, false, 0, 0), (depth 80, none, true, 0, 0), (depth 80, none, true, 1, 0),
   (depth 80, none, true, 1, 2), (depth 80, none, true, 1, 4), (depth 80, none, true, 1, 6),
   (depth 80, some (depth 80), true, 1, 6), (depth 80, some (depth 80), true, 1, 6),
   (body, some (depth 80), true, 1, 6), (body, some (depth 80), true, 1, 6)]
-- `add sp, x29, #0`; `ldr x19`; `ldp x29, x30, [sp], #80`.
open SpAt in
#guard epiTable realVa ==
  [(body, [], false), (depth 80, [], false), (depth 80, [.x19], false), (depth 0, [.x19], true)]

-- The record, `add x29`, `movz x16`, then the loop.
open SpAt in
#guard proRows realBig (List.range 5) ==
  [(depth 0, none, false, 0, 0), (depth 16, none, true, 0, 0),
   (depth 16, some (depth 16), true, 0, 0), (depth 16, some (depth 16), true, 0, 0),
   (depth 4112, some (depth 16), true, 0, 0)]
-- The probe after the descent, `sub x16, sp, #0`, `and sp, x16, #-4096` (to the body's `B`),
-- its probe, the end.
open SpAt in
#guard proRows realBig (lastFour realBig) ==
  [(depth 0x1001250, some (depth 16), true, 0, 0), (depth 0x1001250, some (depth 16), true, 0, 0),
   (body, some (depth 16), true, 0, 0), (body, some (depth 16), true, 0, 0)]
-- `add sp, x29, #0`; `ldp x29, x30, [sp], #16`.
open SpAt in
#guard epiTable realBig == [(body, [], false), (depth 16, [], false), (depth 0, [], true)]

/-! ## Where `sp` is the entry's -/

/-- The prologue's indices before its first `sp` move: `0` to the length of its prefix of ops
that do not move `sp`. -/
def beforeFirstMove (c : FrameConfig) : List Nat :=
  List.range (((geometry c).proOps.takeWhile fun o => match o with
      | .push _ | .down _ | .realign => false
      | _ => true).length + 1)

-- In the prologue, `sp` is the entry's exactly before its first move (and throughout an empty
-- frame); in the epilogue, exactly at its last index (the `ret`'s).
#guard cfgs.all fun c =>
  (((proGhosts c).zipIdx.filter fun (g, _) => g.sp == .depth 0).map (·.2)) == beforeFirstMove c
#guard cfgs.all fun c =>
  ((List.range ((geometry c).epiOps.length + 1)).filter fun k =>
      ((geometry c).epiGhost k).sp == .depth 0) == [(geometry c).epiOps.length]
#guard beforeFirstMove leafProbed == [0]
#guard beforeFirstMove twoBig == [0]


/-! ## What `x16` holds -/

-- The probe loop's count: `movz x16, #4097`, then each iteration's `sub x16, x16, #1`.
#guard (List.range 8).map (fun k => ((geometry realBig).proGhost k).x16) ==
  [none, none, none, some (.const 4097), some (.const 4097), some (.const 4097), some (.const 4096),
   some (.const 4096)]
-- `movz`; `movk`; `add sp, sp, x16, uxtx`; `ldr x19`; `ldp x29, x30, [sp], #32`.
#guard (List.range ((geometry twoBig).epiOps.length + 1)).map
    (fun k => ((geometry twoBig).epiGhost k).x16) ==
  [none, some (.const 0x1230), some (.const 0x1001230), some (.const 0x1001230),
   some (.const 0x1001230), some (.const 0x1001230)]

/-! ## `CallExample` at every state, through `FnSegments`

`ex_states`: `ex_contractP`'s trace decomposition with each prologue and epilogue state's
description (`FnSegments.states`). Then each such state, at each index: `ex_pro` (the prologue:
the entry, and after the record's push), `ex_entry` (the entry's registers, all of them, from the
zero-step prefix), and `ex_epi` (the epilogue: at the `ldp`, at the `ret`, and the return after
it, separately). -/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64.Stack Kraken.Stack Std.ExtHashMap VerifiedAsm AArch64Asm.Link
open AArch64Asm.Frame.CallExample A64FrameTraceTests

theorem ex_states [PACFunction] (off : Int64) [l : WellFormedLayout (exUnit off)]
    (M : LinkModel) (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int)
    (e : Nat) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (h4 : A64Layout (exUnit off))
    (hnull : null "ex_helper" = false)
    (hval : M.addrValue null "ex_helper" = some (addr (off := off) 5))
    (hsite : M.Call26At null T (addr (off := off) 2) "ex_helper" off)
    (hT : T "ex_helper" 0 (addr (off := off) 2).toInt = some (addr (off := off) 5).toInt)
    (hroom : 16 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed exCfg.cfg e t) R ra t)
    (hra : ∀ k ≤ 5, ra ≠ addr (off := off) k) :
    let hU := exUnit_eq off
    let X := (exUnit off).toExecutable
    ∃ I, @FnStates _ exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0
      M.resolver X e R R ra (fun _ _ => True) t I (fun _ _ => True) := by
  intro hU X
  have h := (ex_contractP off M null T e R ra t h4 hnull hval hsite hT hroom hcall hra).2
  have hs := fun I => @FnSegments.states _ exCfg exParts [] (exFl off) helper (castLayout hU l)
    M.resolver e R R ra (fun _ _ => True) t I (fun _ _ => True) "ex_fn" (exParts_linked off)
    (by have : (geometry exCfg.cfg).N + exCfg.cfg.realignMax = 16 := rfl; omega) hcall
    (fun h => absurd h (by decide))
  simp only [toExecutable_cast hU l] at hs
  exact ⟨_, hs _ h⟩

/-- The prologue's ghosts. -/
theorem ex_proGhost_0 : (geometry exCfg.cfg).proGhost 0 = {} := by decide
theorem ex_proGhost_1 :
    (geometry exCfg.cfg).proGhost 1 = { sp := .depth 16, record := true } := by decide
theorem ex_epiGhost_0 : (geometry exCfg.cfg).epiGhost 0 = { sp := .depth 16 } := by decide
theorem ex_epiGhost_1 :
    (geometry exCfg.cfg).epiGhost 1 = { sp := .depth 0, popped := true } := by decide

/-- **`CallExample`'s prologue states**: at the entry, `sp = E` and `x29` the caller's; after the
`stp x29, x30, [sp, #-16]!`, `sp = E − 16`, `x29` the caller's, and the record's cells at
`E − 16` hold the caller's `x29` and `ra`. Every other register but `x16` is as on entry at
both. -/
theorem ex_pro [PACFunction] {W : Code} [Layout W] {e : Nat} {R : Mem 64 → Prop} {ra : Int64}
    {t : MachineData}    {u : MachineState} (h : ProStateAt exCfg W 0 e R ra t u) :
    let E := t.regs.SP.toBitVec
    (∀ r, r ≠ .X16 → r ≠ .X29 → u.data.regs.getXReg r = t.regs.getXReg r) ∧
      u.data.regs.X29 = t.regs.X29 ∧
      ((u.pc = W.toExecutable.addrOf 0 ∧ u.data.regs.SP.toBitVec = E) ∨
        (u.pc = W.toExecutable.addrOf 1 ∧ u.data.regs.SP.toBitVec = below E 16 ∧
          (u.data.dmem =⋆ (Cell t.regs.X29 (below E 16) ⋆ RaCell ra (below E 16 + 8)) ⋆
            fun _ => True))) := by
  intro E
  rcases h with ⟨h0, -⟩ | ⟨k, hk, hpc, hat⟩
  · exact absurd h0 (by decide)
  have hs0 : (sign exCfg).prog.length = 0 := rfl
  have hlr : exCfg.cfg.lr t.pauth ra t.regs.SP.toBitVec = ra := Pac.lr_noPac rfl _ _ _
  simp only [hlr, show exCfg.cfg.pacRet.isSome = false from rfl, Bool.false_eq_true,
    ↓reduceIte] at hat
  rw [hs0, Nat.add_zero] at hpc
  have hn : enterSteps exCfg = 2 := by decide
  have hk' : ∀ k < 2, proPc exCfg k = k := by decide
  rw [hn] at hk
  rw [hk' k hk] at hpc
  have hregs := hat.2.2.2.2.2.2.2.1
  have hx29 : u.data.regs.X29 = t.regs.X29 := by
    have h29 := hat.2.2.2.2.2.2.1
    have : ((geometry exCfg.cfg).proGhost k).fp = none := by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · rw [ex_proGhost_0]
      · rw [ex_proGhost_1]
    rw [this] at h29
    exact UInt64.toBitVec_inj.mp h29
  refine ⟨hregs, hx29, ?_⟩
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · refine .inl ⟨by simpa using hpc, ?_⟩
    have := hat.2.2.2.2.2.1
    rw [ex_proGhost_0] at this
    simpa [SpAt.value] using this
  · refine .inr ⟨by simpa using hpc, ?_, ?_⟩
    · have := hat.2.2.2.2.2.1
      rw [ex_proGhost_1] at this
      simpa [SpAt.value] using this
    · have := hat.saved
      rw [ex_proGhost_1] at this
      have hrec : exCfg.cfg.recordFromE = some 16 := by decide
      simpa [ProStored, Geometry.RecordCell, hrec, sepAll, Std.ExtHashMap.emp_sep] using this

/-- **The entry, every register**: the zero-step prefix's state is the entry's, so every
register, `x16` included, is as on entry (`ProAt 0` leaves `x16` free). -/
theorem ex_entry [PACFunction] {Rs : SymbolResolver} {X : Executable} {S : MachineState → Prop}
    {t : MachineData} {a : Int64}    {u : MachineState} (h : Reach machine Rs X S ⟨t, a⟩ [] u) :
    u.pc = a ∧ u.data.regs.SP = t.regs.SP ∧ ∀ r, u.data.regs.getXReg r = t.regs.getXReg r := by
  suffices H : ∀ {tr u}, Reach machine Rs X S ⟨t, a⟩ tr u → tr = [] →
      u.pc = a ∧ u.data.regs.SP = t.regs.SP ∧ ∀ r, u.data.regs.getXReg r = t.regs.getXReg r from
    H h rfl
  intro tr u h htr
  cases h with
  | refl => exact ⟨rfl, rfl, fun _ => rfl⟩
  | step _ _ _ => exact absurd htr (by simp)

/-- **`CallExample`'s epilogue states**, from an exit state `s` in `FrameInv`: at the
`ldp x29, x30, [sp], #16`, `sp = E − 16` with the unwind cells intact; at the `ret`, `sp = E`,
`x29` the caller's, `x30 = ra` and memory the exit's; and, separately, the return after it, the
same data at `pc = ra`. -/
theorem ex_epi [PACFunction] {W : Code} [Layout W] {e : Nat} {R' : Mem 64 → Prop} {ra : Int64}
    {t s : MachineData} {j : Nat} {u : MachineState} (hs : FrameInv exCfg.cfg e R' ra t s)
    (h : EpiStateAt exCfg W 0 j ra t s u) :
    let E := t.regs.SP.toBitVec
    (u.pc = W.toExecutable.addrOf (2 + j) ∧ u.data.regs.SP.toBitVec = below E 16 ∧
        UnwindCells exCfg.cfg ra t u.data) ∨
      (u.pc = W.toExecutable.addrOf (2 + j + 1) ∧ u.data.regs.SP.toBitVec = E ∧
        u.data.regs.X29 = t.regs.X29 ∧ u.data.regs.X30.toBitVec = ra.toBitVec ∧
        memory u.data = memory s) ∨
      (u.pc = ra ∧ u.data.regs.SP.toBitVec = E ∧ u.data.regs.X29 = t.regs.X29 ∧
        u.data.regs.X30.toBitVec = ra.toBitVec ∧ memory u.data = memory s) := by
  intro E
  have hLl : (leave exCfg).prog.length = 1 := rfl
  have hL : headLen exCfg = 2 := rfl
  have hlr : exCfg.cfg.lr t.pauth ra t.regs.SP.toBitVec = ra := Pac.lr_noPac rfl _ _ _
  rcases h with ⟨k, hk, hpc, hat⟩ | ⟨hadj, -⟩ | ⟨hret, v, hat, hv⟩
  · rw [hlr] at hat
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · refine .inl ⟨by simpa [hL] using hpc, ?_, hat.unwindCells hs⟩
      have := hat.2.2.2.2.2.1
      rw [ex_epiGhost_0] at this
      simpa [SpAt.value] using this
    · have hsp := hat.2.2.2.2.2.1
      have hpop := hat.2.2.2.2.2.2.2.1
      rw [ex_epiGhost_1] at hsp hpop
      obtain ⟨h29, h30⟩ := hpop rfl
      exact .inr (.inl ⟨by simpa [hL] using hpc, by simpa [SpAt.value] using hsp, h29, h30,
        hat.1⟩)
  · exact absurd hadj (by decide)
  · have hv' : u.data = v := by rw [hv]; rfl
    rw [hlr, hLl, ← hv'] at hat
    have hpop := hat.2.2.2.2.2.2.2.1
    rw [ex_epiGhost_1] at hpop
    obtain ⟨h29, h30⟩ := hpop rfl
    exact .inr (.inr ⟨hret.1, hret.2, h29, h30, hat.1⟩)


/-- **`CallExample`'s linked activation, state by state**: on every raw prefix of its run to the
first return, through `ex_states`'s `FnStates`, the prefix's last state is, at the zero-step prefix, the entry with every register as on entry,
and in any case one of
* the entry's address: `sp = E`, `x29` and every register but `x16` as on entry;
* after the record's push: `sp = E − 16`, the record's cells the caller's `x29` and `ra`;
* a body state, from a start in `FrameInv`;
* the epilogue's `ldp`, at `sp = E − 16` with the unwind cells intact;
* the `ret`, at `sp = E` with `x29`, `x30` the caller's and memory the exit's;
* the return after it, at `pc = ra`, with the same data. -/
theorem ex_prefix [PACFunction] (off : Int64) [l : WellFormedLayout (exUnit off)]
    (M : LinkModel) (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int)
    (e : Nat) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (h4 : A64Layout (exUnit off))
    (hnull : null "ex_helper" = false)
    (hval : M.addrValue null "ex_helper" = some (addr (off := off) 5))
    (hsite : M.Call26At null T (addr (off := off) 2) "ex_helper" off)
    (hT : T "ex_helper" 0 (addr (off := off) 2).toInt = some (addr (off := off) 5).toInt)
    (hroom : 16 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed exCfg.cfg e t) R ra t)
    (hra : ∀ k ≤ 5, ra ≠ addr (off := off) k) {tr : List (MachineState × List Bool)}
    {u : MachineState}
    (hr : Reach machine M.resolver (exUnit off).toExecutable
      (Returned ra t.regs.SP.toBitVec) ⟨t, addr (off := off) 0⟩ tr u) :
    let E := t.regs.SP.toBitVec
    (tr = [] → u.pc = addr (off := off) 0 ∧ ∀ r, u.data.regs.getXReg r = t.regs.getXReg r) ∧
    ((u.pc = addr (off := off) 0 ∧ u.data.regs.SP.toBitVec = E ∧ u.data.regs.X29 = t.regs.X29 ∧
        ∀ r, r ≠ .X16 → r ≠ .X29 → u.data.regs.getXReg r = t.regs.getXReg r) ∨
      (u.pc = addr (off := off) 1 ∧ u.data.regs.SP.toBitVec = below E 16 ∧
        u.data.regs.X29 = t.regs.X29 ∧
        (u.data.dmem =⋆ (Cell t.regs.X29 (below E 16) ⋆ RaCell ra (below E 16 + 8)) ⋆
          fun _ => True)) ∨
      (∃ s, FrameInv exCfg.cfg e R ra t s ∧ SpAligned u.data) ∨
      (∃ s, FrameInv exCfg.cfg e R ra t s ∧ u.pc = addr (off := off) 3 ∧
        u.data.regs.SP.toBitVec = below E 16 ∧ UnwindCells exCfg.cfg ra t u.data) ∨
      (∃ s, FrameInv exCfg.cfg e R ra t s ∧ u.pc = addr (off := off) 4 ∧
        u.data.regs.SP.toBitVec = E ∧ u.data.regs.X29 = t.regs.X29 ∧
        u.data.regs.X30.toBitVec = ra.toBitVec ∧ memory u.data = memory s) ∨
      (∃ s, FrameInv exCfg.cfg e R ra t s ∧ u.pc = ra ∧ u.data.regs.SP.toBitVec = E ∧
        u.data.regs.X29 = t.regs.X29 ∧ u.data.regs.X30.toBitVec = ra.toBitVec ∧
        memory u.data = memory s)) := by
  intro E
  have hU := exUnit_eq off
  obtain ⟨I, hst⟩ := ex_states off M null T e R ra t h4 hnull hval hsite hT hroom hcall hra
  have hexits : exits exCfg exParts = [1] := rfl
  have hcast := toExecutable_cast hU l
  have ha : ∀ k, (@List.toExecutable _ _ ([] ++ (exFl off ++ helper))
      (castLayout hU l).toLayout).addrOf k = addr (off := off) k := fun k => by rw [hcast]
  have hr' := hr
  rw [← ha 0] at hr'
  refine ⟨fun h0 => ?_, ?_⟩
  · subst h0
    obtain ⟨hpc, -, hregs⟩ := ex_entry hr
    exact ⟨hpc, hregs⟩
  have hlr : exCfg.cfg.lr t.pauth ra t.regs.SP.toBitVec = ra := Pac.lr_noPac rfl _ _ _
  unfold FnStates FnSegmentsBy at hst
  simp only [hlr] at hst
  rcases hst tr u hr' with ⟨-, -, ⟨-, hpa⟩, -⟩ |
      ⟨tr₁, m, tr₂, -, -, -, -, -, hfi, -, -, ⟨-, -, ⟨hsa, -⟩, -⟩ |
        ⟨-, m', -, -, -, -, -, hfi', -, -, j, hj, -, -, -, -, -, hepi⟩⟩
  · -- The prologue.
    obtain ⟨hregs, h29, hpc⟩ := @ex_pro _ _ (castLayout hU l).toLayout _ _ _ _ _ hpa
    rw [ha, ha] at hpc
    rcases hpc with ⟨hpc, hsp⟩ | ⟨hpc, hsp, hmem⟩
    · exact .inl ⟨hpc, hsp, h29, hregs⟩
    · exact .inr (.inl ⟨hpc, hsp, h29, hmem⟩)
  · exact .inr (.inr (.inl ⟨m.data, hfi, hsa⟩))
  · rw [hexits, List.mem_singleton] at hj
    subst hj
    rcases @ex_epi _ _ (castLayout hU l).toLayout _ _ _ _ _ _ _ hfi' hepi with
        ⟨hpc, hsp, hun⟩ | ⟨hpc, hsp, h29, h30, hmem⟩ |
        ⟨hpc, hsp, h29, h30, hmem⟩
    · rw [ha] at hpc
      exact .inr (.inr (.inr (.inl ⟨m'.data, hfi', hpc, hsp, hun⟩)))
    · rw [ha] at hpc
      exact .inr (.inr (.inr (.inr (.inl ⟨m'.data, hfi', hpc, hsp, h29, h30, hmem⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨m'.data, hfi', hpc, hsp, h29, h30, hmem⟩))))

/-! ## A frame with saves, at every state

`twoVa` (`twoStep`, variadic, a frame pointer, an odd number of saves, a shifted body area), at
every state of every raw prefix of its prologue (`enter_states`) and of its epilogue and `ret`
(`leave_states`), wherever they are in a unit: `sp` at each index, the saved registers' and the
general-purpose save area's cells once stored, and the registers once reloaded. -/

def twoVaC : CheckedFrameConfig := ⟨twoVa, by decide⟩

/-- `(A ⋆ B ⋆ C) ⋆ True` gives `B ⋆ True`. -/
theorem sep_mid_true {A B C : Mem 64 → Prop} {m : Mem 64} (h : ((A ⋆ B ⋆ C) ⋆ fun _ => True) m) :
    (B ⋆ fun _ => True) m := by
  simp only [Std.ExtHashMap.sep_assoc] at h
  rw [Std.ExtHashMap.sep_comm_l] at h
  exact sep_mono (fun _ h => h) (fun _ _ => trivial) h

/-- `(A ⋆ B ⋆ C) ⋆ True` gives `A ⋆ True`. -/
theorem sep_left_true {A B C : Mem 64 → Prop} {m : Mem 64} (h : ((A ⋆ B ⋆ C) ⋆ fun _ => True) m) :
    (A ⋆ fun _ => True) m := by
  simp only [Std.ExtHashMap.sep_assoc] at h
  exact sep_mono (fun _ h => h) (fun _ _ => trivial) h

/-- `twoVa`'s prologue depths, index by index (each probe after its `sub`). -/
def twoVaProDepth : List Nat := [0, 64, 64, 64, 64, 64, 4160, 4160, 5072, 5072]

theorem twoVa_proGhost : ∀ k < 10,
    ((geometry twoVaC.cfg).proGhost k).sp = .depth (twoVaProDepth.getD k 0) ∧
    proPc twoVaC k = k ∧
    (k = 2 → ((geometry twoVaC.cfg).proGhost k).saves = 2) ∧
    (3 ≤ k → ((geometry twoVaC.cfg).proGhost k).saves = 3) ∧
    (4 ≤ k → ((geometry twoVaC.cfg).proGhost k).gps = 2) := by decide

/-- The first `n` of a list's cells, from all of them. -/
theorem sepAll_take_true (n : Nat) {l : List (Mem 64 → Prop)} {m : Mem 64}
    (h : (sepAll l ⋆ fun _ => True) m) : (sepAll (l.take n) ⋆ fun _ => True) m := by
  rw [← List.take_append_drop n l, sepAll_append, Std.ExtHashMap.sep_assoc] at h
  exact sep_mono (fun _ h => h) (fun _ _ => trivial) h

/-- **`twoVa`'s prologue at every state**: at its index `k`, `sp = E − twoVaProDepth[k]`; from
`k = 2` (right after `stp x19, x20`) the cells of `x19` and `x20` hold their entry values, and
from `k = 3` (after `str x21`) all the saved registers' cells;
from `k = 4` (after `stp x6, x7`) the general-purpose save area's. -/
theorem twoVa_pro [PACFunction] (Rs : SymbolResolver) {W : Code} [WellFormedLayout W] {i : Nat}
    (hW : CodeAt W i (enter twoVaC).prog) {e : Nat} {R : Mem 64 → Prop} {ra : Int64}
    {t : MachineData}
    (hroom : (geometry twoVaC.cfg).N + twoVaC.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed twoVaC.cfg e t) R ra t) {tr : List (MachineState × List Bool)}
    {u : MachineState}
    (hr : Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + 9)) ⟨t, W.toExecutable.addrOf i⟩ tr u) :
    let E := t.regs.SP.toBitVec
    u.pc = W.toExecutable.addrOf (i + tr.length) ∧
      u.data.regs.SP.toBitVec = below E (twoVaProDepth.getD tr.length 0) ∧
      (2 ≤ tr.length → u.data.dmem =⋆ sepAll [Cell (t.regs.getXReg .X19) (below E 40),
        Cell (t.regs.getXReg .X20) (below E 32)] ⋆ fun _ => True) ∧
      (3 ≤ tr.length → u.data.dmem =⋆ sepAll [Cell (t.regs.getXReg .X19) (below E 40),
        Cell (t.regs.getXReg .X20) (below E 32), Cell (t.regs.getXReg .X21) (below E 24)] ⋆
          fun _ => True) ∧
      (4 ≤ tr.length → u.data.dmem =⋆ sepAll [Cell (t.regs.getXReg .X6) (below E 16),
        Cell (t.regs.getXReg .X7) (below E 8)] ⋆ fun _ => True) := by
  intro E
  have hL : (enter twoVaC).prog.length = 9 := rfl
  obtain ⟨hle, hpc, -, hat⟩ := enter_states twoVaC Rs hW hroom hcall (S := fun st =>
    st.pc = W.toExecutable.addrOf (i + 9)) (fun _ h => by rw [hL] at h; exact h) hr
  have hn : enterSteps twoVaC = 9 := by decide
  rw [hn] at hle
  obtain ⟨hsp, hk, hsv2, hsv, hgp⟩ := twoVa_proGhost tr.length (by omega)
  rw [hk] at hpc
  have hsr : (geometry twoVaC.cfg).saveRegs = [(.X19, 40), (.X20, 32), (.X21, 24)] := by decide
  have hgs : (geometry twoVaC.cfg).gpSlots = [(.X6, 16), (.X7, 8)] := by decide
  refine ⟨hpc, ?_, fun h2 => ?_, fun h3 => ?_, fun h4 => ?_⟩
  · have := hat.2.2.2.2.2.1
    rwa [hsp] at this
  · have := sepAll_take_true 2 (sep_mid_true hat.saved)
    rcases (by omega : tr.length = 2 ∨ 3 ≤ tr.length) with h | h
    · rw [hsv2 h, hsr] at this
      simpa using this
    · rw [hsv h, hsr] at this
      simpa using this
  · have := sep_mid_true hat.saved
    rw [hsv h3, hsr] at this
    simpa using this
  · have := sep_left_true hat.saved
    rw [hgp h4, hgs] at this
    simpa using this

/-- `twoVa`'s epilogue depths, index by index (the `ret` last). -/
def twoVaEpiDepth : List Nat := [5072, 4160, 64, 64, 64, 0]

theorem twoVa_epiGhost : ∀ k < 6, ((geometry twoVaC.cfg).epiGhost k).sp = .depth (twoVaEpiDepth.getD k 0) ∧
    (3 ≤ k → .x21 ∈ (geometry twoVaC.cfg).reloadedRegs ((geometry twoVaC.cfg).epiGhost k).reloads) ∧
    (4 ≤ k → .x19 ∈ (geometry twoVaC.cfg).reloadedRegs ((geometry twoVaC.cfg).epiGhost k).reloads ∧
      .x20 ∈ (geometry twoVaC.cfg).reloadedRegs ((geometry twoVaC.cfg).epiGhost k).reloads) ∧
    (5 ≤ k → ((geometry twoVaC.cfg).epiGhost k).popped = true) := by decide

/-- **`twoVa`'s epilogue at every state**, from an exit state in `FrameInv`: at its index `k`,
`sp = E − twoVaEpiDepth[k]`; `x21` its entry value from `k = 3` (after `ldr x21`), `x19` and `x20`
from `k = 4` (after `ldp x19, x20`); at the `ret` (`k = 5`), `x29` and `x30` the caller's; and
the return after it, with all of these at `sp = E`. -/
theorem twoVa_epi [PACFunction] (Rs : SymbolResolver) {W : Code} [WellFormedLayout W] {i : Nat}
    (hW : CodeAt W i (leave twoVaC).prog) (hk : W[i + (leave twoVaC).prog.length]? = some retInstr)
    {e : Nat} {R' : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (hs : FrameInv twoVaC.cfg e R' ra t s) {tr : List (MachineState × List Bool)}
    {u : MachineState}
    (hr : Reach machine Rs W.toExecutable
      (Returned ra t.regs.SP.toBitVec) ⟨s, W.toExecutable.addrOf i⟩ tr u) :
    let E := t.regs.SP.toBitVec
    let x := fun r => u.data.regs.getXReg r = t.regs.getXReg r
    (tr.length ≤ 5 ∧ u.pc = W.toExecutable.addrOf (i + tr.length) ∧
        u.data.regs.SP.toBitVec = below E (twoVaEpiDepth.getD tr.length 0) ∧
        (3 ≤ tr.length → x .X21) ∧ (4 ≤ tr.length → x .X19 ∧ x .X20) ∧
        (5 ≤ tr.length → u.data.regs.X29 = t.regs.X29 ∧ u.data.regs.X30.toBitVec = ra.toBitVec)) ∨
      (tr.length = 6 ∧ u.pc = ra ∧ u.data.regs.SP.toBitVec = E ∧ x .X19 ∧ x .X20 ∧ x .X21 ∧
        u.data.regs.X29 = t.regs.X29 ∧ u.data.regs.X30.toBitVec = ra.toBitVec) := by
  intro E x
  have hLl : (leave twoVaC).prog.length = 5 := rfl
  have regs : ∀ k, k < 6 → EpiAt twoVaC ra t s k u.data →
      (3 ≤ k → x .X21) ∧ (4 ≤ k → x .X19 ∧ x .X20) ∧
        (5 ≤ k → u.data.regs.X29 = t.regs.X29 ∧ u.data.regs.X30.toBitVec = ra.toBitVec) := by
    intro k hk6 hat
    obtain ⟨-, h21, h1920, hpop⟩ := twoVa_epiGhost k hk6
    have hrl := hat.2.2.2.2.2.2.1
    exact ⟨fun h => hrl _ (h21 h), fun h => ⟨hrl _ (h1920 h).1, hrl _ (h1920 h).2⟩,
      fun h => hat.2.2.2.2.2.2.2.1 (hpop h)⟩
  rcases leave_states twoVaC Rs hW hk hs hr with ⟨hle, hpc, -, hat⟩ | ⟨hlen, hret, -, hat⟩
  · rw [hLl] at hle
    have hsp := hat.2.2.2.2.2.1
    rw [(twoVa_epiGhost tr.length (by omega)).1] at hsp
    exact .inl ⟨hle, hpc, hsp, regs _ (by omega) hat⟩
  · rw [hLl] at hlen hat
    obtain ⟨h21, h1920, h2930⟩ := regs 5 (by omega) hat
    exact .inr ⟨hlen, hret.1, hret.2, (h1920 (by omega)).1, (h1920 (by omega)).2, h21 (by omega),
      h2930 (by omega)⟩

/-! ## A realigned frame, at every state

`realVa` (`realigned`, variadic): `sp` the realigned body's `B` after the `and`, and back at
`E − P` after the epilogue's `add sp, x29, #0`. -/

def realVaC : CheckedFrameConfig := ⟨realVa, by decide⟩

theorem realVa_ghosts :
    (∀ k < 8, ((geometry realVaC.cfg).proGhost k).sp = .depth (if k = 0 then 0 else 80)) ∧
      ((geometry realVaC.cfg).proGhost 8).sp = .body ∧
      ((geometry realVaC.cfg).proGhost 9).sp = .body ∧ (∀ k < 10, proPc realVaC k = k) ∧
      enterSteps realVaC = 9 ∧
      ((geometry realVaC.cfg).epiGhost 0).sp = .body ∧
      ((geometry realVaC.cfg).epiGhost 1).sp = .depth 80 ∧
      ((geometry realVaC.cfg).epiGhost 2).sp = .depth 80 ∧
      ((geometry realVaC.cfg).epiGhost 3).sp = .depth 0 := by decide

/-- **`realVa`'s prologue at every state**: `sp = E` at the entry, `E − 80` after the push and
until the `and`, and the realigned body's `B` after it, at its probe and at its end. -/
theorem realVa_pro [PACFunction] (Rs : SymbolResolver) {W : Code} [WellFormedLayout W] {i : Nat}
    (hW : CodeAt W i (enter realVaC).prog) {e : Nat} {R : Mem 64 → Prop} {ra : Int64}
    {t : MachineData}
    (hroom : (geometry realVaC.cfg).N + realVaC.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed realVaC.cfg e t) R ra t) {S : MachineState → Prop}
    (hS : ∀ st : MachineState, st.pc = W.toExecutable.addrOf (i + 9) → S st)
    {tr : List (MachineState × List Bool)} {u : MachineState}
    (hr : Reach machine Rs W.toExecutable S
      ⟨t, W.toExecutable.addrOf i⟩ tr u) :
    let E := t.regs.SP.toBitVec
    u.pc = W.toExecutable.addrOf (i + tr.length) ∧
      (tr.length = 0 → u.data.regs.SP.toBitVec = E) ∧
      (1 ≤ tr.length → tr.length < 8 → u.data.regs.SP.toBitVec = below E 80) ∧
      (8 ≤ tr.length → u.data.regs.SP.toBitVec = (geometry realVaC.cfg).bodySp E) := by
  intro E
  have hL : (enter realVaC).prog.length = 9 := rfl
  obtain ⟨hle, hpc, -, hat⟩ := enter_states realVaC Rs hW hroom hcall
    (fun st h => hS st (by rwa [hL] at h)) hr
  have hsp := hat.2.2.2.2.2.1
  obtain ⟨hpro, hend, hend', hk, hn, -⟩ := realVa_ghosts
  rw [hn] at hle
  rw [hk _ (by omega)] at hpc
  refine ⟨hpc, fun h0 => ?_, fun h1 h8 => ?_, fun h8 => ?_⟩
  · rw [h0, hpro 0 (by omega)] at hsp; simpa [SpAt.value] using hsp
  · simp only [hpro _ h8, show tr.length ≠ 0 by omega, ↓reduceIte, SpAt.value] at hsp
    exact hsp
  · rcases (by omega : tr.length = 8 ∨ tr.length = 9) with h | h <;> rw [h] at hsp
    · rw [hend] at hsp; simpa [SpAt.value] using hsp
    · rw [hend'] at hsp; simpa [SpAt.value] using hsp

/-- **`realVa`'s epilogue at every state**, from an exit state in `FrameInv`: `sp = B` at the
`add sp, x29, #0`, `E − 80` after it (at the `ldr x19` and the `ldp x29, x30`), `E` at the `ret`,
and the return after it. -/
theorem realVa_epi [PACFunction] (Rs : SymbolResolver) {W : Code} [WellFormedLayout W] {i : Nat}
    (hW : CodeAt W i (leave realVaC).prog) (hk : W[i + (leave realVaC).prog.length]? = some retInstr)
    {e : Nat} {R' : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (hs : FrameInv realVaC.cfg e R' ra t s) {tr : List (MachineState × List Bool)}
    {u : MachineState}
    (hr : Reach machine Rs W.toExecutable
      (Returned ra t.regs.SP.toBitVec) ⟨s, W.toExecutable.addrOf i⟩ tr u) :
    let E := t.regs.SP.toBitVec
    (tr.length = 0 ∧ u.pc = W.toExecutable.addrOf i ∧
        u.data.regs.SP.toBitVec = (geometry realVaC.cfg).bodySp E) ∨
      ((tr.length = 1 ∨ tr.length = 2) ∧ u.pc = W.toExecutable.addrOf (i + tr.length) ∧
        u.data.regs.SP.toBitVec = below E 80) ∨
      (tr.length = 3 ∧ u.pc = W.toExecutable.addrOf (i + 3) ∧ u.data.regs.SP.toBitVec = E) ∨
      (tr.length = 4 ∧ Returned ra E u) := by
  intro E
  have hLl : (leave realVaC).prog.length = 3 := rfl
  obtain ⟨-, -, -, -, -, h0, h1, h2, h3⟩ := realVa_ghosts
  rcases leave_states realVaC Rs hW hk hs hr with ⟨hle, hpc, -, hat⟩ | ⟨hlen, hret, -⟩
  · rw [hLl] at hle
    have hsp := hat.2.2.2.2.2.1
    rcases (by omega : tr.length = 0 ∨ tr.length = 1 ∨ tr.length = 2 ∨ tr.length = 3) with
      h | h | h | h <;> rw [h] at hsp hpc
    · rw [h0] at hsp; exact .inl ⟨h, by simpa using hpc, hsp⟩
    · rw [h1] at hsp; exact .inr (.inl ⟨.inl h, by rw [h]; exact hpc, hsp⟩)
    · rw [h2] at hsp; exact .inr (.inl ⟨.inr h, by rw [h]; exact hpc, hsp⟩)
    · rw [h3] at hsp; exact .inr (.inr (.inl ⟨h, hpc, by simpa [SpAt.value] using hsp⟩))
  · exact .inr (.inr (.inr ⟨by rw [hlen, hLl], hret⟩))


/-! ## A register-class epilogue, at every state

`twoBig` (`twoStep`, a register-class body area): the epilogue's `add sp, sp, x16, uxtx` moves
`sp` by the value the `movz`/`movk x16` before it built, on every raw prefix (the chain's `x16`
invariant). -/

def twoBigC : CheckedFrameConfig := ⟨twoBig, by decide⟩

def twoBigEpiDepth : List Nat := [0x1001250, 0x1001250, 0x1001250, 32, 32, 0]

theorem twoBig_ghosts :
    ∀ k < 6, ((geometry twoBigC.cfg).epiGhost k).sp = .depth (twoBigEpiDepth.getD k 0) ∧
      (4 ≤ k → .x19 ∈ (geometry twoBigC.cfg).reloadedRegs
        ((geometry twoBigC.cfg).epiGhost k).reloads) := by decide

/-- **`twoBig`'s epilogue at every state**, from an exit state in `FrameInv`: at its index `k`,
`sp = E − twoBigEpiDepth[k]` (`B` through the `movz`/`movk x16`, `E − 32` after the
`add sp, sp, x16`), `x19` its entry value from `k = 4` (after `ldr x19`); and the return after
the `ret`, at `sp = E` with `x19` restored. -/
theorem twoBig_epi [PACFunction] (Rs : SymbolResolver) {W : Code} [WellFormedLayout W] {i : Nat}
    (hW : CodeAt W i (leave twoBigC).prog) (hk : W[i + (leave twoBigC).prog.length]? = some retInstr)
    {e : Nat} {R' : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (hs : FrameInv twoBigC.cfg e R' ra t s) {tr : List (MachineState × List Bool)}
    {u : MachineState}
    (hr : Reach machine Rs W.toExecutable
      (Returned ra t.regs.SP.toBitVec) ⟨s, W.toExecutable.addrOf i⟩ tr u) :
    let E := t.regs.SP.toBitVec
    (tr.length ≤ 5 ∧ u.pc = W.toExecutable.addrOf (i + tr.length) ∧
        u.data.regs.SP.toBitVec = below E (twoBigEpiDepth.getD tr.length 0) ∧
        (4 ≤ tr.length → u.data.regs.getXReg .X19 = t.regs.getXReg .X19)) ∨
      (tr.length = 6 ∧ u.pc = ra ∧ u.data.regs.SP.toBitVec = E ∧
        u.data.regs.getXReg .X19 = t.regs.getXReg .X19) := by
  intro E
  have hLl : (leave twoBigC).prog.length = 5 := rfl
  rcases leave_states twoBigC Rs hW hk hs hr with ⟨hle, hpc, -, hat⟩ | ⟨hlen, hret, -, hat⟩
  · rw [hLl] at hle
    obtain ⟨hsp, h19⟩ := twoBig_ghosts tr.length (by omega)
    have h := hat.2.2.2.2.2.1
    rw [hsp] at h
    exact .inl ⟨hle, hpc, h, fun h4 => hat.2.2.2.2.2.2.1 _ (h19 h4)⟩
  · rw [hLl] at hlen hat
    exact .inr ⟨hlen, hret.1, hret.2,
      hat.2.2.2.2.2.2.1 _ ((twoBig_ghosts 5 (by omega)).2 (by omega))⟩

/-! ## The probe loop, at every state

`twoLoop` (`twoStep`, a body area of 64 KiB or more: the frame pointer forced, then 16
iterations of the probe loop and the remaining 560 bytes with their probe), at every executed
step of every raw prefix of its prologue (`enter_states`): the instruction it is at (the loop's
four, once per iteration) and `sp`, a page lower after each iteration's `sub`. -/

/-- `stp x29, x30, [sp, #-32]!`; `str x19`; `add x29, sp, #0`; `movz x16, #16`; the loop
(`sub sp, sp, #1, lsl #12`; `ldr xzr, [sp]`; `sub x16, x16, #1`; `cbnz x16`); `sub sp, sp, #560`;
`ldr xzr, [sp]`. -/
def twoLoop : FrameConfig := { saved := [.x19], slots := [{ size := 0x10230 }] }
def twoLoopC : CheckedFrameConfig := ⟨twoLoop, by decide⟩

/-- The instruction of the `k`-th executed step: the loop's head (index 5) and its three others
once per iteration, the label (index 4) never. -/
def twoLoopPc (k : Nat) : Nat := if k < 4 then k else if k < 68 then 5 + (k - 4) % 4 else k - 59

/-- The depth after the `k`-th executed step: a page more after each iteration's `sub`. -/
def twoLoopDepth (k : Nat) : Nat :=
  if k = 0 then 0 else if k < 5 then 32 else if k < 69 then 32 + 4096 * ((k - 5) / 4 + 1)
  else 0x10250

theorem twoLoop_ghosts : enterSteps twoLoopC = 70 ∧ (enter twoLoopC).prog.length = 11 ∧
    ∀ k < 71, proPc twoLoopC k = twoLoopPc k ∧
      ((geometry twoLoopC.cfg).proGhost k).sp = .depth (twoLoopDepth k) := by decide +kernel

/-- **`twoLoop`'s prologue at every state**: after `n` executed steps it is at `twoLoopPc n`
with `sp = E − twoLoopDepth n`: in iteration `j < 16`, at the head with `sp = E − 32 − 4096 j`,
and after its `sub` `E − 32 − 4096 (j + 1)`; then `E − 0x10250` after the last `sub`. -/
theorem twoLoop_pro [PACFunction] (Rs : SymbolResolver) {W : Code} [WellFormedLayout W]
    {lbl : Kraken.Label}
    {i : Nat} (hW : CodeAt W i (enter twoLoopC lbl).prog) {e : Nat} {R : Mem 64 → Prop}
    {ra : Int64} {t : MachineData}
    (hroom : (geometry twoLoopC.cfg).N + twoLoopC.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed twoLoopC.cfg e t) R ra t)
    {tr : List (MachineState × List Bool)} {u : MachineState}
    (hr : Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + 11)) ⟨t, W.toExecutable.addrOf i⟩ tr u) :
    tr.length ≤ 70 ∧ u.pc = W.toExecutable.addrOf (i + twoLoopPc tr.length) ∧
      u.data.regs.SP.toBitVec = below t.regs.SP.toBitVec (twoLoopDepth tr.length) := by
  obtain ⟨hn, hL, hk⟩ := twoLoop_ghosts
  have hL' : (enter twoLoopC lbl).prog.length = 11 := (enter_length twoLoopC lbl).trans hL
  obtain ⟨hle, hpc, -, hat⟩ := enter_states twoLoopC Rs hW hroom hcall
    (S := fun st => st.pc = W.toExecutable.addrOf (i + 11))
    (fun _ h => by rw [hL'] at h; exact h) hr
  rw [hn] at hle
  obtain ⟨hpc', hsp⟩ := hk tr.length (by omega)
  refine ⟨hle, by rw [hpc, hpc'], ?_⟩
  have := hat.2.2.2.2.2.1
  rwa [hsp] at this

/-! ### Syntax-only frame facts need no semantics (review round 2 of the port)

The frame code's label closure and call freedom are stated over its directives, so they hold
without a `PACFunction` instance or a resolver; this file has neither. -/

example (c : CheckedFrameConfig) : LabelClosed (enter c).prog ∧ LabelClosed (leave c).prog ∧
    LabelClosed (epilogue c true).prog :=
  ⟨enter_closed c, leave_closed c, epilogue_closed c true⟩
example (c : CheckedFrameConfig) : (enter c).prog.all (fun d => !isCall d) = true ∧
    (leave c).prog.all (fun d => !isCall d) = true ∧
    (epilogue c false).prog.all (fun d => !isCall d) = true :=
  ⟨enter_noCalls c, leave_noCalls c, epilogue_noCalls c false⟩

end A64FrameStateTests
