/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import LeanX86Asm.Peephole.Check

/-!
# Peephole: the planner and the pass on a Kraken program

`plan cfg p` computes a plan for the Kraken program `p`: the flag liveness, by a backward fixed
point over the jumps (`liveness`), the index of every label, and the windows to rewrite, greedily
from the start, two-directive windows first. None of this is trusted: `optimise` uses the plan only
if `Plan.ok` accepts it, and otherwise returns `p` unchanged.

`noJoin k` says the directive `k` cannot be part of a window with the one before it; the
program-level pass uses it for `.loc` and `.cfi` directives between instructions (which are not
Kraken directives, so the proof does not see them).
-/

@[expose] public section

namespace LeanX86Asm.Peephole

/-- The first index of every label. -/
def labelIndex (a : Array Directive) : Std.HashMap Label Nat :=
  a.foldl (init := ((∅ : Std.HashMap Label Nat), 0)) (fun (m, k) d =>
    match d with
    | .label l => (if m.contains l then m else m.insert l k, k + 1)
    | _ => (m, k + 1)) |>.1

/-- One backward pass of the liveness transfer functions. -/
def livenessPass (cfg : Config) (a : Array Directive) (kinds : Array Kind) (idx : Label → Nat)
    (live : Array Flags) : Array Flags := Id.run do
  let n := a.size
  let mut live := live
  for h : r in [0:n] do
    let k := n - 1 - r
    let get := fun (lv : Array Flags) (j : Nat) => if j < n then lv.getD j .all else .all
    let v : Flags := match kinds.getD k .stop with
      | .label _ => get live (k + 1)
      | .run i => get live (k + 1) \ i.writes
      | .jcc cc l => Flags.ofCond cc ∪ get live (k + 1) ∪ get live (idx l)
      | .jmp l => get live (idx l)
      -- At a `call`, what is live after it is live before it as well: the callee, even an ABI
      -- callee (`Config.abiCallees`, whose `call` observes no flags), may return the flags it
      -- was called with (`h: ret`). More than `stopLive`, which `Plan.ok` accepts.
      | .stop => match a.getD k (.label "") with
        | d@(.instr (.regular _ _ (.call _ _) _)) => stopLive cfg d ∪ get live (k + 1)
        | d => stopLive cfg d
    live := live.set! k v
  return live

/-- **Flag liveness**: the least fixed point from no live flags, at most `rounds` passes; every
flag live everywhere if it does not converge (which always satisfies the constraints). -/
def liveness (cfg : Config) (a : Array Directive) (kinds : Array Kind) (idx : Label → Nat)
    (rounds : Nat := 64) : Array Flags :=
  go rounds (Array.replicate a.size Flags.none)
where
  go : Nat → Array Flags → Array Flags
    | 0, _ => Array.replicate a.size Flags.all
    | r + 1, live =>
      let live' := livenessPass cfg a kinds idx live
      if live' == live then live else go r live'

/-- Enough passes for `liveness` to reach its least fixed point on `n` directives: every pass
before it makes some flag live at some directive (the transfer functions are monotone, from no
live flags), and there are `6 n` of those. So the all-live fallback is never taken, and the
liveness is monotone in the configuration (which `refineAbiRet` relies on). -/
def liveRounds (n : Nat) : Nat := 6 * n + 2

/-- The windows, greedily from index `k`. -/
def windows (cfg : Config) (a : Array Directive) (kinds : Array Kind) (mem : Label → Bool)
    (L : Nat → Flags) (noJoin : Nat → Bool) (fuel : Nat) (k : Nat) : List Block :=
  match fuel with
  | 0 => (a.toList.drop k).map .keep
  | fuel + 1 =>
    if k ≥ a.size then [] else
    let ok (new : List Kind) := new.all fun K => K.inWindow && classify mem K.toDirective == K
    let try2 : Option (List Kind) :=
      if k + 1 < a.size && !noJoin (k + 1) then
        let old := [kinds.getD k .stop, kinds.getD (k + 1) .stop]
        if old.all Kind.inWindow then
          match rewrite cfg old (L (k + 2)) a[k + 2]? with
          | some new => if ok new then some new else none
          | none => none
        else none
      else none
    match try2 with
    | some new => .rw [kinds.getD k .stop, kinds.getD (k + 1) .stop] new ::
        windows cfg a kinds mem L noJoin fuel (k + 2)
    | none =>
      let old := [kinds.getD k .stop]
      let try1 : Option (List Kind) :=
        if old.all Kind.inWindow then
          match rewrite cfg old (L (k + 1)) a[k + 1]? with
          | some new => if ok new then some new else none
          | none => none
        else none
      match try1 with
      | some new => .rw old new :: windows cfg a kinds mem L noJoin fuel (k + 1)
      | none => .keep (a.getD k (.label "")) :: windows cfg a kinds mem L noJoin fuel (k + 1)

/-- **The planner** (untrusted). -/
def plan (cfg : Config) (p : _root_.Program) (noJoin : Nat → Bool := fun _ => false) : Plan :=
  let a := p.toArray
  let mem := (labelSet p).contains
  let kinds := a.map (classify mem)
  let index := labelIndex a
  let idx := fun l => index.getD l a.size
  let live := liveness cfg a kinds idx (liveRounds a.size)
  let L := liveAt live a.size
  { blocks := windows cfg a kinds mem L noJoin a.size 0, live, index }

/-- **The pass on a Kraken program**: the planner's output when the checker accepts the plan, the
program unchanged otherwise. -/
def optimise (cfg : Config) (p : _root_.Program) (noJoin : Nat → Bool := fun _ => false) :
    _root_.Program :=
  let pl := plan cfg p noJoin
  if pl.ok cfg p then pl.output else p

end LeanX86Asm.Peephole
