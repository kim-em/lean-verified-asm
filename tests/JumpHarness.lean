/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import JumpSample
import ElfOut
import VerifiedAsm.Program.Check
import X86Asm.Link.Relocs
import X86Asm.Interface

/-!
# The jump-table and constant-pool harness

`jump-harness DIR SEED COUNT` writes into `DIR`:

* `sw-{form}-{cet}.s` for both table forms (`abs`, `rel`) and the three CET modes (`off`,
  `notrack`, `endbr`): `COUNT` random dense switches (`JumpSample.switchProgram`, random index
  and scratch registers among the caller-saved ones, random lengths, holes and 32-bit values),
  printed with the CET note unless `off`; `sw-harness.c`, the same switches in C; and
  `sw-tables.txt`, each table's label and length;
* `pool.s` and `pool-cet.s`: loads of the special `float`/`double` values (signed zeros,
  infinities, NaNs with payloads, quiet and signalling, subnormals, extremes), each twice, and
  `COUNT` random bit patterns, into every `%xmm` register; `pool-harness.c`; and
  `pool-expect.txt`, the number of distinct `float` and `double` constants (the sizes of
  `.rodata.cst4` and `.rodata.cst8` after deduplication).

Each program is checked first: `Program.check`, `Program.checkLandingPads` with the dispatches'
landing pads (under `Cet.endbr`, the same program without the pads must be rejected), and
`Program.checkLink` under every code model
it is meant for (the absolute form: `nonPic` only, and it must be rejected under `pie` and
`pic`; everything else: all three). `tests/jump-harness.sh` assembles, links and runs them.
-/

open X86Asm VerifiedAsm X86Asm.Jump X86Asm.Const JumpSample

namespace JumpHarness

/-- A linear congruential generator (Knuth's MMIX constants). -/
def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A random number below `n`, and the new state: from the generator's top 32 bits (the
best ones of an LCG), so a draw below `2 ^ 32` covers every 32-bit value. -/
def rand (s n : Nat) : Nat × Nat := let s := next s; ((s >>> 32) % n, s)

-- 32-bit draws reach the top bit (sign bit of a float pattern, non-negative switch values
-- after subtracting `2 ^ 31`).
#guard ((List.range 64).foldl (init := (1, false)) fun (s, hit) _ =>
  let (v, s) := rand s (2 ^ 32); (s, hit || v ≥ 2 ^ 31)).2

def scratchRegs : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- A random signed 32-bit value, often an extreme one. -/
def randVal (s : Nat) : Int × Nat :=
  let (k, s) := rand s 8
  let (v, s) := rand s (2 ^ 32)
  (match k with
    | 0 => -2 ^ 31 | 1 => 2 ^ 31 - 1 | 2 => 0 | 3 => -1
    | _ => (v : Int) - 2 ^ 31, s)

def randSwitch (s maxLen : Nat) : Switch × Nat := Id.run do
  let (i, s) := rand s scratchRegs.length
  let (j, s) := rand s (scratchRegs.length - 1)
  let idx := scratchRegs.getD i .rax
  let tmp := (scratchRegs.filter (· != idx)).getD j .rcx
  let (len, s0) := rand s maxLen
  let mut s := s0
  let mut cases := #[]
  for _ in [0:len + 1] do
    let (h, s') := rand s 4
    let (v, s') := randVal s'
    s := s'
    cases := cases.push (if h == 0 then none else some v)
  let (d, s1) := randVal s
  return ({ idx, tmp, cases := cases.toList, dflt := d }, s1)

def randSwitches (seed count : Nat) : List Switch := Id.run do
  let mut s := seed
  let mut out := #[]
  for k in [0:count] do
    -- Mostly short tables, some long ones.
    let (sw, s') := randSwitch s (if k % 8 == 7 then 600 else 40)
    s := s'
    out := out.push sw
  return out.toList

def randLoads (seed count : Nat) : List Load := Id.run do
  let mut s := next (seed + 1)
  let mut out := #[]
  for _ in [0:count] do
    let (k, s1) := rand s 2
    let (hi, s2) := rand s1 (2 ^ 32)
    let (lo, s3) := rand s2 (2 ^ 32)
    let (r, s4) := rand s3 16
    s := s4
    let c : FloatConst := if k == 0 then .f32 lo.toUInt32 else .f64 (hi * 2 ^ 32 + lo).toUInt64
    -- C reads the value back from its bits.
    let e := match c with
      | .f32 b => s!"((union \{ uint32_t u; float f; }) \{ .u = 0x{hex b.toNat 8}u }).f"
      | .f64 b => s!"((union \{ uint64_t u; double f; }) \{ .u = 0x{hex b.toNat 16}ull }).f"
    out := out.push ⟨c, e, r⟩
  return out.toList

def cetName : Cet → String
  | .off => "off" | .notrack => "notrack" | .endbr => "endbr"

def formName : Form → String
  | .abs => "abs" | .rel => "rel"

def cms : List CodeModel := [.nonPic, .pie, .pic]

end JumpHarness

/-- The C harness of the CET helper sample: calls it directly and through a pointer (an
indirect call, which under IBT must land on its `endbr64`). -/
def JumpHarness.helperHarness : String := "#include <stdio.h>
#include <stdint.h>
int64_t jh_helper(int64_t, int64_t);
int64_t (*volatile jh_ptr)(int64_t, int64_t) = jh_helper;
static int check(int i, uint64_t a, uint64_t b) {
  int64_t want = (int64_t)(a + b);
  if (jh_helper((int64_t)a, (int64_t)b) != want || jh_ptr((int64_t)a, (int64_t)b) != want) {
    printf(\"helper: wrong sum at %d\\n\", i); return 1;
  }
  return 0;
}
int main(void) {
  /* Edge cases, then pairs from two different generators: a 64-bit LCG for a (with an
     xorshift output step) and splitmix64 for b. */
  static const uint64_t edge[][2] = {{0, 0}, {1, 0}, {0, 1}, {~0ull, 1}, {~0ull, ~0ull},
    {1ull << 63, 1ull << 63}, {(1ull << 63) - 1, 1}, {0x5555555555555555ull, 0xaaaaaaaaaaaaaaabull}};
  for (int i = 0; i < 8; i++) if (check(i, edge[i][0], edge[i][1])) return 1;
  uint64_t x = 0x9e3779b97f4a7c15u, y = 0x243f6a8885a308d3u;
  int carries = 0;
  for (int i = 0; i < 1000; i++) {
    x = x * 6364136223846793005ull + 1442695040888963407ull;
    y += 0x9e3779b97f4a7c15ull;
    uint64_t z = y;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    uint64_t a = x ^ (x >> 29), b = z ^ (z >> 31);
    carries += a + b < a;
    if (check(8 + i, a, b)) return 1;
  }
  if (carries == 0) { printf(\"helper: no sum carried out of bit 63\\n\"); return 1; }
  printf(\"helper: 1008 sums ok (%d carry out of bit 63)\\n\", carries);
  return 0;
}
"

open JumpHarness in
def main (args : List String) : IO UInt32 := do
  let [dir, seed, count] := args | IO.eprintln "usage: jump-harness DIR SEED COUNT"; return 2
  let seed := seed.toNat!
  let count := count.toNat!
  let mut bad := false
  let sws := randSwitches seed count
  for form in [Form.abs, .rel] do
    for cet in [Cet.off, .notrack, .endbr] do
      let p := switchProgram form cet sws
      let name := s!"sw-{formName form}-{cetName cet}"
      let pads := switchPads form cet sws
      let errs := p.check ++ p.checkLandingPads pads ++ match form with
        | .abs => p.checkLink .nonPic
        | .rel => cms.flatMap p.checkLink
      unless errs.isEmpty do
        IO.eprintln s!"FAIL {name}: checker errors: {errs.take 5}"
        bad := true
      -- Without the `endbr64` pads, the landing-pad check must reject the program.
      if cet == .endbr then
        let q := switchProgram form cet sws (pads := false)
        if (q.checkLandingPads pads).length != pads.eraseDups.length then
          IO.eprintln s!"FAIL {name}: the landing-pad check accepts missing pads"
          bad := true
      if form == .abs && [CodeModel.pie, .pic].any (p.checkLink · |>.isEmpty) then
        IO.eprintln s!"FAIL {name}: the absolute form is accepted under pie or pic"
        bad := true
      -- The checked interface, for the matching target (CET with the pads under `endbr`):
      -- it must accept `off` and `endbr`, and reject `notrack` (whose tables reach labels
      -- without landing pads: a negative test). Under `LXA_PEEPHOLE` the accepted ones go
      -- through `peephole`, as `--cet --peephole` does; the rejected ones are printed as they
      -- are.
      let cm : CodeModel := if form == .abs then .nonPic else .pic
      let t : Target := { codeModel := cm, cet := cet != .off, landingPads := pads }
      let out ← match check t p, cet with
        | .ok c, .notrack =>
          IO.eprintln s!"FAIL {name}: check accepts a notrack table under CET"
          bad := true
          pure c.program
        | .ok c, _ => pure (match ← peepholeFromEnv with
          | some cfg => (peephole c cfg).program
          | none => c.program)
        | .error _, .notrack => pure p
        | .error es, _ =>
          IO.eprintln s!"FAIL {name}: check rejects it: {(es.toList.take 3).map toString}"
          bad := true
          pure p
      ElfOut.writeProgram s!"{dir}/{name}" out
        { featureAnd := X86.cetFeatureAnd (cet != .off) false } (keepLocals := true)
  IO.FS.writeFile s!"{dir}/sw-harness.c" (switchHarness sws)
  IO.FS.writeFile s!"{dir}/sw-tables.txt" <| String.join <|
    sws.zipIdx.map fun (sw, k) => s!"{tableLabel k} {sw.cases.length}\n"
  let spec := special.zipIdx.map fun ((c, e), i) => (⟨c, e, i⟩ : Load)
  -- Each special value twice, into other registers: loaded from the same pool entry.
  let loads := spec ++ spec.map (fun ld => { ld with reg := ld.reg + 5 }) ++ randLoads seed count
  for cet in [false, true] do
    let p := poolProgram cet loads
    let errs := p.check ++ cms.flatMap p.checkLink
    unless errs.isEmpty do
      IO.eprintln s!"FAIL pool: checker errors: {errs.take 5}"
      bad := true
    -- +0.0 is `xorps %x, %x`, not a pool load.
    let nz := (loads.filter (Const.isPosZero ·.c)).length
    let txt := p.print { featureAnd := X86.cetFeatureAnd cet false }
    let nx := (txt.splitOn "\txorps ").length - 1
    unless nx == nz do
      IO.eprintln s!"FAIL pool: {nx} xorps for {nz} loads of +0.0"
      bad := true
    ElfOut.writeProgram s!"{dir}/pool{if cet then "-cet" else ""}" (← peepholeChecked { cet } p)
      { featureAnd := X86.cetFeatureAnd cet false } (keepLocals := true)
  IO.FS.writeFile s!"{dir}/pool-harness.c" (poolHarness loads)
  -- The switch and pool samples name their code labels in tables, so the pass refuses them;
  -- this CET sample has no table: an exported helper `jh_helper(a, b) = a + b` with a self-move,
  -- which `peephole` (under `LXA_PEEPHOLE`) must delete, so a silent no-op of the checked path
  -- is caught. It is printed to `helper.s`, linked with `helper-harness.c` and run.
  let ins := fun (op : Operation .W64) => Item.kraken (.instr (_root_.Instr.regular .W64 .W64 op false))
  let reg := fun (r : Reg64) => (Reg.low r .W64 : Reg .W64)
  let body : List Item := [.kraken (.label "jh_helper"), ins .endbr64,
    ins (.mov (.reg (reg .rbx)) (.regOrMem (.reg (reg .rbx)))),
    ins (.mov (.reg (reg .rax)) (.regOrMem (.reg (reg .rdi)))),
    ins (.add (.reg (reg .rax)) (.regOrMem (.reg (reg .rsi)))), ins Operation.ret,
    .kraken (.label ".Ljh_end")]
  let def0 : Definition := .atLabel (.untilLabel ".Ljh_end")
  let sym : Symbol := { name := "jh_helper", type := .function, definition := some def0 }
  let text : Section := ⟨SectionName.text, body⟩
  let helper : X86Asm.Program := { sections := [text], symbols := [sym] }
  match check { cet := true } helper with
  | .error es =>
    IO.eprintln s!"FAIL helper: check rejects it: {(es.toList.take 3).map toString}"
    bad := true
  | .ok c =>
    let mut out := c
    if let some cfg ← peepholeFromEnv then
      out := peephole c cfg
      let txt := out.program.print { featureAnd := some (X86Asm.X86.cetMask false) }
      if (txt.splitOn "%rbx, %rbx").length > 1 then
        IO.eprintln "FAIL helper: peephole kept the self-move under CET"
        bad := true
      -- With the ABI's flags the `ret` ignores them, so `mov; add` folds into `lea` (and the sums
      -- below exercise the fold); without (`noabi`) the `ret` observes the flags `add` sets, so
      -- `mov; add` must be kept.
      let lea := (txt.splitOn "lea (%rdi,%rsi,1), %rax").length > 1
      let movAdd := (txt.splitOn "movq %rdi, %rax").length > 1 && (txt.splitOn "addq %rsi, %rax").length > 1
      if cfg.abiFlags && (!lea || (txt.splitOn "addq").length > 1) then
        IO.eprintln s!"FAIL helper: peephole did not fold mov; add into lea:\n{txt}"
        bad := true
      if !cfg.abiFlags && (lea || !movAdd) then
        IO.eprintln s!"FAIL helper: peephole changed mov; add without abiFlags:\n{txt}"
        bad := true
    ElfOut.writeProgram s!"{dir}/helper" out.program
      { featureAnd := some (X86Asm.X86.cetMask false) } (keepLocals := true)
  IO.FS.writeFile s!"{dir}/helper-harness.c" helperHarness
  let pool := poolOf loads
  let n4 := (pool.consts.filter (·.size == 4)).length
  let n8 := (pool.consts.filter (·.size == 8)).length
  -- Deduplication, independently: the distinct constants loaded from the pool (all but +0.0).
  let distinct (n : Nat) :=
    (loads.map (·.c) |>.filter (fun c => c.size == n && !Const.isPosZero c)).eraseDups.length
  unless n4 == distinct 4 && n8 == distinct 8 do
    IO.eprintln s!"FAIL pool: {n4} + {n8} constants in the pool, {distinct 4} + {distinct 8} distinct"
    bad := true
  IO.FS.writeFile s!"{dir}/pool-expect.txt" s!"{n4} {n8} {loads.length}\n"
  return if bad then 1 else 0
