# STATUS

## Toolchain

`leanprover/lean4:v4.37.0-rc2`

## Milestones complete

(none yet; milestone 1 in progress)

## Available

(nothing yet)

## Waiting on

- **Kraken `bump/v4.37.0-rc2` branch of `kim-em/kraken`** (prepared by the human outside
  this process). It does not exist yet, so the Lake dependency on Kraken is not wired in.
  Milestone 1's Kraken printer fix is developed on a topic branch from upstream `main`
  meanwhile.

## Notes for consumers

- The CLI interface is `lean-x86asm input.json -o out.s [--pic|--pie] [--features=...]
  [--cet] [--stack-protector] [--peephole] [--emit=asm|obj]`; the JSON program format is
  not defined yet (milestone 7).
