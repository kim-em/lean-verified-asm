# Changes on the Kraken fork

Every change this project makes to Kraken lives on the fork
[`kim-em/kraken`](https://github.com/kim-em/kraken), as a topic branch, and is offered
to the human maintainer of this project as a proposed upstream PR when complete.
Agents never act on `AeneasVerif/kraken`.

Integration branch: not created yet. It will start from `bump/v4.37.0-rc2` once that
branch exists, and this repository will pin a commit on it.

Statuses: *in progress*, *on the fork*, *offered*, *opened upstream* (by the human),
*merged*.

| Change | Branch | Base | Status | Notes |
|---|---|---|---|---|
| AT&T printer: `*` on indirect `jmp`/`call` | `fix/att-indirect-branch-star` | upstream `main` (`7f5cad1`) | in progress | GNU `as` warns on `call %rax`; the parser must accept `*` for the printer round-trip |
