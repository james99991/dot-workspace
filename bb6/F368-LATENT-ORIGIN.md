# F368: a latent separator can be born with a clean inherited tape

Exact F368 table: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
No blank-tape halt or nonhalt verdict.

Use `A=01`, `P=101`, `K=011101`. The two sides are read
outwards. A **wide return** here means an A configuration whose right
does not start `10110`.

## Kernel-checked result

Start at A0 with **any** old left half U and this entire right half,
followed by zeros:

    1010111010101011101010101110101010111010111010101

The right is in the proved nine-state language, begins P K, and
has no internal P. In particular U can be empty, so this is not a
counterexample that relies on putting a seam on the starting left.

| Defined moves | Cut |
|---:|---|
| 65 | Wide A0: creates a leading 1 over a fresh pair bank on the left. |
| 109 | Thin A1: exactly that left tape reappears, including U. |
| 142 | After two complete groups, residual digits begin `101`. They create a latent separator at thin A1. |
| 444 | Reaches D1 with left `0101 U` and right `101011 K^7`. The next transition is undefined. |

Each checkpoint link is checked against the literal transition
function in Lean. U is symbolic throughout. Independent literal
replay checks 256 different inherited left tails and confirms the
head does not visit the old left at any point in these 444 moves.

This is different from feeding an already hazardous tape to thin A1.
It refutes proposed local protections based on an initially clean
or empty left, no internal separator, or merely preserving the entire
left tape from the most recent wide seam to the thin A1 leader.

A separate short prepared family starts with left `A^(3j)`, right
`101010111010101`, j≥0. Lean proves an unchanged inherited left at
the thin leader after 75 moves and formation of a latent separator at
`98+8j`. Here the last lone digit gets zero padding; a latent branch
does not itself imply a halt.

## Working backward instead of running longer

The model computes exact **nonhalting** wide predecessors of a target
DFA, including all tape widths. It subtracts immediate stops from the
transducer's preimage, rather than mistakenly counting those stops as
parents of the target. For every nonempty layer the script replays a
representative against the primitive table, then checks the exact
output belongs to the preceding layer. The transducer and these
language-emptiness calculations are not yet formalized in Lean.

- With only the nine-state right shape at wide cuts (either head
  bit, arbitrary left), the predecessor layers of the **empty-left**
  444-move witness exhaust at 11 returns. The root is in none of the
  layers. This is a model-level exclusion of this exact tape, not a
  limit on how far the blank run has been searched.
- Generalizing the target to the fatal right with **any** left
  grows to 28,459 states by layer seven in the same model; the next
  layer hits the cap. The empty-left case cannot stand in for the
  whole family.
- Adding no adjacent left ones and at most one internal right P
  makes that whole family's predecessor language exhaust at layer
  three (184, 65, and 1 states). The 310 measured wide entries
  satisfy these hypotheses. The guard set itself is **not**
  inductive, however, so this does not exclude the whole family from
  blank. The separate paired-cut candidate also leaks.

The relevant next step is to prove stronger provenance for wide
entries carrying multiple separators or an adjacent left pair, or
to certify a broader backward exclusion for the entire halt gate,
not to increase the blank-run replay bound.

Reproduce with:
```sh
LEAN=/path/to/lean bash bb6/recheck-f368-latent-origin.sh
```
