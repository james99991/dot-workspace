# F368: tracing the separated halts back to empty-left returns

**No blank-tape verdict.** Machine
`1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` (group 265);
D1 is undefined. Read both tapes outward from the head.

Let P=101, K=011101, A=01. The [separated family](F368-EXTENDED-FATAL.md)
starts at A0 with left `1L` and right `P K^N A^(3m+2) P A^j`,
N≥1, m≥0. For two arithmetic classes of j it has an exact
prepared stopping clock. The previous proof excluded j=1 and j=3
from selected blank-run returns, but larger j remain relevant.

## Two exact connectors

In both cases the starting left tape is **empty**. The first
selected return still has an empty left; the second has left
`10101`. The indicated suffix is copied intact.

| Starting right | Right after the first return | Final right | Clocks |
| --- | --- | --- | --- |
| `10101101011 X` | `10101110101011 X` | `P K X` | 19 + 27 |
| `10101011011 X` | `10101110101011101011 X` | `P K² X` | 43 + 43 |

The only right-tail guard is that X begins with `01`. Its remaining
cells are symbolic in [Lean](F368SeparatorConnector.lean). Setting
X to `A^(3m+2) P A^j` yields the N=1 ancestor. Setting X to
`K^(N-2) A^(3m+2) P A^j` yields all N≥2 ancestors, with no bound on
m or j. The Lean proof composes these clocks with both known fatal
residue formulas. These empty-left inputs are **prepared** examples,
not asserted reachable.

The independent [replay](f368-separator-connector-audit.cjs) checks
both framed transfers on 512 finite tails and checks the exact D1
clock and left suffix on 672 prepared stops. It does not extend the
blank run.

## What the proof search should track

The two cases introduce the same old-right separator without
reading the later A-run. Treating every j as a separate
reachability problem loses this shared connector. An ancestry
search should track how an empty-left checkpoint acquires the
near-right stems, including the predecessor's left-bank shape.

## Exact origin guard

[Lean checks the one-K origin restriction](F368ConnectorOrigin.lean):
at a refined allowed boundary, a left tape with no adjacent 1s
cannot yield the empty-left one-K connector on the next successful
selected episode, for **any** later right suffix. The proof checks
the finite-output product and converts its rejection back to both
literal tape halves. It captures the entire first stem, not only
chosen exponents.

The [aligned-left check](F368PairedConnectorOrigin.lean) handles
**both** starting stems. At a refined allowed A0 boundary, if
all old-left 1s occupy just one parity of positions, the next
successful selected return cannot be either empty-left connector.
The two-or-more-K stem can still have a clean prepared predecessor
with both parities present. The [independent origin audit](f368-connector-origin-audit.cjs)
checks both finite products by an alternate preimage construction.

These are restrictions on what can create the connectors. They
are not a proof of an all-time alignment or cleanliness
invariant, and do not rule out connector births after an
unaligned or dirty visit. Other ancestors of the separated halt
families are not excluded by the connector formulas.
