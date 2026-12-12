# F368: rule out complete right-hand languages without a left bound

Group 265: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
No unconditional blank-tape halt or nonhalt is established.

## From right-only predecessor checks to a finite language

At the selected fused return points, A1 with canonical right
`101011101` is impossible regardless of the left half. The
372-row checker validates absence from the complete one-return
output of the original 68-state allowed anchor language. It does
not need the width-16 theorem or the newer short-left guard.
The literal bridge handles arbitrary exterior padding before choosing
the next successful anchor, and its seed is the seven-move blank cut.
The locally checked `authenticTrail` still has a separate D1 outcome
if the actual run stops before the next return.

To avoid checking right words separately, project away the left half
after forming the exact successful image. Retain the head bit and
the **entire** right word. The difference between the permitted
input projection and the output-plus-seed projection gives a
72-state forbidden DFA. This is not an n-gram approximation.
The generator checks the candidate independently in both directions:
no exact successful preimage into the candidate, and no intersection
with the exact forward image. Lean checks the raw transducer product
(1,059 rows and 1,685 edges) against the padded language, then closes
the literal filtered anchor family. The dedicated CI independently
rebuilds the kernel certificates.

Examples covered for arbitrary old left words:
A0 right `10101101`, `1010110101`, `10101011101` and
`101010110101`; A1 right `1011101`, `101011101` and
`101110110101`. These are selected return points, not a claim about
every intermediate A visit. Infinite right-language exclusions and a
full nonhalting proof are different: the filter still admits other
prepared stop inputs.

Lean also proves the explicitly unbounded A1 right family
`101 (110)^n 110110101` for every n≥0, with no restriction on
the old left tape. The right-only recognizer has a verified three-bit
cycle, so increasing n does not require more test cases. The literal
examples, this infinite family and the filtered trail theorem all
passed the local kernel check.

## What this says about the double-K candidate family

The harder A0 short-left pair from the previous checkpoint remains.
For its right word `P A KK A^(3t)`, exact backward cones close with no
blank cut for t=0,1,2,3 (model audit only). The whole ray still exceeds
the DFA cap, even after adding four suffix/right origin guards. A
prepared 21-move stop with no adjacent 11 on its left and a genuine
successful return that increases the left adjacent-11 count from one
to two rule out simpler seam-count approaches. These are prepared
tapes, not blank-run counterexamples.

    node bb6/f368-generate-no-packet-right.cjs audit
    node bb6/f368-generate-right-marginal.cjs audit
    node bb6/f368-double-k-lineage-audit.cjs
    node bb6/f368-one-sided-projection-audit.cjs 0
    bash bb6/recheck-f368-no-packet-right.sh
