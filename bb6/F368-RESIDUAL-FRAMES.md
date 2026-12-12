# F368: shortest remaining stop frames and their incoming paths

The table is `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` (group 265).
Read either half of the tape outward from the head.

[The literal Lean proof](F368ResidualFramedStop.lean) checks two
prepared halt frames with arbitrary tails left and right:

- A0, left `011…`, right `10101101…`: 19 defined moves to D1.
- A1, left `00011…`, right `10101110100…`: 63 defined moves to D1.

The finite frame is all that is read in these traces. Neither result
claims the blank tape reaches the frame. The stated clocks count
defined moves before the undefined D1 query.

The [independent model audit](f368-short-border-audit.cjs) computes
the residual stop language in the earlier left-word model. In that
model, candidates whose canonical right word has at most eight bits,
or whose left and right words have at most four and twelve bits,
respectively, have **no successful predecessor** in the allowed
language. The blank-run seed itself is not a stop. The fixed guard
has 184 states before padding and is verified against the successful
transducer in both directions. The residual shortest word changes
from the 19-move example to the A1 example above. This is a closure
check on a model language, **not** a Lean proof that every short
blank-rooted episode is safe.

To regenerate the model guard, run
`node bb6/f368-short-border-audit.cjs` and compare the standard
output with `bb6/f368-short-border-guard.json`. The two literal
theorems are kernel-checked independently of that script.

## Provenance search on the whole residual stop language

The [backward search](f368-provenance-peel-audit.cjs) starts from
the complete modeled residual stop language rather than one
preselected gap-count family. For each shortest surviving word it
tries a rectangle of near-head left/right words with arbitrary tails,
intersects with the stop language, and computes exact successful
predecessors. It keeps only candidates whose predecessor sequence
actually closes. If no rectangle closes, it tries the exact word.
The union is checked again against the whole successful transducer.

The fixed 24-round run found a [1,024-state exclusion](f368-provenance-peel-guard.json)
relative to the short-border refinement. The accepted-language
complement has 1,421 states and retains the blank-run seed. The 24
selected words all halt under independently replayed primitive
transitions, but the model shows no admissible way to enter the
excluded union. Most selected words stand for larger rectangles.
No part of the proof argument relies on the length of a blank replay.
The restricted successful-transition closure does not settle the
remaining stop language or verify its exact reading of every literal
halt, so there is no blank-tape verdict.
