# F368: kernel-checked origin obstruction at the PQP boundary

**No blank-tape verdict.** Exact table
`1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` (group 265).
Read sides head-outward. P is `101`, Q is `011`. The specific
right side PQP is `101011101` followed by zeros.

## New exclusion at every selected cut

At an A0 fused checkpoint with that **exact** right side, left
cells **1 and 3 cannot be 1**, counting from the head with index
0. Also, if the left is not empty, its first 1 must be at an
even index. In particular neither `11…`, `0011…`, nor
`0000011…` can occur on its left. The stronger proof gives a cut through the surviving pairing:
for some `k`, left bit `2k` is 1 and every left bit `2i+1` for
`0≤i≤k` is 0. If left bit `2k+3` is 1, then `k>0` and
the preceding even bit `2k−2` was 1. This also excludes the left
prefix `0010011…` behind a prepared 115-move alarm. This rule concerns the selected fused endpoints, not all
primitive visits to A.

The proof is checked by Lean in [F368ShortestRich.lean](F368ShortestRich.lean):

- At D0, returning head 0 over exact PQP requires final F on QP.
  The stored right tail must be empty. A native Q from the P
  frame is the only preceding packet that can have produced
  this tag without retaining an extra 1. Thus the original
  deposited stream begins `010 10b 000`, with the returned left
  suffix immediately following these nine bits.
- A 1 at returned left index 1 or 3 lands in a zero slot if
  the deposited bank still covers it. The finite list of
  shorter banks is then checked exactly. Two pairs force the
  actual empty-left seed; three or four require a flat source
  shorter than the certified minimum; five contradict the
  penultimate deposit digit. In the six-pair case, the input
  right has bit 3 set, and its tag forces old left bit 0 to be
  zero, precisely the bit that would become returned left
  bit 3. More generally, whenever the bank is long enough to
  leave a nonempty left, the penultimate deposited digit gives
  a surviving 1 at an even index. All preceding odd positions
  lie in the zero slots of the same deposited bank.
- `qualifiedRoot` gives the blank-rooted 28-move cut.
  `qualifiedNext` and `qualifiedContinue` establish that
  every selected successor is either D1 or a new qualified
  checkpoint. Other D1 paths are not excluded.

This excludes the prepared left-prefix cylinders behind the
56-, 59-, 75- and 112-move alarms around this specific right tape. For example, with prepared A0, left
`0011`, right PQP, the literal run really does stop at move
112 through a long enough flat intermediate. It is the
**parent relation**, not the flat length alone, that rules it out
as a selected blank-rooted cut.

The [subsequent seam-provenance proof](F368-SEAM-PROVENANCE.md) uses the qualified cuts to trace every left adjacency and gives a clean-return certificate interface.

## Independent search

The [literal and regular-model audit](f368-flat-family-audit.cjs)
checks that the new rejected language is nonempty and has an
empty successful preimage from the prior, longer-flat tagged
domain. This is separate from the Lean proof. The
[rich-only automata search](f368-rich-quotient.cjs) can use the
new predicate via `F368_QUALIFIED=1`. Larger inherited-left splices survive; the verifier still has no
closed safe language. In the depth-eight search the next false
alarm has left prefix `1000111`; its entire prepared cylinder
has empty third ancestor layer in the qualified executable model.

Reproduce with [the pinned checker](recheck-f368-fused-boundary.sh)
under Lean v4.36.0-rc2. Defined transitions are counted separately
from the following D1 query.
