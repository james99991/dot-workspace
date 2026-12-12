# H452: exact half counts do not repair an independent cut

**No blank-tape verdict.** Exact table (BB(6) group 452)
`1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`, undefined F0.
The scanned cell belongs to the right half.

## The exact obstruction

Two configurations genuinely reached from blank after 1,382 and 1,136 defined moves agree in state A, agree at cells −1 and 0, and both have exactly 19 ones to the left and 14 to the right. Recombining the first left with the second right gives a tape that halts after 157 defined moves. Lean verifies the two authentic roots, the counts, the agreement, and the halt. A separate exact backward certificate has just three configurations and verifies that the **spliced** configuration is unreachable from blank.

A second example at 1,475 and 1,137 defined moves agrees in state B and cells −1 and 0; both have exactly 20/14 ones. The counts of adjacent pairs of ones within each half are (9,6) and (11,8), so their parities also agree. Splicing halts after 154 defined moves, but a separate three-configuration exact backward certificate proves the splice is unreachable.

Consequently an invariant cannot prove blank safety if it is required to permit arbitrary independent recombination under just these matching observations. This is a restriction on such proofs, not evidence that H452 itself halts. In particular it says nothing about a method that retains the order of the packed left words or correlates both tails at actual return boundaries. No two-cell-radius claim is made for **exactly** equal populations.

## A counted NGramCPS search

The experimental `h452-counted-context.cjs` search tracks a left and right window, plus counts of ones in each entire half modulo m. The dictionaries associate the first k bits and a residue with an admissible next bit. Include the number of adjacent ones modulo h by passing h as the fourth argument. A left move writes the old right head before pushing: transfer the suffix fact to the rewritten stack as well as recording the new longer right stack. An observed abstract F0 blocks a proof by that abstraction; it is not a literal trace.

All 65 tests with k=2…14 and m=1…5 admitted an abstract F0 before the state cap. All 22 tests with k=2…12, m=2 or 3, and adjacent parity also admitted an abstract F0. These finite-model searches are experimental, separate from the kernel-checked splice theorems. Keep cut provenance, not just more of the same counters. The [maximal-sweep report](H452-MAXIMAL-SWEEPS.md) describes the related exact turn obstruction.

Reproduce with `bash bb6/recheck-h452-counted-splices.sh` (Lean 4.36.0-rc2 and Node), or run the abstract searches separately:

```sh
node bb6/h452-counted-context.cjs 2,3,4,5,6,7,8,9,10,11,12,13,14 1,2,3,4,5 4000000
node bb6/h452-counted-context.cjs 2,3,4,5,6,7,8,9,10,11,12 2,3 4000000 2
```
