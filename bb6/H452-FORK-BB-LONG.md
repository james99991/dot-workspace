# H452: aligned bank certificates and a synchronized run transfer

Exact machine: `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`.
This extends the [fork exclusions](H452-FORK-AA.md), not a blank-tape
halt/nonhalt decision.

## Why the first widening failed

The inverse transport between ones runs is exact. Starting with A1 and
`110 X | 11 R`, five literal transitions give `1101 X | 1 R` in A1.
With at least three left ones after `110` and two initial right ones,
the inverse stencil is exhaustive: each chunk removes exactly one left
one and adds one right one. `BBDebt.debtReduce` proves that any such
reachability question reduces to two left ones and the same combined run
budget. `BBDebtTerminal.noDebtRun` excludes this whole run family when
the retained suffix is one of the four observed gate cylinders and the
right run is followed by `00000100100`. The two farther zero cells are
part of the certified guard; dropping them is not justified.

## Four and five retained B tiles

Ordinary widening invented longer left ones runs by pumping them
independently of the bank. We instead aligned adjacent bank-depth cones
and widened only at verified consecutive rail insertions. The remaining
closure obstruction was an A1 pattern with left `1111 X` and right
`(10)^d100100R`, which was already excluded by the AA inverse-rail
induction. A new padded right-reader recognizes this whole A1 family;
Lean proves the reader accepts every reachable A configuration. Using
it as a guard alongside the three C clamps then closes the four- and
five-B readers without adding any extra closure rounds.

`ForkBBLongBridge.noPositiveFourOrFiveB` excludes both B-only counts
on the three-leading gate with arbitrary positive bank depth, arbitrary
positive odd gate run, and arbitrary outer tails. The common reader has
4,177 states over six modes. The certificate checks all eleven literal
transitions with exact predecessor products. The alternative model does
not supply soundness; the Lean checker does. The independent literal
replay checks 384 prepared forward compositions through F0 (466,752
moves), not reachability from blank.

The two-leading branch, relay, zero bank, and remaining mixed or longer
pure-B words are still open. Even with A/F clamps, antichain compression
did not close the six-B model at 50,000 rows. Don't infer a result about
those cases by increasing the simulation cap.

Run `bash bb6/recheck-h452-atomic-direct.sh` (Lean 4.36.0-rc2).
