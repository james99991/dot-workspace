# F368: exact left-seam provenance and guarded erasure

Exact machine: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
No blank-tape halt or nonhalt verdict.

## Where a left 11 can come from

The two-sweep return deposits zero-first pairs against the old left
tape. Its left sweep then deletes a prefix of that combined word,
optionally inserting a single zero on the B/Q exit. Lean
`fusedExitSurvivor` proves that this remains true across arbitrarily
many thin returns fused into a wide episode. Its exit scanner consumes
exactly that original prefix: the virtual bits on F/P and B/QQ restarts
are accounted for separately.

`depositOrigin` locates every adjacent left `11` either in the old
left tape or precisely across the deposit/old-left join. A new pair
is possible only at head 0 with the old left beginning 1. If no pair
was present on the old tape, `erasureIffBankGone` proves that the new
pair disappears exactly when the whole deposit has been consumed.
These are arbitrary-length statements, not replay observations.

`guardedSeamErased` gives a right-only sufficient test. At a wide
entrance with a leading 1 above a pair bank and a valid right word,
fold the six-state thin scanner over the deposited bank. Pending
`01` would recognize a stop on the leading seam; the escape state
allows an early exit. If the classifier is **neither**, the complete
episode exits nonthin without any adjacent 11 on the left. The proof
uses the scanner's literal cut length to rule out an early exit.
This proves the local conditional rule, **not** that all authentic
seam entrances satisfy the right-side test.

An independent check audited 26,112 prepared configurations; 688
seam cases meet the new guard, and all escape without a surviving
11. In the 73,000-return blank diagnostic prefix, all 26 births
meet the guard (17 P:1, eight P:0, one QP), and all 26 are erased
before the next wide entrance. The longest observed marked life
was 381 individual normalized returns. The erasures split into
17 B/P, eight F/P at head 1, and one F/P at head 0. None of those
counts is an all-time bound.

## Why local-context saturation still fails

The forward experiment computes the exact one-episode post-image
of the current k-gram language in padded `reverse(R)#xL`
coordinates, intersected with the proved nine-state right language.
Only transitions on complete accepting input paths contribute
output grams. All shared and side-separated windows from lengths
3 to 40 reach an abstract stop rather than an inductive fixed point.
Tagging left windows by right prefix, by the right stop classifier,
or both still permits a prepared stop. These are failed abstractions;
none claims the prepared tape appears on the blank run.

At length 25 with a three-bit right tag, the reported prepared
24-move stop has no exact predecessor in the previous approximate
language (regular singleton preimage and DFA intersection). The
round instead joins windows from distinct configurations. One
source of the new windows really does reach a *different*, longer
prepared 24-move halt tape. Thus the obstruction is not limited to
that shortest representative: the source approximation already
allows a real two-episode prepared stop.

Lean proves both stop shapes for arbitrary unread tails: head 0,
right prefix `1010110`, and left prefix `101011` reach D1 in
24 moves; prepending `101000` to that left prefix reaches the stop
shape in 24 more. Node independently checks the selected witnesses
and the 48-move source/stop tape.

Adding the erasure test to the prior guarded DFA and pruning exact
outgoing edges still gives no closed blank family: five descending
layers retained blank (78,202 states at layer five), and the sixth
exceeded 180,000 determinized states. The next proof obligation is
the **authentic relation between a newly produced leading seam
and the deposited bank's erasure mode**. Longer windows alone
did not establish it.

```sh
LEAN=/path/to/lean bash bb6/recheck-f368-left-provenance.sh
```
