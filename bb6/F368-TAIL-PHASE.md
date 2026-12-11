# F368: inherited right-tail phase at a left seam

Exact table: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
No blank-tape halt or nonhalt verdict.

## A suffix test independent of the number of emitted groups

Write P=`101` and Q=`011` for the emitted packets, and A=`01`,
W=`1101` for right-language tokens. QP as a bit word is AW. A wide
A0 with a leading 1 over a left pair bank leaves no adjacent left
`11` if its exact erasure classifier passes the earlier test.

The new theorem pulls that test back through any leading
`P(QP)^m` on the right, with **arbitrary** (m). Run the observer
just on the reversed deposit digits supplied by the remaining
right suffix, through the first separator P or EOF. Denote the
result H. The final wide classifier is obtained by applying the
pair-digit word `(101)^m 11` to H. The accepted H states are exactly
QP, pending 01, or P:0. They are the same for every (m), including
0. The number of emitted QP groups cannot by itself decide erasure.

In particular, under the established right language, a break P
or QQ after the emitted QP groups always gives erasure, as does
EOF with no remaining word. For a suffix of (n) A tokens followed
by EOF, H is good exactly when (n mod 3
e2). Lean checks the
observer rows, the right-to-bank translation, both literal
corollaries, and the arbitrary-length EOF case.

## Exact transfer through thin restarts

At a thin entry, the right scan does not read the farther suffix
S after the fixed `1011`. Every 12-move A1 pair pop prepends A to
S, applying the digit-one map to its tag; that map cycles
QP → pending 01 → P:1 → QP. Apply that map a number of times equal
to the count of leading `01` pairs still on the left. The result
is **unchanged** over any batch of alternating pops. This is a
two-tape conservation law with exact literal clocks.

For A0 with an initial left pair followed by complete groups, the
checked packet exit F/Q produces `P(QP)^(groups+1) S`. An F/P
restart after one extra 010 packet instead changes the suffix to
`A(QP)^(groups+1) S`. Of the three good incoming tags, only pending
01 becomes bad at this restart. If the restart lands at A1 with
another left pair, the next 12 moves repair that tag to QP. That
repair is forced when the local data digits `10cd` are still within
a bank with neither 00 nor 010: both c and d must be 1. These
conditions are explicit; the proof does not assume the bank
extends across an arbitrary inherited seam.

## Why this isn't a blank proof

The corrected independent diagnostic accounts for all 26 seam
births: three wide-born had empty inherited suffix, three thin-born
had a packet break, 19 thin-born inherited a nonempty suffix,
and **one wide-born** inherited a nonempty suffix (return index
9149, tag P:0). Thus six are suffix-independent by the proved
rules, not seven. It checked 54,901 alternating pops,
8,595 grouped restarts, and all 26 occurrences of the temporary
bad tag from a good incoming tag had the exact one-pop repair.
These figures are observations, not an inductive bound. In
particular, other bad incoming tags also occur. At head 0, 23
of the observed bad-tag cases exit wide, all without a seam:
20 start with empty left and three with exactly `(01)^3`. Lean
checks both empty-left exits for arbitrary right tails (19 and
27 moves respectively). The other four observed bad-tag A0 cases
restart thin. Establishing these source-shape alternatives for
every authentic bad-tag A0 is a concrete remaining obligation.

A prepared A1 with L=`00000001`, R=`101101` creates a wide seam
after 31 moves; the adjacent 11 is still present in the next wide
configuration at move 60. A second prepared thin tape (head 0,
L=`000001`, R=`10110101101`) reaches D1 at move 88. These
literal replays rule out ignoring the inherited suffix. Neither
starts from blank.

Reproduce with:
```sh
LEAN=/path/to/lean bash bb6/recheck-f368-tail-phase.sh
```
