# H452: a complete halt criterion in state C0

Exact machine, group 452:
`1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`.
This is an equivalence with a reachability problem, not a blank-tape
halt or nonhalt verdict.

Left words include the head. Let G begin `1100` or `11100`,
followed by a positive odd run of 1s and a terminating 0. Let U
be any word made of tiles `1110` and `110`, including the empty word.
Then H452 halts on blank **if and only if** it reaches a state C0
with either of these configurations (both farther tails arbitrary):

1. Left `000 1^(positive odd) 0 L`, right `00 R`.
2. Left `00 U G`, right `00 R`.

The two long left-moving tiles respectively write `1001` and `101`
onto the right, and take four and three primitive moves. At a reachable C
with left beginning `111`, one of these two predecessors is forced.
At left beginning `110`, the additional three-move predecessor
`00 X | 00 R` is possible when the current tape is `110 X | 1 R`.
The stencils check every rejected alternative; the older right tail
of each long predecessor begins with 1.

Starting at the known C halt gate, each long inverse move strictly
decreases a finite right-tape support bound. Hence in finitely many
such moves the short C0 branch occurs. Conversely, from either C0
origin the forward three-move short transfer and the literal long
tiles lead to a known halt gate. For the second source, the clock
to that gate is 6 + the total bit length of U.

The theorem is `BB6.H452.AtomicCover.haltIffC0Origins`.
The 14 stencils use 18 complete ordered rejection cones, 57 rows
total, without assumptions on the tape suffixes. The separate replay
checks all local rules, plus 8,128 prepared halt paths and 286,048
literal steps. Prepared examples are not claims of blank reachability.

Recheck with `bash bb6/recheck-h452-atomic-cover.sh` (Lean 4.36.0-rc2).

## The mixed C0 family has an exact A0 entrance

Every mixed word U G begins with two 1s; write it `11 X`.
The corresponding C0 tape `0011 X | 00 R` is reachable exactly when
A0 `01 X | 1000 R` is reachable. The reverse route is forced by one
additional two-row predecessor rejection, and the forward route is
literally two moves, `A0 B1 → C0`. Both sides preserve their full farther
tapes. The exact equivalence is `BB6.H452.AtomicCover.mixedC0IffA0`.
