# F321: the G12 interval that ends in Far

**No blank-tape verdict.** The exact target is
`1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` (group 88).
This treats the earlier Middle branch of the G12 ancestry, when the
last step before it is Far rather than High. It complements
[the arbitrary-word ledger](F321-G12-ARBITRARY-FAR.md) and
[the leading-Far bound](F321-G12-LEADING-FAR-TOWER.md).

## The final Far can be removed exactly

Write the shifted Middle endpoint as `(V,X)`, with `P=2^h).
The old first-counter residue `V=8 mod 16` allows only one terminal
Far. Its previous shifted counters are `(W,X')), where

    V = 4W
    X' + 6 = X + 3W
    W = 2 mod 4,    X' = 1 mod 3
    7W-4 <= X' <= 15W-9
    P < X' < 5P/2.

Lean proves these bounds from the original guarded blocks and the
G12 arithmetic. A High-only route from a prior reset would have
`X'=(c+3)2^i` with c either 1 or 2. The phase and strict band rule
out both choices at every scale. So a history ending in Far needs
another Far earlier in the interval.

## Higher two-Far histories have one possible gap

For a separated history `H^i F H^k F` with `i=h-1`, the
first-gap theorem forces reset phase one and `k<=12`.
The final phase forces k odd. The earlier authentic reset's residue
reduces this to k=1, 7, or 9. The one-Far ledger just before the
last Far is

    (3*2^k+1) Z + 3W = 4 D_H + 3k + 24,
    X' = 2^k Z.

For k=1 or 7 the left divisor is zero modulo 7 but its required
right side is not. Hence the higher route requires **k=9**. The
scaled divisor is then

    1537 | 380545204736*2^h + 9513796623*h + 2597230037532.

The four least index representatives do not pass it; their lifts
do. With `j=j0+49156t`, an independent script checks one complete
period of t modulo 19,981 for each j0. Each has 13 valid residues.
The least lifts are 158, 86, 144, and 5,711 for j0 equal to 4456,
24219, 30454, and 35269 respectively. The same script checks the exact
quotients and guards for these four least lifts by affine arithmetic
in the symbol P, without materializing the huge tape counters. The
earlier prepared phase-one source is 22 mod 24, so an authentic source
would have to be a Middle image, not Equal, if it is the output
of an actual reset rather than merely a state with second counter 1.

    bash recheck-f321-g12-older.sh
    node f321-g12-terminal-far-audit.cjs

The lower initial depth, histories with more than two Far moves,
and blank reachability of the earlier sources remain open.
