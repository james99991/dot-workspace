# F321: exact backward connector into phase two

Machine `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`, group 88.
The result is for the exact counter model with seed `(1,1)). It
changes the backwards search space but supplies **no blank-tape
verdict**.

## The two exact ways into (a,2)

Write `a+2=4^(j+1)U`, with U odd and at least three, as required
by the [earlier even-output invariant](F321-RESET-TWO-ANCESTRY.md).
Then `(a,2)` is reachable exactly if an earlier state `(U+z,z)`
is reachable for some `z=1 mod 6` satisfying at least one of:

- **Far endpoint:** `U+2z+1+6(j+1)=a+2`. This is a single
  possible value of z.
- **Middle interval:** put `x=4^j U-2). Then
  `2x+2 <= U+2z+1+6j <= 4x`. This gives one arithmetic
  progression of possible z within a closed interval.

The corresponding tail of the run is `H F^j F` or `H F^j M`.
This statement is an iff, including both exact branch guards.
It covers arbitrary depth j and exact bounds, not only a fixed
modulus or a finite run.

For necessity, the last predecessor is Far or Middle, in either
case with first coordinate x and second coordinate of the same
parity as x. Peel j forced Far moves from that parent to the odd
source with first counter U-2. The source's second counter is
above two. Its only incoming move is High, from exactly the
displayed earlier state. The polarity and odd-source checks
give z=1 mod 6. Far adds six to the sum of the counters, so
the total sum determines the single Far endpoint; for Middle,
the last second counter must lie in the exact interval
`[x+2,3x]` with the same parity as x. This is equivalent to
the displayed inequalities. For sufficiency, any reached earlier
state in the displayed conditions legally takes that High and
all of the Far moves reconstructed by the two endpoint equations.
The lower bound on the final second counter guarantees the Far
guards, and the interval itself guarantees the final Middle guard.

The Far path is impossible if `(U+2(j+1))%4 != 1`.
It cannot be dropped in general: the authentic sixth counter
move reaches `(26,2)` via Far, and its connector has just the
Far point z=7. In contrast, the authentic `(18,2)` at move three
has only the Middle point z=1. These checks are in Lean. In the
two-million-move replay, 1,249 phase-two visits used Middle and
one used Far. Frequency is not a proof of future exclusion.

## Two earlier prepared halting families

For the [earlier three-block families](F321-HF-THREE-BLOCK.md):

- For `H^(174+384i) F H^7` from phase two, the exact stopping
  equations force `a+2=64 U` with `U=1+2(i%2) mod 4`. For
  every **even** i, the Far branch is ruled out and the sole
  immediate ancestral target is the Middle interval with
  `x=16U-2` and `S=U+2z+13).
- For `H^(20892+32256i) F^3 H^9` from phase two, the exact
  equations force `a+2=4U` with `U=1 mod 8`. The Far branch
  is ruled out for **every** i. The sole immediate target is
  `(U+z,z)` with `z=13 or 19 mod 24` and
  `(U-3)/2 <= z <= 3(U-3)/2`. Looking one predecessor further
  halves the earlier modulo-six progression: reverse Far needs
  an even first counter at its source, so z=5 mod 8. Reverse High
  needs either an odd source with second counter one mod four
  (z=5 mod 8), or an even source compatible with the four-adic
  restriction (z=3 mod 8).

Lean proves these reductions for the entire indicated
progressions. They do **not** exclude reachability of the
remaining Middle intervals. In particular neither halting family
is ruled out by this step. The authentic finite replay even
contains three and forty visits, respectively, sharing the
small-modulus tests of the checked prepared examples. Those
coarse residue classes cannot by themselves be excluded.

## Recheck and use

Run `bash bb6/recheck-f321-phase-two.sh` with Lean 4.36.0-rc2 and
Node. The independent audit compared the exact predicted connectors
against 159,722 direct counter paths, rechecked 19,966 successful
connectors, and compared the two search modes on 1,681 phase-two
targets. Both modes agreed on the verdicts for those finite queries.
The exact search option `phaseTwo:true` in
`f321-affine-ancestry.cjs` replaces a singleton phase-two target by
these affine pieces, including the extra residue split where applicable.
It used 45,979 versus 49,096 popped
nodes in that comparison. These tests are separate from the
all-time Lean statements.
