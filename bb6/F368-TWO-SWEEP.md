# F368: two literal sweeps and the reduced halt guards

Machine `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`, group 265.
This is a new recurrence with exact tape transformations, not a
blank-tape verdict. It complements the [one-sided C0 gate](F368-ONE-SIDED-GATE.md)
and [packed-polynomial grammar](F368.md).

## Exact normalized outer return

A configuration is an outward left tape L, the scanned bit x,
and an outward right tape R. Lean proves the relative-tape
evaluator is exactly the integer-indexed primitive table, for
arbitrary tails. At an outer A boundary, R starts with **101**.
The actual blank run enters this family in **seven** defined
moves with x=0 and L empty.

- A right sweep eats a pair `1v` in two moves, pushes `0(1-x)`
  on L, and takes head bit v. A zero delimiter instead sends it
  to D0, in two moves for x=1 and four for x=0, preserving that
  right delimiter. The pushed pair bank is read in reverse order.
- In the fused D0 left sweep, packet `010` returns to D0 in
  3 moves and prepends `101` on the right. Packet `10b` returns
  to D0 in 5 moves for b=1 or 7 for b=0 and prepends `011`.
  This second rule includes the intervening short A visit.
  Packet `011` reaches D1 in 3 moves. Packet `00b` exits to
  A with head b and a right `101` prefix. Packet `11` exits
  to A with head 1, replacing `11` on the left by 0 and
  prepending 1 on the right; these two exits take 3 moves.
- The initial right prefix forces a nonempty new left bank.
  Therefore a `11` exit cannot be the first D packet, and
  the last continuing packet has already set the right prefix
  to `101` or `011`. In the latter case the exit already
  restores the outer `101` prefix. In the former, a seven-move
  connector restores it exactly. Lean proves that on **every
  finite tape** in the outer family the two sweeps make a
  positive-time move to D1 or back into the outer A family.
  This does not exclude the D1 alternative.

## Exact safety test after dropping three-pair blocks

The fused left sweep hits D1 iff its starting left tape is in
`E=(010|100|101)*011` followed by arbitrary tape. In the new
bank, each consecutive triple of pairs with second bits `11b`
is exactly the two packets `010`, `10b`. It drops all three
pairs, preserves both older tails, prepends `011101` on the
right, and takes 8 or 10 defined moves. Lean verifies a single
group, its arbitrary finite iteration, and preservation of E.

Once a maximal sequence of these groups is removed, if three
or more pairs are left, failing the `11b` condition produces
an A return before the older left tape is read. Otherwise the
tests on the older left L are exact:

| Remaining pairs | This sweep hits D1 exactly when |
| --- | --- |
| 0 | L belongs to E |
| 1, with second bit b | b=1 and L starts with 1 or has its first bit deleted to give a member of E |
| 2, with second bits b,c | b=1 and cL belongs to E |

In the one-pair row b=1 is required for **both** subcases.
The normalized initial right prefix forces the first two
consumed pairs to be `10,1v`, so the last two deposited
second bits are always `1,1-x`. The two-pair row therefore
reduces to **`E((1-x)L)`**. Lean checks the bank suffix and
the two small remainder tests directly.

A separate common return has x=1 and right prefix `10110`.
Each leading left `01` simply moves across the head in 12
defined moves, keeping x=1 and inserting `01` after the
fixed right prefix `1011`. Its arbitrary iteration is
kernel-checked and supports batching these returns.

## What fails and what to prove next

The shifted-left test `E((1-x)L)` was false at every one of
72,970 normalized blank boundaries audited through 1,273,233
defined moves. But it is **not** an inductive invariant on the
whole right-prefix family. Prepared x=1, L=`0001011`,
R=`1011010` passes the test and returns safely after 12
moves. Its new x=0, L=`01011` fails the shifted test and the
next sweep halts after 17 further moves. Lean and literal
replay both verify this counterexample. An even looser claim
that E(L) never holds is false on the *authentic* finite
trace (first example at step 14,618). The remaining task is
to prove how the older left tape and right-produced bank are
correlated on the actual orbit, or to exhibit an authentic
D1 witness.

Run `bash bb6/recheck-f368-two-sweep.sh` with Lean 4.36.0-rc2
and Node. The independent JS replay checked full tapes, clocks
and halt flags for 65,536 prepared configurations (11,612
stops). It also independently reproduced the normalized blank
prefix, including all 17 B1 exits. The 12-move shortcut covered
54,871 of the audited normalized returns in 8,898 batches,
with identical endpoint and total clock. These finite tests
are distinct from the unconditional local Lean theorems.
