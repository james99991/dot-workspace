# F321: a checked backward ledger for arbitrary High/Far words

**No blank-tape verdict.** This replaces separate arithmetic derivations
for one and two Far blocks with one Lean-checked induction. The word
must still have every physical High/Far guard and exact counter
endpoint. The ledger summarizes the word; it does not assert that a
candidate word occurs or that its source is reachable from blank.

## Scalar backward recurrence

Use shifted counters A=a+2, D=d+3. If the endpoint is (V,X), write
T=V+X. Traverse the blocks in reverse order. Initialize
(alpha,beta,delta,sigma)=(0,0,1,0). At every current state (A,D),

    A+D+sigma = T
    delta·D+beta = X+alpha·T.

* Inverse H^r multiplies delta by 2^r and adds r to sigma.
* Inverse F^m, with f=4^m, adds delta(f−1) to alpha and
  delta[(f−1)sigma+6mf] to beta, multiplies delta by f, and adds
  6m to sigma. The right sides use the old coefficients.

`hfReverseFoldSound` proves those two exact identities from physical
guarded blocks. `hfReverseFoldBounds` proves alpha+1≤delta and
beta≤sigma·delta. Stronger still, `hfReverseOffset` gives the centered
error bound **−delta≤beta−alpha·sigma≤2delta** for every word. To see the
idea, let e=beta−alpha·sigma. Inverse H^r subtracts alpha·r from e
while multiplying delta by 2^r. Inverse F^m adds
6m(delta−alpha) while multiplying delta by 4^m. The uniform error
implies a two-counter-unit lower and one-unit upper envelope for
D around (X+alpha·(A+D))/delta. It needs no small-mass guard.
`hfReverseBitsExact` identifies alpha as the binary value of the
forward branch word, using one zero for High and two ones for Far;
delta is 2 to that word's bit length. This gives an exact binary
interpretation of the centered envelope, not just a numerical fit.

## Geometry at the exact G12 Middle endpoint

Write P=2^h and let i be the initial High depth before the first
Far group. Under **131072·sigma≤P**, for any number of later Far
groups the only initial depths are i=h−2 and h−1. At i=h−2 the
first Far group is at most one move in phase 1 or two moves in phase 2.

* At i=h−1, if the first Far group contains one move and is followed
  by a nonempty High gap, it must be phase 1 and the gap is at most
  12 High moves. This conclusion needs no small-mass guard once the
  higher depth is given.
* At i=h−2 in phase 1, if the first Far is single and another Far
  follows the first High gap, the gap is at least 13 under the
  same mass guard.
* At i=h−2 in phase 2, if the first Far group contains two moves
  and another Far group follows, the gap is at least 10 under
  that guard.

These are inequalities about the first groups, regardless of the
later word. `hfLeadingFarGapWithLoss` retains the mass already spent:
with f=4^m and q=2^k it bounds
`f q D_H+(f−1)q sigma+6mq ≤ ((f−1)q+1)T`.
In the higher phase-one arm this gives
`2^k(3 sigma+W+6)<T`, independent of the small-mass guard.
When there is no final High block, `nineG12TerminalFarSingle`
proves the final Far group is at most one move.

For canonical positive alternating blocks starting
forward with Far, a sufficient guard is
`131072·(h+5)·(number of Far moves)≤P`. Each subsequent High block
is shorter than h, and their number is at most the Far count.
This covers unbounded Far counts as h grows, but not every possible
history.

There is also a separate all-word authentic-reset residue test
`nineG12ReversePhaseAndWeight`, independent of the mass guard.
If the final High block has length at least 3, let N be the
total High count including i and let B=i+sigma. Phase 1 requires
N even and B=4 mod 8 or B=10 mod 24; phase 2 requires N odd and
B=3 mod 4.

## Generated moving divisor

Pull the terminal High length g out of the backward word, with
s=2^g and X=sZ. On the remaining reverse word let L=alpha,
delta₀=delta, and B₀=beta, starting from the ordinary seed.
Lean factors the full coefficients as
(sL, s(B₀+Lg), s·delta₀, sigma₀+g). The exact endpoint equation is

    (Ls+1) Z+L V=delta₀ D_H+L g+B₀.

As soon as the inner word contains a Far, L>0 and both L and B₀
are divisible by 3. Also delta₀ is 4 times a power of 2. At the
pinned depth, eliminating V gives a positive leading coefficient
D nonzero modulo 3 and a nonnegative constant term W divisible
by 3. The earlier checked moving-modulus proof then supplies

    L·2^g+1 ≤ D(B+D)+B, with B=L^floor(h/g)·W.

For each fixed inner word this implies a square-root-scale bound
on g. The checked theorem is the exact inequality. For variable
inner words its coefficients change with the word; the bound does
not prove a uniform square-root bound over all possible histories.

## Verification

    bash recheck-f321-g12-older.sh
    node f321-hf-reverse-audit.cjs

The separate audit samples 1,800 genuine reset intervals in the
counter model, checks the backward equations on 699 qualifying
intervals (including 173 with at least three Far moves), and checks
the generated coefficient algebra in 8,388 modular settings. The
audit also checks the binary interpretation, centered error, and
loss-adjusted first gap inequality on that same prefix.
It is an independent check of the algebra, not evidence of
complete coverage of the blank-tape orbit. The remaining proof gap
includes histories outside the mass guard and all guarded words
that survive the inequalities.

The kernel-checked `hfCanonicalTerminalBaseOdd` additionally shows that the generated base `L` is odd for a canonical word with a positive Far run immediately before its terminal High run.
