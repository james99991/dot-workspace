# F321: remove prepared halts by tracing the actual phase-two ancestry

This works in the exact F321 counter model, with the authentic seed
(1,1). It does not decide the blank-tape machine.

Put A=a+2. Any defined transition writing an **even** second counter has
two properties: it multiplies A by 4, and its two **input**
counters have the same parity. High always writes an odd d, and Equal
writes 1, so only Far and the phase-two Middle reset can do this.
For Far, even output d means d−3a is even. For Middle, a phase-two
output means d−a is even.

Consequently, if k is the length of the most recent uninterrupted
run of even second counters in the authentic trajectory, then

    A = 4^k * U, with U odd and U >= 3.

The state just before those k moves had odd d and hence odd a, giving
the asserted bound on U. In particular the 2-adic valuation of A is
**exactly 2k**. This applies at d=2 as well as above it, closing the
hole in the earlier above-reset test. An authentic d=2 state has
a>=10, so its next step is High. Thus only the **last** move of an
even-d run can be a Middle reset; all earlier moves in that run must
be Far. The state before any Far-only part can be recovered
arithmetically by dividing A by the corresponding power of 4 and
adding the exact Far correction to d.

## Apply it to a whole family of genuine prepared halts

For d=2 followed by h High moves to the stopping gate, the exact
counter rule gives

    A + h + 5 = 10*2^h.

For h>=3, h+5 carries strictly fewer than h+1 powers of 2. Therefore
the 2-adic valuations of A and h+5 are equal. **Every such prepared
terminal anchor with odd valuation of h+5 is unreachable from
blank**, even though its own prepared run really halts. For example
(70,2) takes three High moves to (38,37), but A=72 has valuation 3.
The same reasoning discards the entire h=3 mod 16 progression.
Among High-only phase-two reset candidates h=3 mod 4, the odd-valuation
test by itself removes an asymptotic one-third: conditional on h+5
being divisible by 4, each additional trailing zero has the geometric
distribution for a dyadic residue.

Lean 4.36.0-rc2 checks the arbitrary-length valuation condition
(`authenticEvenSecondValuation`), its inversion at d=2
(`phaseTwoNextIsHigh`), and the all-scale exclusion on h
(`phaseTwoPureHighOddIndexValuation`). These are statements on
the actual reachable counter relation, not evidence from a finite
prefix or an assumption that all reset candidates are authentic.

The independent audit replays 256 prepared High-only stops; the
valuation excludes 85, including all 64 tested h=3 mod 16. The exact
inverse reset solver also exhausts the finite reset ancestry of the
tested survivors h=7, 11, 15, and 23 without finding the seed.
These examples do not cover the still-infinite family of surviving
exponents or terminal words with other branches.

Reproduce by compiling `F321.lean`, `F321EvenValuation.lean`, and
`F321ResetTwoValuation.lean` in order with the same LEAN_PATH, then
run `node f321-phase-two-audit.cjs`. For the earlier sparse-gate
result see [F321-BACKWARD-GATE.md](F321-BACKWARD-GATE.md).
