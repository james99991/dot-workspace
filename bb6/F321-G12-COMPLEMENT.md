# F321: the dual modulus removes the two-Far tail exception

**No blank-tape verdict.** These results concern the earlier phase-one G12
ancestry of a particular prepared F321 terminal family. They extend
[the guarded two-Far ledger](F321-G12-TWO-FAR.md), not the set of proved
facts about the full blank-tape orbit.

## Separated Far moves

For the guarded route H^i F H^k F H^g with k>0, put s=2^g, w=k+g,
C=3s+1, and K=12·2^w+C. Eliminating the inner High power gives

    K | D*·2^h + W*,

    D* = C(3171201028(4n−32)+4325504)+304422322176s,
    W* = 4(9513796623h+38054412336g+16395600)
         +3171201028((144k+864)s+48k+684).

The three permitted initial depth/phase pairs have n=16, 20, or 32.
In particular D* is nonzero modulo 3 and W* is zero modulo 3.

For q=floor(h/w), r=h mod w, A=D*·C^q, B=12^q W*, u=2^r, and
v=2^(w−r), the two divisible expressions are

    A u + (−1)^q B,
    −A C + (−1)^q 12 B v.

Neither vanishes, by reduction modulo 3. Lean proves
K ≤ A(C+B)+B with a short complementary argument. If K were larger,
the first expression would imply K ≤ A u+B. If 12 v>A, integrality
would give K≥(A+1)u+C, hence u≤B, a contradiction. So 12v≤A, which
makes the nonzero second expression smaller than K in absolute value.

`nineG12OlderTwoFarStrictCombined` removes the entire logarithmic
exception to **k+g<h+35**, at every index in this ancestry. Inside that
exception, the earlier reserve bound forces s≤2^38 h. The dual size
bound then forces K<2^162 h³<2^h, contradicting w≥h+35.
`nineG12OlderTwoFarFullDualBound` attaches the full complementary
inequality to the exact guarded path. For fixed g it implies
k+g=O(√h), and for g=O(log h) it implies k+g=O(√(h log h)).
These asymptotic statements follow from the exact inequality; Lean
checks the inequality and the strict combined cutoff.

## Adjacent Far moves, higher phase two

The previously allowed final High lengths were 4 and 8. Lean now
excludes **g=4 at every index and every lift**: the prior phase-two
anchor's shifted first counter is 8 modulo 16, an odd valuation
forbidden by authentic phase-two reachability.

For **g=8**, the same anchor's shifted first counter is 4U, U=1 modulo 4,
with 5·2^h/8<U<2·2^h/3. If an earlier reset reached that Middle through
a direct High-only interval, its arithmetic band forces a phase-two
source with shifted first counter 2 modulo 4. Authentic reachability
forbids that odd valuation. There is also a possible immediate Far
parent of the same anchor. Its shifted second counter must lie
strictly between 5·2^h/4 and 2·2^h, an interval containing no qualifying
High exit from either reset phase. Lean therefore excludes both
origins after a High-only interval from an authentic even-first reset
shape. Mixed ancestry and the remaining arms are not excluded. The
[one-Far follow-up](F321-G12-ADJACENT-EIGHT-ONE-FAR.md) treats the
first mixed earlier interval and leaves only its lower Middle arms.

The four least index representatives do not settle the g=8 lifts.
An independent CRT audit finds 913 candidates modulo 3,506,833 in the
lift parameter t for each j=j₀+49156t. Their smallest t are
1642, 1080, 1583, and 311 for j₀=4456, 24219, 30454, and 35269,
respectively. The audit verifies the full ledger divisor at all 3,652
representatives and independently reconstructs the exact quotient
residues for U, W, V, and Z. Lean's
`nineG12AdjacentEightPreparedThroughMiddle` shows that an integer
completion of these equations realizes the guarded High/Far path
through the final Middle at the counter level, from a prepared source.
That theorem does not show the source is reachable from blank; none
of the modular candidates is a blank-tape halt witness.

## Reproduce

    bash recheck-f321-g12-older.sh
    node f321-g12-twofar-complement-audit.cjs

The independent script checks both complementary dividends on 1,584
divisible examples and reconstructs the adjacent g=8 CRT candidates.
Neither check extends a finite simulation of the blank machine.
