# F321: two separated Far moves in the older G12 route

**No blank-tape verdict.** The object here is the older reset interval for
the phase-one G12 ancestry in [the earlier proof](F321-G12-OLDER.md). Its
shape is H^i F H^k F H^g with k>0. The parameters h,j satisfy
h = 20892 + 32256j. H and F are exact guarded counter branches, not guesses
about the shape of the blank orbit.

## What Lean checked

* `twoFarSourceCoordinates` checks the bridge from all three guarded High
  blocks and the two Far guards to exact shifted-counter equations. Here
  R and Z are the shifted second counters immediately after the first and
  second Far. The first shifted counter for the final Middle is V=v+2.
* `nineG12OlderTwoFarCut` shows i=h−2 or i=h−1. For the higher depth,
  the previous reset phase must be 1 and 1≤k≤12. At lower depth, phase 1
  instead requires k≥13; phase 2 remains possible. Both k and g are <h.
* `nineG12OlderTwoFarResidues` gives restrictions from authentic reachability
  when g≥3: for lower phase 1, k+g is 6 mod 8 or 12 mod 24; for lower
  phase 2 it is 1 mod 4; for the higher branch it is 5 mod 8 or 11 mod 24.
* `nineG12OlderTwoFarExactLedger` and `nineG12OlderTwoFarMovingCut`
  give the exact arithmetic condition and a moving modulus inequality
  for every h, k, and positive g on this route.

Put Q=2^k and L=3(4Q+1). The guard equations give

    (L·2^g+1) Z + L V
      = 16Q(c+3)2^i + 12Q(g+k) + 168Q + 3g + 24.

Eliminating V with the previous reset relations gives

    (L·2^g+1)·12684804112·Z = D·2^h + W,

    D = 3171201028[4nQ−8(4Q+1)] + (4Q+1)1081376,
    W = (4Q+1)(9513796623h+38054412336g+16395600)
        + 3171201028(48Qk+684Q+99),

where n=16,20,32 for lower phase 1, lower phase 2, and higher phase 1
respectively. This extends the [Pomme-inspired divisibility method](https://github.com/google-deepmind/cryptids/blob/main/BusyBeaver/BB6/Pomme/NonHalt.lean)
from a fixed base to a base that depends on the inner High length.

With h=qg+r, the numerator reduces to D·2^r+(−L)^q W modulo L·2^g+1.
For B=L^q W, Lean rules out the path if D(B+D)+B<L·2^g+1. The proof
covers all remainders by a pair of complementary sign and size bounds.
For the higher branch k≤12 makes L bounded, so the exact inequality
implies g=O(√h). This asymptotic statement follows algebraically;
the exact inequality is what Lean checks. Neither lower-depth branch
has been closed by this bound.

## Cuts on the lower-depth arms

The lower phase-two arm has an additional authentic reset test:
`nineG12TwoFarLowTwoMovingValuation` excludes an odd valuation of the
offset v−h−k−g−13 whenever the final High block is long enough to leave
that valuation unchanged. Its mod-16 consequence
`nineG12TwoFarLowTwoNoFive` excludes k+g = 5 mod 16 for g≥4.

`nineG12OlderTwoFarCoupledReserve` applies to all three depth/phase pairs.
It proves k+g < h+35 unless 2^g is at most the following linear expression:

    C = 12684804112(3g+3k+42) + 9513796623h + 9529998684.

The two exact guard equations force 12684804112·R = C modulo 2^g. If
k+g≥h+35, the product budget makes the left side less than 2^g.
If C is also less than 2^g, equality follows. But the left side
is 0 modulo 64513 and C is 9298 modulo 64513. Thus a large combined
tail is possible only when the final High length stays in the
logarithmic exception. More precisely, `nineG12OlderTwoFarCoupledQuotient`
proves 2^g floor(C/2^g) = 9298 modulo 64513 whenever k+g≥h+35.
The proof does not assume k is fixed.

`twoFarDualModulus` also eliminates 2^k from the exact ledger rather
than 2^g. The [complementary bound](F321-G12-COMPLEMENT.md) now uses
this offset to remove the logarithmic exception entirely.

## Adjacent Far moves

The exact k=0 case is separate. `nineG12OlderAdjacentTwoFarCut` excludes
g=0, eliminates the lower phase-one initial depth, and limits the
higher phase-two arm to g≤10. With both ancestry points authenticated,
`nineG12OlderAdjacentPhaseTwoFourOrEight` leaves only g=4 or g=8 in that
higher phase-two arm. `nineG12OlderAdjacentPhaseTwoBlockedFourBases`
then excludes both lengths at all four base indices (4456, 24219,
30454, 35269) using kernel-checked modular certificates for the exact
ledger. This does not exclude other lifts of the four residue classes.
The [follow-up valuation proof](F321-G12-COMPLEMENT.md) excludes g=4 at
all lifts and rules out a direct older source for g=8. The lower
phase-two and higher phase-one adjacent arms remain open.

## Reproduce

    bash recheck-f321-g12-older.sh
    node f321-g12-twofar-affine-audit.cjs
    node f321-g12-twofar-high-audit.cjs 4456 24219

The first command checks the Lean modules from a fresh build directory.
The second independently checks the ledgers on guarded counter routes,
including 877 routes ending at a phase-one Middle guard, and tests the
coefficient elimination and coupled reserve congruence modulo three primes. The third is a separate
integer audit of the higher branch at a fixed index. It checks all
positive g surviving the moving bound and the authentic residue cuts;
it is not a Lean theorem and is not a Turing-machine replay. Passing
the modular tests alone would not demonstrate an authentic reset.
The recorded audit tested 75,217 positive tail lengths at j=4456
and 175,194 at j=24219 across k=1,…,12; none passed the reduced modulus.
This excludes the higher initial-depth separated arm with g>0 at those
two representative indices only. That numerical audit does not cover
the lower-depth arms, other indices, or adjacent Far moves.
