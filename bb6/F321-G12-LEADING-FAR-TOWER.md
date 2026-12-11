# F321: work backward through an arbitrarily long leading Far burst

**No blank-tape verdict.** The target is
`1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` (community group 88).
This treats the earlier Middle branch of the G12 ancestry in
[the arbitrary-word ledger](F321-G12-ARBITRARY-FAR.md).
It does not cover every way F321 could reach its halt diagonal.

## Remove the leading Far power

Suppose an earlier reset is followed by `i` High moves, then `m`
consecutive Far moves, then a suffix of arbitrary guarded High/Far
blocks. Write the suffix ledger as `(alpha,beta,delta,sigma)`, with
`delta=2^b` and `b` the width of its forward binary branch encoding.
Let `C=delta-alpha-1` be the complement of that encoding,
`w=b+2m`, and `K=2^w-C`. If `A,D` are the shifted counters
immediately before the Far burst and `V` is the final shifted first
counter, `hfLeadingTowerBitLedger` gives the exact equation

    K A = V + C(D+sigma+6m) + beta - delta sigma.

The quotient is the physical counter A, not an arbitrary integer.

For the older G12 Middle endpoint let `P=2^h` and
`S=12684804112`. The physical Far burst has `2m<=h` because
its shifted first counter is at least `2*4^m` and the endpoint
mass is less than `3P`. If the suffix's cost `sigma<=h`, the total
mass guard is automatic and the first High depth is `h-2` or `h-1`.
Putting `4D=qP` gives the exact scaled ledger

    K(SA) = L P + J,
    L = 8456175616 + 3171201028 C q,
    J = S[C(sigma+6m)+beta-delta sigma] - 3171265541 h - 3176666228.

The permitted values of q are 4, 5, 8, 10. For at least three leading Far
moves and an **even-width** suffix, the lower depth is impossible and the
higher depth must have reset phase two, so **q=10**. This applies to
mixed suffixes as well as a terminal High block.

## Two complementary dividends

Reduce `P=2^h` against `K=2^w-C`. Put
`A'=L*C^floor(h/w)`, `u=2^(h mod w)`, `v=2^(w-h mod w)`,
and `B=abs(J)`. Both `A'u+J` and `A'C+Jv` are exact multiples
of K, and `uv=K+C`. If neither multiple is zero, Lean proves

    K <= C  or  K <= 2B  or  K <= 2A'C  or  K <= 8A'B.

For example, if the first three inequalities fail, the two nonzero
multiples give `K<=2A'u` and `K<=2Bv`. Multiplying and using
`uv=K+C<2K` gives the fourth inequality.

The multiples cannot cancel when the suffix width is even and its
cost is not 1 modulo 3: `C=0 mod 3`, `J=1-sigma mod 3`, and
powers of two are invertible modulo three. If `floor(h/w)=0`,
the first multiple is the original positive physical ledger.
For a fixed eligible suffix, the displayed cut implies
`m=O(sqrt(h))` as h increases. The exact disjunctive cutoff is
kernel-checked; the asymptotic statement follows from it.

For a fixed h, take `Bmax=abs(J at m=0)+3*S*C*h`, which bounds B
throughout the physical interval `2m<=h`. For C positive, replacing B
by Bmax makes the right-side tests nonincreasing with m while K
increases. The independent enumeration uses that to rule out the
entire range above the first strict cutoff, not just numbers below
an arbitrary scan cap.

## Adjacent towers

If there are no later Far moves, and the final High block has even
length g at least 4, every authentic origin with at least three leading
Far moves satisfies `6m+g=0 mod 4` but `6m+g!=0 mod 16`.
The excluded residue would give the earlier phase-two reset's
shifted first counter valuation three instead of an even valuation.
For example, g=4 excludes `m=2 mod 8` at every index.

The terminal length g=4 is outside the generic modulo-three proof.
Its complement is 15 and the constant is 6 modulo 9. When the
quotient `floor(h/w)` is at least two, the leading term has a
factor of 9 and both complementary dividends are nonzero. When the
quotient is smaller than two, the exact linear constant is nonnegative,
so both dividends are positive. Lean verifies the same size cut for
this additional branch.

## A concrete lift survives

A larger lift shows why those finite exclusions cannot be treated as
all-index closure. With suffix H² and three Far moves, the lifted index
`j=24219+49156*44=2187083` (h=70,546,570,140) passes the **full**
scaled divisor. The independent audit reconstructs the exact quotient
residues, verifies all three Far guards and the final Middle band using
symbolic affine inequalities, and finds the prepared reset's shifted
first counter is 156 modulo 384, so its 2-adic valuation is the allowed 2.
`nineG12ThreeLiftModuli` kernel-checks the four exact integer-division
conditions without expanding the huge exponent.
`nineG12ThreePreparedThroughMiddle` kernel-checks the physical guarded
counter segment whenever those integer coordinates and scale bounds
are met. This is a prepared path, not an authentic blank-tape halt.
The source is now an explicit ancestry target, rather than a candidate
ruled out by testing only the least index representatives.

Reproduce the modular reconstruction and guard arithmetic with
`node f321-g12-lift-counterexample-audit.cjs`.

## Verification

    bash recheck-f321-g12-older.sh
    node f321-g12-leading-tower-audit.cjs

The separate Node implementation uses forward affine composition
rather than the Lean reverse fold. Its finite counter diagnostic
checks 1,037 physical Far-burst ledgers on 1,800 reset intervals
(935,279 counter moves), including 338 bursts with another Far in the
suffix. This does not extend the certified blank-tape prefix.

The optional index scan takes arguments `j:HighLength` or a literal
post-burst word, for example:

    node f321-g12-leading-tower-audit.cjs 4456:2 4456:HFH 4456:HHFHHHH

The [checked output](f321-g12-leading-tower-audit.jsonl) covers every
burst length m>=3 at the four least G12 index representatives
4456, 24219, 30454, 35269 for each of the five terminal High lengths
2, 4, 6, 8, 12. It also covers the two mixed suffixes H F H and
H H F H H H H at j=4456. Across these 22 cases, 656,383 lengths
below the size cut were tested and none satisfied even the first
divisor K. Any survivor would also have to satisfy the full
divisor `S*K`. At j=4456, g=2, for example, the physical upper
bound is 71,876,814 but the arithmetic proves every m>=7,573
impossible before enumeration. To reproduce the complete finite audit:

    args=()
    for j in 4456 24219 30454 35269; do
      for g in 2 4 6 8 12; do args+=("$j:$g"); done
    done
    node f321-g12-leading-tower-audit.cjs "${args[@]}" 4456:HFH 4456:HHFHHHH

These are independently checked finite index exclusions, not
kernel-certified enumerations and not claims about lifts to all
indices. Other suffixes, other index lifts, and other routes to the
terminal diagonal remain open.
