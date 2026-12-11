# F321: phase-one sieve and a certified backward residue tree

Machine `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`, group 88.
All results are for the existing exact counter model with seed `(1,1)`.
There is **no blank-tape halt or nonhalt verdict**.

## An all-time restriction at d=1

At any authentic phase-one point `(a,1)`, either it is the seed,
`a = 6 mod 8`, or `a = 8 mod 24` (Lean: `phaseOneAuthenticResidues`).
The [previous polarity invariant](F321-ODD-SOURCE-TOWER.md) explains
why. High cannot give d=1. A Far or Middle move giving d=1 needs an
opposite-parity predecessor, so the first predecessor counter must be
even and its output first counter is `4x+6 = 6 mod 8`.
The other possibility is Equal from `(n,n)`. If n is odd, the
odd-source theorem forces n=1 mod 4 and again the result is 6 mod 8.
If n is even, polarity forces n=2 mod 3 and the even-output theorem
forces n=2 mod 4, so `2n+4 = 8 mod 24`.

Applying the cut to a legal phase-one High-only stop, whose first
counter satisfies `a+6+h=8·2^h`, forces the High count
`h=4 mod 8 or h=18 mod 24`. This is necessary, not sufficient, and
does not apply to a stop with intervening Far moves.

## Exact ancestral exclusions inside a known mixed stopping family

One of the five remaining progressions from the earlier
[three-block study](F321-HF-THREE-BLOCK.md) has path
`H^(21+42j) F H^3` from phase one. Its exact equations are
`49U=60·2^h+87` and `a+h+6=U+4·2^h`. They give
`a=20+6j mod 24`. The phase-one restriction rules out **every**
member with `j=0 or 1 mod 4`, half the progression. Lean checks
this from the equations and the stated parameterization.

The next member, h=105, passes this initial restriction and really
stops when prepared: the initial first counter is
`211930484021829699123693727723160`, and its stopping second counter
is `105965242010914849561846863861637`. Its complete inverse tree
begins with a forced Equal and Far, then branches through legitimate
inverse High and Far edges. The three leaves fail respectively an
even divisibility test, the arbitrary-depth odd-source test, and the
odd first counter theorem. The same complete tree is valid for
every `a=44696+32768t`, where t is any natural number: the lower
bounds remain valid and all relevant low bits are fixed. The smaller
representative 11928 fails the phase-one restriction directly.
Thus **no** authentic `(a,1)` can have `a=11928 mod 32768`.
In the prepared family this excludes every `j=2 mod 16384`,
including h=105. The infinite residue exclusion and the concrete
prepared stop are both Lean-checked.

## Backward search and audit

`f321-affine-ancestry.cjs` applies these invariants to an exact reverse
search from a specified counter target. A pending node represents
`(a+da*i,d+dd*i)` for integer i in a finite interval. Reverse High
and Far clip the interval by affine divisibilities and guards.
An exact d=1 or d=2 intersection is handled separately, allowing
both the inverse H/F routes and inverse Equal/Middle. A Middle
predecessor starts a bounded affine family instead of materializing
a potentially enormous interval. The root is a special singleton.
Every inverse edge lowers the counter sum. Nodes are pruned by
exact affine intersections with the new modulo-24 conditions, and
singleton even states by the full valuation and odd-source checks.
An exhausted queue excludes the target in this model; a cap is
reported as incomplete, never an exclusion.

The independent small audit agrees with the literal counter replay
and an unpruned predecessor search on 28,920 target points (24
authentic), using 63,782 versus 143,159 popped nodes. The same engine
closes 131 samples of the new residue ray with at most thirteen
nodes each. Several other mixed prepared targets still hit the
search cap. Next, try lifting their short forced initial portions
into residue classes before branching, rather than increasing that
cap blindly.

Recheck with Lean 4.36.0-rc2 and Node:
`bash bb6/recheck-f321-phase-one.sh`. The Lean theorems check the
all-time exclusions directly; they do not depend on either the
finite audit or the search cap.
