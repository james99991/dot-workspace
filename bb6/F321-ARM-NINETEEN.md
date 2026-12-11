# F321: exact backward tower for the 19 mod 24 arm

Machine `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`, group 88.
The result is in the exact F321 counter model with seed `(1,1)).
It is not a blank-tape halt or nonhalt verdict.

The [phase-two connector](F321-PHASE-TWO-CONNECTOR.md) sends the
prepared stopping family `H^(20892+32256i) F^3 H^9` to an earlier
target `(U+z,z)` with `(U-3)/2 <= z <= 3(U-3)/2` and
`z=13 or 19 mod 24`. Its stopping equation gives `U=17 mod 128`
for **every** i; Lean checks this stronger residue.

## The forced 19 arm

For `z=19+24t`, put `N=(U+31)/4+9t` and
`N=4^ell V` at maximal ell. The first inverse step must be
High: the target first counter is zero modulo four, so reverse
Far is impossible. The new state is
`(b,e)=(U+(3z+1)/2,(z-3)/2)` with `e>=8` even and
`b+2=4^(ell+1)V`. The next `k=ell+1` inverse steps are Far.
Authentic reach forces V odd and at least three. They lead to
the odd source `(V-2,w)` where

```text
w = U+2z+1-V-6k .
```

Since w=1 mod 4 is required, the first nonzero base-four digit
of N must be 1 for even ell and 3 for odd ell. If it passes,
the earlier point `(V+q,q)`, `q=(w-3)/2`, is unique.
Lean proves **equivalence** between target reachability and
reachability of that earlier point under the digit test, and
proves that a maximal decomposition with V small or even
cannot reach the target. Forward reconstruction is `H F^k H`
with all guards verified.

Since 9 is odd, at each digit depth there is one accepted residue
class of the current parameter, one class that recurses, and
two that are discarded. Over long parameter intervals, the
accepted fraction tends to `1/4 + 1/16 + ... = 1/3`, up to the
discard of V=1 and finite endpoint effects. In particular
`t=2 or 3 mod 4` and `t=8 or 12 mod 16` are already
impossible for U=17 mod 128. This fraction and these exclusions
are for the **19 arm**, not for the entire Middle interval.

## A partial cut on the 13 arm

For `z=13+24t`, positive t divisible by four rules out initial
reverse High. Two more forced High predecessors in that branch
would give an odd first counter but second counter 3 mod 4.
Lean checks that the original point in this subprogression is
reachable iff its exact Far predecessor is reachable. The
rest of this arm retains both possible predecessors. For the
stronger U=17 mod 128 and t=4 mod 16 subprogression, Lean rules
out the next reverse High as well: its even-second parent would
fail the odd-source test. Two inverse Far moves are then forced.

## Recheck

`bash bb6/recheck-f321-arm-nineteen.sh` with Lean 4.36.0-rc2 and Node.
The inverse engine's `phaseTwo:true` option now performs these
reductions over affine pieces. The 19-arm split scans valuation
depths, not single values of z. For the smallest prepared
component h=20,892, an interval arm with a 6,288-digit candidate
count becomes 10,444 affine bands, at most one per depth.
This is a new representation of the remaining ancestry, not its
exhaustion.

The independent audit checked every point of 102,115 synthetic
targets, reconstituted all 34,031 survivors, checked 2,401 small
backward search queries against the uncompressed engine, and
verified predicted earlier states against an exact finite
counter replay. In the broader U=1 mod 8 Middle interval it
checked 19 actual visits to the 19 arm. The stricter U=17 mod 128
slice had no such visit in that replay, and eight to the 13 arm.
These are finite observations; no strict slice is excluded by a
lack of observed visits.
