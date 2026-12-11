# F321: moving-modulus cuts for earlier reset ancestry

**Status: no blank-tape verdict.** These theorems cut branches of one prepared
halting family. They do not prove that the blank run reaches or avoids that
family, or that all possible halts belong to it.

Target: `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` (group 88).
Here H and F denote the High and Far branches of the exact counter map,
and a reset is an Equal or Middle branch. `CounterReach` means actual
reachability in the seeded counter system, not an arbitrary prepared tape.

## Application of the moving-modulus method

The [Cryptids Pomme proof](https://github.com/google-deepmind/cryptids/blob/main/BusyBeaver/BB6/Pomme/NonHalt.lean)
uses exponent-dependent divisibility. For F321, start with the phase-two
prepared terminal route H^h F^3 H^9 at h = 20892 + 32256j, and trace
back through the phase-one candidate with one Far and a final 12 Highs.
The quotient equation in this branch is 3U + 12289Y = 8·2^h + 60,
with the earlier first counter p given by p + h + 23 = U + 4096Y.

* `nineG12IndexCut`: integrality leaves j = 4456, 24219, 30454 or
  35269 modulo 49156. This is a necessary condition, not a witness.
* `nineG12EarlierDirectCut`: if the interval before the older Middle
  is H^n F^t from a genuine reset, t must be zero. Only the first two
  of those four index classes survive; 49 of 64 classes modulo 64
  are excluded on this route. The remaining 15 classes are necessary
  conditions, not sufficient conditions.
* `nineG12OlderOneFarTailCut`: if the older interval instead has one
  Far followed by another High block, its initial High depth i is either
  h−2 or h−1. For i=h−1 only reset phase 1 and final High length 3 or
  11 survive. For i=h−2 the determinant gives the stricter bound
  3g < h+36 on the final High length g (see the phase-specific third
  bounds in `F321G12DeterminantWindow.lean`).

In the lower-depth branch the ledger has the form

    12684804112 (3·2^g + 1) Z = D₀·2^h + 9513796623h + 38054412336g + 313965297372,

where D₀ is 25370689600 or 38055493712 according to the reset phase.
Reducing the right side modulo 3·2^g+1 replaces powers of 3·2^g
by (−1)^q. The proof combines this with bounds on the reduced residues,
including the gap near 2g=h, rather than choosing a fixed modulus or
extending the simulation. The remaining ranges and older paths with
multiple Far moves are not excluded.

## Extending the moving modulus to every quotient

`nineG12OlderMixedAllScale` combines the earlier route classification with
a uniform bound. Write h = qg + r with 0 ≤ r < g. For g > 0, the
reduced expression is

    D₀·2^r + (−3)^q W   modulo 3·2^g + 1.

With B = 3^q W, the ledger is impossible if
`D₀(B + D₀) + B < 3·2^g + 1`. For small 2^r the reduced expression
is smaller than the modulus in absolute value and cannot be zero modulo 3.
For large 2^r, divide D₀ by 3·2^(g−r); its nonzero remainder puts the
perturbed expression strictly between 0 and the modulus. These two cases
cover every r. Since W is linear in h and g, the necessary inequality
implies g = O(√h) on the lower-depth route (this asymptotic corollary
is derived on paper; Lean checks the exact inequality).

For scale, at j=4456 (h=143753628), the old one-third cut allowed
g through 47917887. The new inequality excludes g ≥ 15141 in phase 1
and g ≥ 15142 in phase 2. This is a restriction on one candidate route,
not a feasible blank-run witness. The independent integer audit checks
the threshold and both residue windows.

## Separate finite audit at fixed index

`node f321-g12-fixed-index.cjs 4456` checks both possible older High depths
for this single index, using the exact ledger rather than simulating the
machine. Among 15,141 parity-eligible positive tail lengths on the lower
route, only phase 1 with g=12 passes the moving-modulus test. It fails the
full ledger divisor (remainder 99448864238080). Neither higher-depth
length (3 or 11) passes its full ledger divisor. Lean checks the higher-depth coefficient in `nineG12OlderHighOneLedger`
and independently rules out both higher-depth cases at j=4456 in
`nineG12FixedHigher4456`. The finite lower-depth enumeration itself is
not a Lean theorem.

A separate all-index Lean result, `nineG12OlderLowTwoNoThree`, rules out
phase 2 with exactly three final High moves on the lower route. Its
reconstructed reset first counter is 6 modulo 16, giving an odd
2-adic valuation of the shifted first counter, impossible at an authentic
phase-two reset. The result is independent of the finite scan.
These checks do not exclude routes with multiple Far moves.

The four least representatives of the permitted index classes were audited
with `node f321-g12-fixed-index.cjs 4456 24219 30454 35269` (see
`f321-g12-fixed-index-checked.jsonl`). Across their 132,393 parity-eligible
lower-depth lengths, the only full-divisor survivors were phase 2, g=3 at
j=24219 and 35269. The all-index valuation theorem eliminates both.
The higher-depth full divisor eliminated both lengths at all four
representatives. Thus the positive-tail one-Far route is excluded at the
four representative points by the combined check, **not** at all lifts
of the four residue classes.

The [follow-up on two separated Far moves](F321-G12-TWO-FAR.md) treats
the next older ancestry shape with the two-length ledger and residue cuts.

## Reproduce

From this directory with Lean 4.36.0-rc2 and Node.js:

    bash recheck-f321-g12-older.sh

The checker regenerates the two generated Lean files, runs a separate
guard/affine audit and modular cycle audit, and checks all proof modules
from source in a fresh directory. Pass `--wide` to also audit a large
prepared witness. That witness is not on a certified blank run.
