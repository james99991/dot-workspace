# F321: possible stopping coordinates are sparse even across all resets

This is an all-time necessary condition in the exact F321 counter
model, **not** a verdict. The seeds and machine connection are the same
as in [F321.md](F321.md). It works backward from the exact gate
`(a,d)=(d+1,d)`, not by running the machine for longer.

## An unbounded backward bound

For an authentic point with `d>2`, there can only be two incoming
branches. Reverse High requires odd d and gives
`(a+(d-3)/2+2,(d-3)/2)`. Reverse Far requires `a=2 mod 4`, `a>=6`
and gives `((a-6)/4,d+3*((a-6)/4))`. The two reset rules have outputs
`d=1` or `2`, and the seed is `(1,1)`. The Lean theorem
`inverseAboveReset` checks this directly against the transition map.

Starting on the gate, treat d as a free integer parameter. After any
fixed backward word, the surviving parameter values occupy at most
one residue class modulo `2^(#H + 2*#F)`. The reason is an odd-slope
invariant. Initially the two coordinate slopes are (1,1).
A reverse H picks one residue of the current parameter modulo 2
and changes odd slopes (u,v) to (2u+v,v). A reverse F picks one
residue modulo 4 and changes them to (u,4v+3u). Both preserve
odd slopes. The restriction `a>=6` can only shrink these classes.
Lean's `terminalWordOneResidue` verifies the residue claim for
an arbitrary word; `inverseScalePow` identifies its exact modulus.

For d in the dyadic band `[2^j,2^(j+1))`, choose binary budget
`r=j-3` for `j>=4`. Under a reverse H, d+3 is halved; a reverse F
never decreases d. Therefore before the first crossing of budget r,
d is still above 2. A reachable gate must have a backward word
that reaches r or r+1 bits (Lean: `inverseBudgetCovered`). Such words are compositions into
parts 1 and 2, of which there are O(phi^r), where phi is the golden
ratio. Each corresponding residue has at most eight representatives
in that band. Summing the dyadic counts proves

    #{d <= X : the blank counter trajectory ever reaches (d+1,d)}
        = O(X^(log_2 phi)) = O(X^0.69424...).

This bound also holds for the union of trajectories started at any
point with d <= 2. This stronger statement is the one that makes
the sparse residue constraint useful: it does not rely on the trivial
fact that a single deterministic initial state can hit at most one
halting configuration. Equivalently, almost every integer d is ruled
out as the location of a halt even with an arbitrary reset seed.
The counting argument is given above; it is not itself a Lean
formalization of asymptotic notation.

The same analysis provides a finite modular inverse sieve.
`node f321-gate-residue.cjs 18` rejects 258,428 of the 262,144
residue classes modulo 2^18 (98.58%), with a sufficient cutoff
`d >= 6*2^18`; no conclusion for the surviving classes. That
count is an independent executable calculation, not a Lean theorem.
Rejection means all reverse paths exhausted, not a budget timeout.

## Exact all-time exclusions, and inverse resets

- No authentic terminal d is even.
- No terminal `d=1 mod 8` with `d>17` is authentic. Reverse F
  forces an even d with odd a. The reverse H branch forces a second H
  and also arrives at an even d with odd a. Neither is possible above
  the two reset values because the only predecessor would be Far.
- If both coordinates are even and `d>2`, the full valuation of
  `a+2` at 2 must be even. Pulling that back through the forced
  inverse H excludes the terminal class `d=2e+3` for even `e>2`
  with odd 2-adic valuation of `3e+8`. A separate theorem pulls
  the same rule through the Equal-only reset anchors. These
  arguments apply at any binary scale.

The inverse reset enumerator represents the unknown predecessor d
of Middle by one or two integer progressions respecting parity and
the authentic invariant `d mod 3 != 0`. It clips each progression
with exact guards at each reverse step. The Even/Far chain may be
stripped in one jump: with shifted coordinate `A=a+2`, k reverse
Far moves give `A'=A/4^k` and `d'=d+A-A'-6k`, provided all
intermediate divisibilities and `A'>=2` hold. The self-test matches
forward replay on 1,997 small target anchors and all 440 reset edges.
One prepared terminal anchor, `(8388582,1)`, has no previous reset
or seed in the exact reverse graph. Other anchors do have predecessors:
`(118,1)` has `(84,1)` via HHHHM. Such concrete exclusions do not
establish anything about the authentic trajectory beyond the general
reduction.

Recheck with Lean 4.36.0-rc2: compile `F321.lean`,
`F321EvenValuation.lean`, and `F321InverseSlope.lean` in order
with the output directory on LEAN_PATH, then inspect the axiom audit.
Run `node f321-backward-reset.cjs` and
`node f321-gate-residue.cjs 18` for the independent sweeps.
The remaining question is whether the actual reset ancestry ever
enters one of the surviving sparse classes.
