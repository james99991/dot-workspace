# F321: a scale-dependent mass barrier for the older Far parent

**No blank-tape verdict.** Machine group 88:
`1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`.

The [preceding proof](F321-G12-TERMINAL-OLDER-MIDDLE.md) traced both
parents of the phase-one anchor in the higher G12 terminal-Far
route. This proof follows the **Far-to-one alternative** one more
interval back. The target of that older interval has physical
counters `(x,3x+1)`, not the Middle alternative. Let `V=x+2`,
`X=3V−2`, `T=V+X`, `P=2^h` and `h=20892+32256j`. These are
the exact joined ledgers, including the integer (not just modular)
determinant for the bank variable `Z`:

    12V + Z + 3h + 3 = 8P
    77986175680576 Z = 380545204736 P + 9513796623 h + 2597230037532
    B = Z + 3h + 9;           3T + B = 8P.

## Checked results

1. **Every index class:** Lean excludes a backwards origin with
   exactly two Far moves, even when the separated pair has no
   terminal High block. In that last case, the difference between
   the required shifted right counter and the quotient from the
   guarded ledger satisfies
   `4(X−Q)=40P−8197Z−24591h−639119>0`. It cannot equal zero as
   required by the zero-length block. The all-index theorem is
   `nineG12TerminalFarFromOlderFarNoTwoAnyIndex`.
2. **Arbitrary later blocks:** Define the mass increment
   `σ=#High+6·#Far` after the initial High block. For a history
   with at least two separate Far groups and `131072σ≤P`,
   the normalized first blocks must be
   `H^(h−1) F H^9`, from phase one. The bound is derived from the
   guarded leading block and two-group inequalities; it applies
   even if the remaining word is arbitrarily long subject to the
   stated mass inequality. It is not a finite list of cases.
3. **Mass barrier:** Every canonical history from a phase-one/two
   anchor into the older Far-to-one parent must satisfy
   **`33554432σ > 2^h`**, exclusive of its initial High block.
   For a single Far group, small mass limits it to at most two Far
   moves, which the exact cuts exclude. For multiple Far groups,
   step 2 forces the prefix. The first step in the second Far
   group then has mass `S` and shifted right counter `D` given by

       S + σ = T + 21
       D + 8P = 2049B + 6147σ + 12249.

   Under the small-mass assumption the exact determinant gives
   `S+2≤2D` and `4D+3≤3S`. These are the physical Middle guards:
   neither High nor Far can follow. The required Far-to-one
   endpoint is not a Middle, a contradiction. The complete
   canonical-word theorem is `nineG12OlderFarMassBarrier`.
   Since each counter move contributes at most six to `σ`, any
   survivor needs more than `2^h/201326592` counter-map moves
   after the initial High block. These are not literal tape steps.
4. **Separate Middle branch:** The surviving higher one-Far route
   with gap three forces an Equal parent. Lean strips its exact
   maximal Far tower. The old odd source has shifted second counter
   in `(2P,3P)` congruent to 2 mod 3; its only possible High-only
   phase power in that interval would be `5·2^(h−1)` congruent to
   1 mod 3. This excludes pure High at that older source, not a
   source involving further Far. See
   `terminalGapThreeOlderMiddleNoPureHigh`.

The [Skelet #26 proof](https://discuss.bbchallenge.org/t/skelet-26-and-15-do-not-halt-coq-proof/183)
motivates pulling a quantitative guard through the exceptional
reset. Unlike a replay horizon, the new cutoff is symbolic and
grows with the scale. The key **remaining** obligation is to
exclude large-mass histories from the real blank orbit, or to
deal with them directly. The large-mass history is not known to
exist, and the result does not cover every older Middle path.

The independent Node audit checks the affine determinant, slack
and the two-Far physical formula symbolically in `P,h,σ`. It also
checks that the first-gap inequalities alone still admit gap
nine, so that those inequalities without the Middle step would
not prove the barrier.

    node f321-g12-older-allwords-audit.cjs
    bash recheck-f321-g12-older.sh
