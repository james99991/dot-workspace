# H452: exact cap checks for parameterized F-four jumps

Use an affine slack (width minus floor) for each rail. To certify a proposed repetition count on an interval, check that every rail can pay at both endpoints. To certify **maximality**, give a limiting rail that cannot pay the next repetition at either endpoint. Piecewise intervals may use different limiting rails. Matching the maximal count at the two endpoints **without a witness** is not sufficient.

Pinned Lean 4.36.0-rc2 verified `affineExactCapOn`, `normalizedPayable` and `opposedCaps` with standard axioms only. `fFourRightCaps_exact` identifies the same normalized right-side budgets in H452's existing `ClockBudget`. `fFourRepeatWithCaps` then invokes the actual machine theorem, under the explicit entry tape, left fuel and parity hypotheses.

## Real two-rail example

The counted replay of E0P6 has an F-four frame at counted call 37,328 whose right token positions 1636 and 1640 both have cap 556. Perturb just these two widths by plus and minus their own per-loop price times the same integer x. The prepared family has exact normalized cap **556 − |x|** for -556 ≤ x ≤ 556. For example, the values at x = -2 and x = 2 are both 554, but the center value is 556. The counted skip reproduced all five values for -2 through 2, and the Lean arithmetic fixture checks maximality over the entire interval, two raw quotient calculations, and all 819 other numeric caps. The actual machine fixture goes further than the normalized arithmetic: Lean verifies `h452RealF4Cap` on all 821 stored right widths, checks that the nominal point reproduces the four original tail widths, and checks `h452RealF4Jump`: for every parameter, **if** H452 is at the corresponding F-four entry configuration, it takes that many complete periods without reaching E/O3 during the jump. The unchanged right prefix is checked at the peak count. Only the two designated rails vary; the middle and final widths remain fixed. The same full-list theorem checks the post-jump tape and clock through the existing machine semantics. Both the actual cap and machine jump use only `propext` and `Quot.sound`. This is a prepared one-frame family, not a proof of the next return or of blank-tape ancestry.

## What happens at the next guard

The exact machine jump exposes the right-side sweep, and Lean checks its one-literal-step connector into a tall B frame. The first marked rail is the right stored word at zero-based index 817. Lean proves that its post-sweep width cannot pay the next tall B price if x ≤ 0 and can if x > 0. The output-coordinate theorem identifies the actual width in the F-four sweep; this is not just a fit to five samples.

The full classification is now checked too. In the nonnegative tape parameter z = x + 556, `h452RealF4NextBGuard` proves that **every** right rail can pay the tall B sweep exactly when z > 556. `h452RealF4PositiveCore` links the F-four loop, literal connector, and complete tall B core on that side, with the exact clock and both sweep outputs. The original fixture is z = 556, on the **unpaid** side. This proof does not cover that alternate route, prove blank ancestry, or establish a halt/nonhalt verdict. The two new theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

The reusable `h452ClockBudgetSweepIffAdd` theorem checks both directions: given a paid even sweep, the residual tape can pay a further budget iff the input could pay their sum. The paid-first hypothesis is necessary because truncated subtraction must not hide an unpaid rail.

## The unpaid nominal case

Lean checks that a prepared even refill crosses the nominal next budget exactly at **3,864 width units**, all in stored rail 817. The second rail still caps the F-four loop at 556; the exact-threshold refill then allows the tall B jump and leaves literal W2 on the marked rail. This is a perturbation experiment with kernel-checked transitions, not a way of changing the original machine. At its actual width, that rail can afford (4^{817}-966) of the (4^{817}) would-be local visits. The corresponding zero-based quaternary address has 812 leading 3s followed by 00322.

`h452TallEnterFourth` checks the machine entry to the fourth child given the exact budget of **only three** successful child calls. It does not demand that the fourth one pay. The 812-entry chain is now **kernel-linked** in 26 exact batches. The final five child choices 0,0,3,2,2 are exact kernel checks, too. The nominal F-four fixture connects all the way to the unpaid local W2 and then through seven literal moves into the next B configuration. The theorem `h452NominalF4PastUnpaidW2` uses only `propext` and `Quot.sound`. This is a finite conditional machine path from the prepared nominal entry, not a proof of its eventual recovery or of a blank-tape halt/nonhalt verdict.

The same nominal prepared path is now checked further in `h452NominalF4FirstRecoveredCore`: two literal seven-step bridges from the unpaid W2, followed by the first **269-step recovered tall core**. It reaches the exact next B tape at W2-entry time plus **283 macro steps**. This concludes that local recovery segment, not the whole repair. Lean again reports only `propext` and `Quot.sound`.

For any successful fourth-child chain, Lean also proves the closed elapsed clock and closed right sweep after dropping the retired rails (`h452TallFourthCheckedClock`, `h452TallFourthCheckedRight`). These give the exact endpoint of a success, not a newly proved necessary-and-sufficient arithmetic test for its guards. The existing budget checks are retained.

Run the full prepared certificate after generating `p6.json`:

```sh
bash verify-nominal.sh "$(command -v lean)" /path/to/proof p6.json /path/to/new-work
```

The nominal verifier compiles batches sequentially for bounded memory, audits every exact sub-proof, and links them without changing the table. The monolithic 812-step decision proof was killed by memory pressure locally; use the bounded batches.

## Reproduce

Use the proposal archive in [through1600](../through1600/README.md), containing `E0P6.jsonl`, and the repository's `bb6/h452-frontier-big.cjs` and `bb6/h452-fast-counted.cjs`. For the last two lines, `proof` must hold the imported `H452LateBase.olean` and its dependencies from the same pinned ancestry.

```sh
cd bb6/affine-cap
node probe.cjs .. /path/to/proposal/E0P6.jsonl > p6.json
python3 emit-fixture.py p6.json > H452AffineCapFixture.lean
lean -j1 -o H452AffineCap.olean H452AffineCap.lean
LEAN_PATH="$PWD" lean -j1 H452AffineCapFixture.lean
python3 emit-machine-fixture.py p6.json > H452AffineMachineFixture.lean
LEAN_PATH="/path/to/proof" lean -j1 -o H452AffineClockBudget.olean H452AffineClockBudget.lean
LEAN_PATH="$PWD:/path/to/proof" lean -j1 -s 131072 H452AffineMachineFixture.lean
python3 emit-tall-probe.py p6.json 8 > H452TallCutProbe.lean
LEAN_PATH="$PWD:/path/to/proof" lean -j1 -o H452TallCut.olean H452TallCut.lean
LEAN_PATH="$PWD:/path/to/proof" lean -j1 -s 131072 H452TallCutProbe.lean
```

## Single-pass checker and exact endpoint

Lean proves that, for a positive number of fourth-child entries, the recursive checker succeeds **iff** the closed budget test passes. The retired prefix is checked at geometrically increasing debit, and the surviving suffix is checked once at its exact total debit. If it passes, the clock is the closed geometric sum, the right widths follow one sweep, and a single fold constructs the exact left spine. The machine theorem then composes the checked entries without evaluating the original repeated list-walking checker on the concrete widths.

The nominal fixture passes at **812** fourth-child entries and fails at **813**. The kernel checks that the closed endpoint equals the same stored tape and clock as the batched certificate, and links the subsequent five child choices and first recovered tall core. The shortcut does not claim the machine halts at a guard failure.

```sh
bash verify-nominal-closed.sh "$(command -v lean)" /path/to/proof p6.json /path/to/new-work
```

This recipe does not build the 26 descent batches. It checks the closed proof, an exact literal endpoint comparison, and the same downstream recovery theorem, with the standard-axiom audit.

## Competing rails and all four child digits

`H452TallCutMixed.lean` checks all four child-entry stencils, with one machine soundness theorem. For a checked mixed-child prefix, Lean verifies the exact right sweep at four times the base-four address, and the exact clock with the per-digit offsets. There is no assumption that the first limiting rail remains decisive.

`H452TallMixedWeighted.lean` proves that every successful odd-width prefix really prepaid its surviving rails. At a live nonfinal head reached by such a prefix, the exact next affordable digit is bounded by the single common-denominator minimum of the surviving capacities. Subtracting a genuinely prepaid common amount preserves both the weighted order and ties. If a rail has consumed exactly all of its four-unit capacity, its odd residual is exactly stored 1 or 3. A generic seven-literal-step machine bridge checks the exit for either small head.

The Lean fixtures cover a tied weighted minimum that reaches the shallower W4 by child 1, and a competing deeper rail that instead reaches W2 by children 0,2. In the actual nominal fixture, the JavaScript predictor selects the previously verified 817-child path. `node first-unpaid-rail.cjs p6.json` compares the whole-path minimum against an independently implemented greedy budget calculation on 24,000 deterministic cases. The arbitrary-depth winner and tie-break theorem is now checked as described below.

`H452TallMixedWinner.lean` checks the earliest-index selector itself: its chosen score is present, all scores are at least as large, and every earlier score is strictly larger. It also checks that a paid step removes the retired head and translates every remaining weighted score by a single common amount, preserving the chosen index and ties. When right widths are odd and the tail is nonempty, even child zero is unavailable exactly at a literal W2 or W4 head.

`H452TallMixedFullPath.lean` proves the arbitrary-depth failure branch. With an odd right stack, if the earliest minimum score is below the common denominator, `h452TallFirstUnpaidFullPath` reads that score from the most significant place down to the winning rail. It verifies that every selected digit is the largest affordable one, and that the endpoint has literal W2 or W4 with a nonempty odd remaining right stack. `h452TallFirstUnpaidPastSeven` links the resulting exact path to the seven literal macro transitions onto the next B tape, retaining the whole left and right suffix. Both passed pinned Lean with only standard axioms. The theorem is conditional on the initial tall-cut configuration and certifies a local continuation, not a blank-tape verdict or an all-time recovery invariant.

The complementary paid branch and `h452TallChoosePathExact` now cover every tall-cut input with an initially odd stack: either every fourth child is paid and the final right rail is reached, or the earliest weighted minimum determines an exact greedy path to a live W2/W4. The 817-digit nominal comparison, earliest tie, deeper winner, immediately unpaid head, and fully paid cases reduce in the kernel without axioms. Under a further eight-unit right guard, both first recovery cores and the intervening literal turn are verified for either thin width; the next literal turn takes 18 macro steps for W2 and 25 for W4 and ends at two different tapes. These turn proofs do not assume the next core can be paid. No unbounded blank-run invariant is claimed.

A third recovered core now passes for either thin branch under explicit guards. The W2 turn adds a right rail: the original continuation must fund 24 units, and the next stored width must be at least seven. The W4 turn preserves the right rail count: 12 units and next width at least five suffice. `H452TallRecoveryFromSource.lean` rewrites those checks directly on the original right tape at the selected address, before performing the descent. It also proves that the original winning rail modulo four distinguishes W2 from W4. The unrefilled nominal prepared W2 fixture pays all three cores and reaches the exact next B tape **1,710 macro steps** after the unpaid entry; it is not asserted reachable from blank by this fixture.
