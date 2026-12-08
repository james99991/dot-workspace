# H452: from the first F-four bank through the first A-long bank

`H452FourEvenNormalizeFToA.lean.inc` adds two conditional transfer theorems
checked against the actual stack-step semantics by the pinned literal bridge.

After the first paid F-four bank, the left tape starts with O1 W4 before an
arbitrary suffix. The right tape starts with Z1 O1 and has seven even W widths
(a,b,c,12,d,e,f), separated by O2. Even widths at least (2,4,8,50,190,2)
for (a,b,c,d,e,f) suffice for the exact connector. It uses 104 single
macro transitions plus five paid tall B cores at rail depths 4,4,3,3,2
for an exact total of 11,817 macro transitions. The right output is
(d−40,e−164,f+656); the left output adds the explicitly stated stencil
before the same arbitrary suffix. Widths here are physical, one greater than
the stored Lean value.

If d=6j+46 for j≥1, c≥2j+6, and e≥24j+166, another 1,728j macro
transitions end with first right width W6, right packet
(6,e−164−24j,f+656+96j), and left fuel c−4−2j. The first right width
prevents an additional A-long repeat. That is not machine halting.

The large prepared normalization fixtures for later buried events 2 and 12
both satisfy the W6 branch arithmetic. Each fixed connector was also replayed
one macro at a time in the BigInt model at those actual-size widths; the
result matches the corresponding counted-model checkpoints. This does not
prove the needed entrance ancestry or a full return to the normalized
family from blank.

From that W6 exit, if the surviving second width is at least 16, an exact
572-macro connector reaches the two-rail F-four frame. It has left fuel W3
and pays just one 432-macro repeat. The composed Lean theorem covers both
connectors, the whole first A-long bank, and the entire second F-four bank.
`h452-normalization-first-banks.cjs` replays the finite check on a saved
non-geometric pre-donor JSON, including literal replay of both connectors
and the 432-macro repeat.

In the two checked geometries the shared control width is
d = 39040273408·4^349 − 11132928. It traces to the middle rail out of
bootstrap, not a recently introduced strip deposit. The Lean arithmetic
lemmas certify the debit and W6 congruence given that ancestry, and that
c,e ≥ 2^784 are ample companion bounds. Proving the bootstrap ancestry
and companion bounds for the whole incoming family is still required.

## Later long sweeps

Two additional conditional transformations cover much of the later
normalization:

* A literal 11-macro move transfers one left pair to the right, with an
  exact induced sweep for any length. Both large fixtures take 345
  repeats beginning at counted index 30,157.
* A tall core plus 18 literal macros, then a short core plus 13 literal
  macros, gives one repeat of the large geometrically growing transfer.
  The clock telescopes exactly; for k repeats starting with r right
  widths, t+k+18·4^r=18·4^(r+k). The required guards are explicit in
  the theorem. The replay in h452-normalization-late-sweeps.cjs
  independently checks the exact tape and clocks at every repeat.
  Event 2 has blocks of 26, 388, and 389 repeats; event 12 has 783,
  1,145, and 1,146 in the corresponding phases.

These are not a full normalized return certificate. The connectors,
all-time budget ancestry, and coverage of exceptional returns remain open.

For the tall/short sweep, a single initial reserve on old widths and
explicit bounds on each deposited width suffice for all its intermediate
guards. The final right packet is the aged deposits in reverse order,
followed by the old geometrically debited packet. The shared top connector
then takes exactly 270·4^r+14 macros for r right widths and leads into the
seven-macro-per-width reversal. The joined guarded theorem checks the
whole sweep and reversal, including the terminal W2 left cell.

The first two empty-right turns use the common 331-macro restart. The
third, with second left width W2, uses the 183-macro exit to the
normalized donor. The finite replay now checks each of the three whole
rounds, producing donor widths 2^786 and 2^2300 in the respective
prepared geometries. This is not a demonstration that the entry guards
hold in every authentic run or that all later exceptional rounds return.

## Middle bank connectors

`renewal/normalize-upper-banks.inc` contains seven locally Lean-checked
lemmas covering the F-five, F-three, and second A-long banks and the
four links between them. The fixed transfers at counted positions
29604→29789, 29790→29846, 29847→29998, and 29999→30157 take exactly
27,213, 24,188, 5,483, and 2,864 macro transitions, respectively.
The stopping residue of the F-five repeat is W24, F-three exhausts
its marked left fuel, and the second A-long loop leaves W4. None of
these is a machine halt.

To replay the finite affine checks, run h452-normalization-upper-banks.cjs
with one or more complete pre-donor JSON files. To reproduce the proof
check, append the include inside namespace BB6.H452 in the same Lean
translation unit as the canonical macro/core, F-four, A-long, and
normalization sweep lemmas. This include is not yet a prerequisite of
the original pinned CI. The link after the 345-cell literal sweep and
entry guard ancestry still need certification.

The separate h452-normalization-closed-rounds.cjs checker computes the
three late rounds as direct transformations of width vectors. It does
not call the machine stepper after the first late-round entrance.
Compared against a separately saved counted donor, it matches every
output rail and the exact macro clock for input scales 2^784, 2^2298,
2^3490, and 2^4682. The corresponding normalized sizes are 2^786,
2^2300, 2^3492, and 2^4684. This numerical agreement on four inputs
does not establish the guards for the infinite family.

The large fixed bridge following the 11-macro sweep now has a local
Lean proof too: 275 counted calls, 13 paid cores, and an exact clock
of 13,837,314,384·4^r+57 for r protected right words. One initial
protected-tail budget of 3,074,958,752 suffices; the other guards are
the explicit leading widths. h452-normalization-gap.cjs recreates
the checked source (run with --emit for the 14 literal blocks, then
with --join for the weighted core composition) from its stated
symbolic prototype, not a saved live trace. These files are locally
checked, not yet added to the original pinned workflow.

The four large repeat counts in the upper banks also reduce to
direct arithmetic from the first-F exit rails (a,b,c,12,d,e,f):
j1=(d−46)/6, j5=(b−48)/24, j3=(a−12−6j5)/2,
and j2=(c−200−2j1−96j5−6j3)/6. These are branch formulas
under exact divisibility and companion bounds, not hypotheses
established for all incoming tapes. The second-cut arithmetic further
shows that an old rail 4D+1, on paying 4(D−76250534·4^353), leaves the
scale-independent middle bootstrap width 1220008544·4^352+1.

## Provenance of the controlling width

The same tall/short sweep occurs earlier, between the first peel and
the second buried cut. Under its explicit guards the new composition
identifies the three right widths at the end of the marked prefix:
stored widths (D−C+1, 4D+1, 48D+1), where D=4^(k+1), C=76250534·4^353,
and k is the number of tall/short repeats. The oldest two inherited
widths start at 16D−3 and 17. First the regular sweep pays 4(4^k−1),
then the 68-call top connector pays another weighted 44. That fixes
the middle bootstrap width after the marked descent. The strengthened
zero-band theorem tracks it through the 351 deposits and identifies
the original penultimate survivor as 1220008542·4^352−1.

The closed second-cut replay independently matches the entire tape
and macro clock on both available peel-end fixtures. These reductions
still need the authentic entrance and sufficient reserve, not just
a prepared configuration with the stated widths.

## Affine ancestry and the remaining closure test

The mixed-band ledger preserves the full surviving deposited prefix and
tracks the exact penultimate reserve from the second cut through the
mixed band. Reversing the paid packet makes the first pre-donor left
width `228751602*4^353-3` in stored coordinates. The reset-seven
statement exposes the complete first-cut packet, rather than hiding
the important inherited tail in an existential.

For the next upper-bank arithmetic, let `N` be the original buried
D2 scale. With the stated older-rail ancestry and recorded debits, the
first three physical upper widths simplify to `8N-43804`,
`24N-208752`, and `224N-1577056`. The bound package checks the
upper-bank inequalities from these three widths, the fixed controller
and explicit bounds on the remaining banks. It does not derive those
remaining banks from the authentic trajectory. The exact final-rail
formula cancels the three later repeat counts, making sufficiently
large fourth-rail ancestry at the first peel imply the terminal
headroom needed by the third late round. The exact return clock,
including both exceptional restarts, is
`6048*4^q-18*4^r+19*r+18*k+354`, with `q=r+k`, under the
respective guarded round hypotheses.

No blank-tape halt or nonhalt verdict follows from these conditional
statements. In particular, the first peel's stronger left reserve,
the remaining initial upper-bank bounds, and coverage of the repeated
exception calendar still need to be established from the original tape.

## Exact entrance tests for the second cut

The regular 33-call repeat ledger now carries an explicit end reserve.
Choosing 188 for the whole right vector gives exactly 752 on its tail,
which pays for the last 33 calls and the 68-call connector. The
initial two-word budget follows from the first inherited width; all
remaining repeat payments are a single left-tape condition. The
terminal left coordinates and the right head depend only on the last
five input words: stored coordinates `(v,w,x,y,0)` give
`(a,b,c,d,p)=(w-2,x-1,y-1,0,v-8)` on exit. This reduces the five
shape checks to four explicit lower bounds and the final W2. Two
separately replayed bare-peel tapes have a minimum repeat slope of
255, exceeding the sufficient 192. That is finite evidence for the
ledger, not an induction over the authentic trajectory.

The sharper first peel's downstream bill reduces to
`32*4^(j+13)-76250534`. The two raw deposited packets respectively
need geometric budgets 128 and `48*4^(j+13)` to pay the restart and
retain the later reserves. The inherited terminal pair supplies the
first peel's pivot exactly. This factors those guard calculations
out of the machine proof; establishing the raw packet bounds on
every authentic recurrence remains a separate requirement.

The calibrated peel head now feeds the literal restart and second cut
directly in Lean. The only remaining entrance premises for that
conditional path are the left payment ledger and the terminal lower
bounds. The audit `h452-normalization-guard-audit.cjs` takes the
repository's bb6 directory and JSONL ledgers from the depletion
calendar; it replays the selected D2 rows to the bare first peel and
checks the seven predicted widths and every payment. Runs on rows
2, 12, 21, and 30 all show the same minimum slope, 255. This is
finite counted evidence; the repo does not claim a blank-tape verdict.

The guarded reset-seven path now retains both the exact first-peel
configuration and the identities of all seven of its leading words.
The older terminal suffix and sealed-debit parity also survive the
formal composition. The next open step is to derive the terminal
payment reserve and final small-word bounds uniformly from the
reachable renewal input, not to check another sampled tape.
