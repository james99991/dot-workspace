# H452: from later D2 to the marked second cut

Target: `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`.

`bH452LaterD2ThroughVirtualSecondCutOfHalfCounts` connects this
machine's guarded later D2 frame to its marked second cut. Its
premises are on the D2 input itself: the exact marked residue,
two geometrically bounded packets of old half-counts, the calibrated
head, and the final two anchor bounds. No separate readiness or
reserve assumptions are made at the first peel or at the second cut.

The proof goes through reset seven, the complete first peel, the
regular tall/short shifts, and the top connector. It gives the actual
machine configuration at the cut and a budget on a *virtual* copy of
the right packet. That copy raises only the marked rail. The proof
does not execute the machine on the raised copy.

`build.py` checks the proof using Lean 4.36.0-rc2 and the
[checked macro base from the blank-648 certificate](https://github.com/james99991/dot-workspace/actions/runs/48035494535).
It checks the reported axioms. The few copied private helper proofs
make the existing D2-low and normalization modules importable
without changing their mathematical definitions. To reproduce, unzip
the `h452-checked-blank648` artifact into a directory, then run
`python3 bb6/later-virtual-cut/build.py <directory>` with the stated
Lean release on PATH.

This is conditional. The separate [counted half-count audit](../h452-d2-half-count-guards.cjs)
checks five observed later depletion packets. It does not prove that
every reachable D2 frame satisfies these premises, or that all the
other exceptional families are safe. There is no blank-tape verdict.

## Ordinary returns at the actual width debit

The same build checks `dTwoOrdinaryWidthsWeak` and
`dTwoCheckedOrdinaryRunWeak_sound`. For donors with at least nine
nonterminal inherited widths, an ordinary return needs each such
width to cover only its debit plus two cells. In physical coordinates
that is `56 * 4^k + 2` at depth `k` from the last nonterminal width,
instead of `76 * 4^k + 2`. This is a simultaneous bound on all inherited
widths, not an allowance for one thin width at a time. The head guard,
exact return time, and output configuration are unchanged.
The proof weakens the first right-rail requirement in sweep six when
a second rail is present, and weakens the restart budget in sweep
seven. A failed check is not a halt: it means the ordinary theorem
is inapplicable and the exception needs a separate proof.

## Through the fixed mixed band

`bH452LaterD2ThroughMixedBandOfHalfCounts` uses the same D2 input
hypotheses and continues past the second cut through the fixed mixed
band. It identifies the remaining 351-word right prefix and the exact
following control width, and preserves the left-stack ledger. There
are no extra cut or mixed-band conditions. The conditional statement
does not yet prove the subsequent return to D2, or that the blank run
always meets these input hypotheses.

## Through the closing rotation, with two extra cells

`bH452PostPeelCutToPreDonorExactWithUniformMargin` completes the
descent, zero band, mixed band and closing rotation, reaching the
pre-donor configuration with both its exact right scale and its exact
fixed left control width. Its extra guard is uniform: each pre-mark
rail must cover the existing slope-four debit plus two cells beyond
the previous minimum. It does not demand that old widths grow by a
larger geometric factor. The marked rail and fixed terminal rails
are unchanged. The starting left width also must be even and
positive in the indicated coordinates.

`h452MixedCutUniformFromRaw` traces this uniform margin back to an
arithmetic ledger of the words written in the preceding normalization.
Proving that the reachable D2 inputs supply that stronger ledger, and
proving the rest of the return, remain separate obligations.

`bH452CalibratedTerminalThroughPreDonorUniform` moves the input
back to the calibrated terminal tape from the **first** peel.
It derives the second-cut margin before taking the exact marked
descent and closing rotation. The extra premise at the first peel
is two cells of uniform slack above the existing debit on each
nonterminal width. Proving that premise from the original D2
frame and composing the subsequent restart remain open.

## From canonical D2 to the next pre-donor

`bH452LaterD2ThroughPreDonorOfHalfCounts` links the whole segment.
The extra reserve is expressed on the **D2 input**, not as a
first-peel hypothesis. Compared with the second-cut theorem, it
requires one extra half-count in each width of the newer packet and
raises the lower anchor from 6 to 7. The bounds on the older packet,
head, and marked residue are unchanged. Physical widths and clock
routines keep their original interpretation.

The inherited part of the terminal tape already had enough margin.
The proof carries two spare cells on the newly deposited prefix through
the ordinary short chain, without requiring the same geometric boost
on the entire packet. `audit-pre-donor-guards.cjs` checks the resulting
input conditions on supplied counted-model ledgers. This proof ends
at the pre-donor, not at a renewed D2 boundary, and does not establish
blank-tape coverage or a verdict.

## Through the first 366 normalization pairs

`bH452LaterD2ThroughStripOfHalfCounts` links the same D2 input to the
exact output of the first 366 normalization pairs. The theorem uses a
stronger, uniform reserve in the newer packet, not a higher geometric
rate throughout the tape: each newer half-count must be at least
`96 * 4^i + 16777217`; the two anchor half-counts are at least
`16777240` and `8`. The old width, marked residue and head bounds
are unchanged. The proof derives the old packet's independent
geometric reserve from its exact retained-width transport and the
unused part of its pre-existing budget.

A counted-model audit accepts these bounds on the four later tested
marker families and not on the earliest tested one. The new theorem
does not assert that every D2 boundary on the blank run meets these
guards. It ends inside normalization, before the next D2 boundary.

### Marked word and the next short exit

The guarded D2 theorem now carries an exact word through the calibrated
peel, second cut, zero band, redistributor, and 366 normalization pairs.
`h452LaterStripGoalWithMarkedWord` puts width
`170784408 * 4^347 - 25` at right index 360 of the actual macro state.
Removing four spent words, applying the short sweep, and adding the two
new words gives the marked startup width `2340267520 * 4^344 - 25` at
protected index 344 (`h452StartupMarkedRailOfStrip`).

`bH452PreDonorThrough366AndThin` checks the next short core and its
27-macro exit from a pre-donor whose deposit inequalities pay an
additional two units of scalar right budget. The lemma also requires
the four leading right widths and the two left controls to meet the
stated bounds. This conditional exit is separate from the D2 theorem:
the stronger budget and subsequent startup health are not yet derived
from every authentic blank-tape repair. No halt/nonhalt verdict follows.

### From D2 through the short exit

`bH452LaterD2ThroughThinOfHalfCounts` now derives the short core's
budget and the required leading controls from a stronger canonical
D2 entry. The newer packet must have at least
`96 * 4^i + 33,554,433` half-counts at depth `i`; the two retained
anchors must be at least `33,554,456` and `10`. The older packet
bound is unchanged. The theorem reaches the post-short startup
state, with 366 right widths and the exact marked width at
protected index 344. These are sufficient local entry bounds, not
a proof that the blank-tape run always meets them.

`node audit-strip-guards.cjs --through-thin projected-ledger.jsonl`
checks those stronger entry bounds on available counted-model
fixtures. The audit is finite, not a proof of future coverage.

### The first 344 startup payments

`bH452LaterD2ThroughThinBroadOfHalfCounts` traces the same actual
states and also proves that the first 344 words of the protected
startup packet pay their next sweep. The extra premise is only
three more half-counts on each older input word and on the older
head `y`, not a new geometric factor. Two exact debit formulas
cancel on these words; `h452MixedRightAffineFromSecondCut` and
`h452PostThinStartupHealthTest` spell out the two sides.

The exact marked index 344 survives unchanged. Completing this
startup still requires the other six nonterminal protected words
and the 19 leading control words. This is a conditional
trajectory theorem, not an all-time or blank-tape verdict.

### The complete protected startup packet

`bH452LaterD2ThroughThinProtectedOfHalfCounts` checks the same D2
repair through the short exit and proves the startup guard for
the entire 352-word protected packet: 344 initial payments, the
exact marked deficit at index 344, six final payments, and the
last word's parity. The marker is replaced by its virtual healthy
value only in the guard, never in the simulated machine state.

The protected packet is ready under the same conditional D2
entry bounds as the first-344 result. The next join still needs
the sizes of the 19 leading control words. This does not resolve
blank-tape halting or prove that the D2 entry bounds persist.

### Startup through its first completed marked descent

`bH452AfterStripThroughF4WithLeadingBounds` checks the combined
normalization, short exit, startup, and marked descent to the
first F4 boundary from the pre-donor. In addition to the protected
word payments, it requires the 19 pre-donor coordinates
`U[348..366]` to be at least `4,294,967,296`. The bound gives
all left and right control widths of the startup. These are
sufficient, not necessary, and the theorem does not show that
every H452 D2 arrival pays them. The generator is rechecked in
nine separate Lean modules.

### The 19 leading bounds at the calibrated peel

`bH452CalibratedTerminalThroughF4OfLocalMargin` no longer treats
the pre-donor's 19 leading widths as independent assumptions.
It derives them from a width margin on the calibrated peel
coordinates `j−2` through `j+16`. The debit from the calibrated peel
to the second cut is exact there. In the second-cut arithmetic,
the stronger reserve is needed on these 19 positions only, not
on the entire packet or on the exact marked deficit.

Three counted-model fixtures (rows 21, 30 and 39) meet the
second-cut form of this guard on every position; the fixture
audit is not a blank-tape proof. The preceding D2 transformation
must still imply that local margin and the all-time entry bounds.

### Quarter credits now pay the F4 window from D2

`bH452LaterD2ThroughF4FromPhysicalQuarters` starts at the
original canonical D2 macro state, not the calibrated peel.
It derives all 19 additional F4 payments from the same
scale-relative separation: 13 quarters on older words, 15
quarters on newer words at physical depth at least 15.
Only depths 4 through 14 and the two anchors use the separate
absolute bottom-width tests. The marked identity and initial
head requirements remain explicit. The theorem covers
`j≥17` (physical width count at least 381).

The proof uses the fixed-floor debit bounds, the high/short
vector identities including the first two written words,
and both old borrowed-word identities. It pays the last
fixed rail without relying on the favorable two-cell
correction. `audit-quarter-guards.cjs` confirms the new
conditions on three existing counted-model fixtures.
The next proof obligation is to show that the authentic
trajectory preserves these quarter credits and the fixed
bottom checks. This is not a blank-tape halt/nonhalt verdict.

## Through both F-four banks and the intervening A-long bank

`H452F4PhysicalBank.lean` proves
`bH452LaterD2ThroughSecondBankFromPhysicalQuarters` from the same
canonical D2 input, two quarter-credit families, and 13 bottom checks
as the preceding F4 entrance theorem. It does not impose a new guard
on the F4 bank. The tape alignment is in stored coordinates (physical
W width is stored count plus one).

The exact head and surviving seven-word tail are carried through the
marked startup. At the first F-four entrance, the first four right
widths are `8192N−209, 24576N−34369, 229376N−879521, 2790155` for
`N=4^(j+360)`. The first four lose respectively
`43596,174384,697536,2790144` in 7266 F-four loops. In particular,
the fourth becomes stored W11 (physical W12), and the first three
become stored `8192N−43805,24576N−208753,229376N−1577057`.
The physical fifth width on that exit is
`39040273408·4^349−11132928`, which fixes the exact number of
A-long repeats and its W6 exit. The checked composition includes both
bridges and the last 432-macro F-four repeat.

This is still a guarded local theorem. It neither assumes nor proves that
blank tape reaches the guarded input for every exceptional repair, nor
that the remaining upper banks and three late rounds return with the
required guards. Separately, the finite blank-tape proof
`blankH452Through1644` passed [all shards and the final link](https://github.com/james99991/dot-workspace/actions/runs/48142601615/job/147795911159);
it certifies a run longer than 10^498 macro transitions, not an
infinite run.

## Through the upper banks and the 345-row sweep

`H452NextUpperPhysical.lean` checks the same guarded D2 attempt
through the F-five, F-three, and second A-long repeats and all four
literal bridges, with the additional ordinary-head budget
`1045N/8 ≤ 3w₀+775823`. Here `N=1024·4^(j+360)` and
`w₀=1216·4^(j+360)+2x−1` is the physical D2 head width.
The three repeat counts are `N−8700`, `N+4192`, and
`(61N−383604−J)/3`, where `J` is the first A-long count.
Together with the fixed bridges that is exactly
`64512N−576J−454189980` macro transitions from the second F-four
exit. Exact ancestry of the sixth right width gives the remaining
right payer without an additional tape-width assumption.

`H452NextUpperSweep.lean` certifies the next 345 rows in another
3795 macro transitions: the left packet is not a shape premise but
is recovered from the original tall-descent deposits. The resulting
right packet is explicit via the certified fold; the next 275-call
bridge and its geometric budget are not yet composed. The lemma
`h452GapRetiredRailCredit` verifies an arithmetic pullback for the
inherited portion of that budget, not the bridge input itself.
Run `node bb6/later-virtual-cut/replay-upper-eleven.cjs` from the
repository root to independently check the affine bank calculation on
12 prepared frames. Neither the finite replay nor the guarded proof
decides H452 from blank.

## Literal gap entry and weighted 275-call bridge

`H452NextGapEntry.lean` proves that the upper sweep produces the
48-token left stencil (and the correct parity and size of the first
right width) required by the next bridge. Its remaining right packet
is identified exactly and has 348 words. All of these shape facts
follow from the earlier guarded input and are not extra checks on
prepared tapes.

The pinned proof of `bH452RunFromGapEntry` composes all 275
calls, including the 13 weighted cores. It still needs
`ClockBudget 3074958752 R` on those 348 words; it is not asserted
that every guarded entry pays that bill. The new indexed width
lemmas trace the central retired packet to old stored widths, and
separate arithmetic lemmas give the required reserves from raw
credits once those boundary reads are connected. This does not
prove that H452 halts or runs forever from blank.

### One reserve across the gap and three normalization rounds

For 15 exposed right walls and first repeat count `k=j−1`, the inherited
nonterminal stored-width bill at index `i` is
`(3074958752 + (192*4^(j−1)−4)*4^15)*4^i + 1`.
`H452NextGapSweepReserve` proves that paying this bill leaves the exact
physical-width reserve after the existing gap sweep. The terminal wall
instead gains the final gap debit. `H452NextGapCombinedInterior` pays
indices 2–342 from exact protected raw reads and the old quarter bounds;
`H452NextGapCombinedEdges` pays the older donor at index 344 and the two
upper-bank payers under their stated guards. `H452NextGapCutReads` proves
the exact cut read without equating the source and retained suffixes.

`H452NextNormalizationArithmetic` verifies the component debit
identities, the never-negative reserves, and the W2 second wall after
the second restart. Run `node h452-three-round-one-shot.cjs` to check
the full width and clock formulas independently on 756 prepared tapes.
The machine-level composition of the three rounds, the ancestry link
for the exact raw reads, and the return invariant remain open. No
blank-tape verdict follows from these arithmetic lemmas.

### Preserve indexed ancestry through the machine's strip

`bH452LaterD2ThroughIndexedStripFromPhysicalQuarters` starts with
the actual guarded D2 machine configuration. Lean identifies original
raw coordinates 3 through 346 in the actual post-strip witness:
raw coordinate `r` becomes predonor slot `351-r`, with its exact
affine decoder and subtraction, and the witness keeps the exact strip
control scale. The ordinary route to the second bank remains available.
The protected-read and starter lemmas identify the downstream stored
widths once the next witness exposes their startup coordinates. This
does not yet prove the 348-entry budget at the long gap or return to D2,
and makes no blank-tape halting claim.

### The actual 344 inherited gap widths pay the combined budget

`bH452LaterD2ToFundedGap` follows a guarded canonical D2 all the
way to the proved gap entrance and carries `H452GapWirePaid` on
the actual 344-entry inherited packet in that configuration. This
pays both the gap's width debit and the later three-round reserve
on those nonterminal entries; it is not merely a bound on a
separate arithmetic vector. The starter widths use raw coordinates
2 and 3 (predonor positions 349 and 348). Through Tall, the packet
is the chronological deposit vector minus its first deposit, plus
the final second control, all mapped to stored widths. The abstract
wire property follows the same macro witness through both banks and
Eleven, and can be reused with stronger properties.

`h452ClockBudgetFromPaidWire` isolates the remaining donor and two
bank bounds, and the final wall's parity, to run the gap. A whole
return to D2, preservation of its guards, and an unconditional
blank-tape verdict remain open.

### The guarded machine crosses the whole 348-width gap

`bH452GuardedD2ThroughLongGap` uses the physical quarter, marked-wall,
bottom-anchor, and head guards of the preceding corridor. It strengthens
the guard on the second physical left wall to `16*4^(j+360) ≤ y` in
its half-width coordinate. This extra condition pays the actual first
Tall control when it is deposited at gap index 344. Both bank widths
have their required lower bounds and parity, and the final wall is odd.
The kernel theorem applies the 275-call gap proof to that exact tape.

The resulting right packet has enough reserve on all 348 inherited
walls for the later bill indexed by `j−1`; this includes the terminal
wall, whose reserve follows already from the C bank. This is not yet a
proof of the next three machine rounds. Their fifteen exposed right
walls, left deposits and ending anchors still need matching bounds on
the actual output, and the resulting return must preserve a guard
that can be proved from blank. There is no halting verdict.

`H452NextLateLeadReads` and `H452NextLateHeadArithmetic` identify
the strip input coordinates needed for the exposed walls, and verify
the subsequent budget algebra. For example, the twelve moved startup
walls at exposed indices 3–14 reduce to a lower bound on strip input
slots 361 down to 350: `6144*4^(j−1+i) ≤ U[361−i]+1`.
An 18-quarter newer-wall premise is sufficient for the arithmetic
part of several such bounds under the stated debit and offset
assumptions. It is not assumed to be necessary, or established along
the blank run.
The new indexed-peel lemma retains the exact consumed width at any
position of the actual mixed peel ledger, without reconstructing the
width from a lower-bound witness.

The next right-side budget factors into fifteen exposed widths and a
single ClockBudget on the 348 inherited widths. The guarded gap
theorem now returns the latter directly. h452LateStartupExposesAll
checks the exact order and fixed debits of all fifteen exposed widths
from their startup coordinates, and h452LateAllExposed joins the two
budgets once the fifteen strip-source bounds are supplied. The bound
at index i is exactly 48*4^(j+i) ≤ 2*U[364-i]+2.

The endpoint at strip slot 350 is sourced from the first older width
of the second peel, rather than one of its fourteen fixed new controls.
h452LateZeroBridge proves that source equation and
h452LateZeroBridgeFunds checks the sufficient raw lower bound.
This does not prove that the authentic tape supplies all fifteen
bounds or that the repair returns safely from blank.
The existing machine-level strip theorem now retains this extra width's
exact readout as well as the first 350 original reads.

For the other side of the repair, h452LateRepeatDeposit checks the exact
left control after each repeated digit 3 from the indexed second-peel
input. At depth q ≥ 1, h452LateRepeatDepositFunds reduces the
corresponding deposit's reserve to the exact threshold 52*4^q+1.
The theorem does not yet transport the entire resulting left tape
through the normalization witnesses.

### The W2 exit of the last repair round

The first full sweep and reversal now has an exact output vector:
new deposits have their indexed debit, and inherited widths pay one
combined weighted sweep. The first restart connector preserves and
re-encodes the untouched tail into the next sweep frame.

The third round deliberately leaves a stored width of 1 (physical W2),
which the old reversal lemma excluded by assuming every width was at
least W4. The new literal rotation needs only the proved parity. This
lowers the right-tail budget from 1016 to 1008 and gives an exact guarded
exit for the special two-width input, at scale 1024*4^k when there are k
preliminary advances. The proof still assumes the left deposits and
ending controls are funded. It does not show that the machine from blank
supplies those guards, or that the repair can be repeated indefinitely.

### The exact connector into the last repair round

From the first reversal with its chronological tape bounds, the second
sweep and restart now expose the last round's exact two-width right
packet and the exact coordinates of the left packet. The old right bank
pays this connector independently of the other widths. The indexed left
ledger uses one source list for both the execution guards and the reverse
deposit budget. A separate arithmetic lemma identifies the reserve each
retained width needs to pay both restarts at the same age.

The last round also accepts the tight final-deposit bound: its last
consumed half-width plus one can be 32, rather than 33, because the
parity-only rotation can carry W2. The remaining proof must combine the
actual first reversal with these source bounds, prove the last left
packet is funded, and connect repeated repairs to the blank run.

### All three rounds from one funded frame

bH452LateFundedFrameThroughAllRounds proves one machine-level path from
a Tall/Short entrance through all three rounds to a new donor. It uses
only entrance conditions, not additional guessed reserve hypotheses at
either intermediate restart. The first reversal's retained widths pay
the next two debits at their exact ages; its terminal bank supplies the
first new head, and the next bank produces the width-2 exit exactly.
If the entrance has k preliminary advances and r stored right widths
including the first control, the new physical scale is 4^(r+k+5).

This is a guarded finite path, not a proof of nonhalting. In particular,
the machine-level link from the authentic long gap to the funded
entrance must still preserve the exposed readouts and left-reserve
conditions. The joint theorem states the outgoing scale and existence
of the next donor; maintaining suitable guards on all future donors
still requires the exact outgoing leaf coordinates and a closure proof.

### The strip witness survives the long gap

The startup, bank and Eleven theorems now transport a single property
of their actual left stencil and right head together. The tied gap
theorem retains the same strip input for the fifteen exposed right
widths, the three leading left controls, and the remaining left tail.
The old indexed readouts and the inherited 348-width reserve are
unchanged.

bH452LateFromFundedTiedStrip takes this tied witness through the three
rounds at scale 4^(j+366). Both sides are funded from inequalities on
that one strip, not a separately prepared tape. For the left deposits
the sharper threshold is enough: a physical width of
192*4^age - 2 pays all three rounds.

The outstanding entrance obligation is now explicit in
H452StripRenewalFunding. The present indexed-source statement does not
yet establish it, in particular on the newest strip coordinates.
The output still does not prove that the blank orbit satisfies the
bounds on future visits. No halting verdict is claimed.

### The exact tape returned by the repair

The three-round theorem now retains every outgoing left width, not
just the scale and existence of a donor. The tied-strip theorem keeps
the same entrance frame alongside that exact donor readout. The
physical-width lemmas split the balance into the head, inherited right
columns, and left deposits; the two end anchors lose 48 and 12 in total
from the original repair input.

For each of the fifteen exposed strip columns, the exact repair-funding
threshold is 48*4^(j+i) on 2*U[364-i]+2. That minimum returns W2;
it cannot pay the next ordinary debit. For a single exposed slot to
also pay that debit the threshold is 272*4^(j+i); to meet the ordinary
f=28 sufficient guard it is 352*4^(j+i). These are per-slot tests only.
An ordinary continuation still needs its separate head, inherited
and anchor bounds, or a proof for the actual exceptional continuation.
No claim of blank-run re-entry or nonhalting follows.
