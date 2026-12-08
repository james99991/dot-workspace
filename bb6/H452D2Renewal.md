### Renewal, rather than a permanently protected suffix

The kernel-checked `dTwoFiniteInheritedReserve` rules out an
infinite sequence of positive debit transfers at an unchanged
right coordinate, independently of how the prefix changes.
Its finite bound is in **quarter-debit units**. This says where an
inductive nonhalting argument must do more; it is not such an
argument by itself.

The earlier debit-only family actually breaks in the counted
model. After projecting 183 ordinary cycles from the return at
exponent 1278, the exponent-1644 packet fails the full guard at
right index 5 (width 9,408 versus required 14,338). It returns at
exponent 1600 with 799 rather than 821 words. At right index 5,
the new width is 166,000,894,784; at indices 1–3 the exact rule is
instead still a debit of 3D. A 25-word stripe at indices 8–32 has
a different, affine-in-index normalized change. The next projected
ordinary interval pays 281 cycles and ends at exponent 2162;
counted replay of that next exception returns at exponent 2166.
These are conditional prepared-packet results, not a proof of
ancestry or of the infinitely many later returns.

There are now two exact local proofs for the previously observed
W4-versus-paid split: `bDTwoEvenWordTransfer` moves the W4 to the
left in seven macro steps, keeping an O2 separator.
`bDTwoPaidThenTurn` checks the other route under its full budget
and the following turn, which instead leaves a Z1 separator.
`fDTwoSecondWordExhausted` handles a separate prepared right-edge
case: if the nearest nonterminal word has fallen to W2 at the
specified F boundary, the machine reaches a new tall-core entry
in 19 macro steps without requiring a positive reserve there.
It does not assert that the new core has enough budget. In the
recorded prepared 1644-scale example with that word set to 2
and the other failing width restored to 14,338, complete counted
replay returns at exponent 1646, and the next older word supplies
the new right-index-1 reserve. Details depend on the input width.

Reproduce the renewal check by saving calendar rows 0 through 9
(`h452-depletion-calendar.cjs 10` with `H452_PACKET_LEDGER`), then
pass the ledger to `h452-donor-renewal.cjs`. Set
`H452_RENEWAL_PROBES='[[1,2,true],[1,16,true],[1,18,true],[0,0,false]]'`
to include prepared perturbations and an independent counted
replay of the unchanged event. To continue from an explicit
prepared ledger, set `H452_RESUME_LEDGER` and use a separate path
for `H452_PACKET_LEDGER`; the indices continue from the last row.

### Four returns repeat at a different scale, but shape alone can halt

Calendar events 10–13 repeat the changes in scale and word count
of events 0–3, with input and output scales multiplied by
`2^1514` and 757 more words. After event 10, the intervening
ordinary intervals again have lengths 1, 63 and 146. The
depletion indices are again 280, 3, 348 and 147. There are 2,419
exact affine word correspondences in selected strips, including
the two exhausted instances of the same freshly retired width.
The larger prepared event 10 independently passes the exact
aged-descent checks through the second post-bypass tall core;
its descent has 797 digits and ends in the same `22023212033`
as the earlier 323-word example. This is a credible candidate
for an episode-level proof. It does not show that the full
packets are rescalings, that the whole calendar repeats, or
that the older words need not be checked. For example, at
event 14 the second word fails a different first-arc guard
combination than at event 4.

A shape-only invariant has an explicit counterexample. The
prepared E packet with widths `[25,8,2,2]`, (N=1024=4^5),
the standard separators, and the standard right clock actually
halts. Lean's `dTwoPreparedShapeStops` checks the 14,525th macro
step is undefined; direct literal replay checks F0 after
3,114,086 transitions, before the halt instruction. The input
is **not** blank and has not been shown reachable from blank.
It disproves the claim that all parity-correct, scale-matched
D2 packets are safe. Another prepared example, `[3,4,2]` at
256, returns as `[81,214,2]` at 384, violating the scale
identity while keeping the same tape shape. The needed
invariant must include arithmetic restrictions on the widths,
not just a token language and the number of words.

Reproduction:
- Run `node bb6/h452-donor-shape-counterexample.cjs` for direct
  replay at every macro boundary, with no counted skips.
- Save calendar events 0–13 in a ledger. Pass the file to
  `node bb6/h452-donor-renewal-recurrence.cjs` for the
  episode comparison; disjoint ledger files also work.
- Run `node bb6/h452-aged-fourth-replay.cjs --ledger LEDGER 10 280`
  for the detailed replay of the larger W2 bypass.

### Verified entry from blank

`dTwoRootDonorMacroAt` starts with the authentic all-zero input
(after A's first transition in the macro model) and checks the
D2 packet with widths `[53,2]`, (N=64), at macro boundary
3,357. The direct transition-table checker independently
replays the same start and verifies this exact tape after
66,921 literal steps. This anchors the first small D2 packet
but does not by itself link it to the later calendar checkpoint.

The next exact bridge, `dTwoSecondDonorMacroAt`, reaches
widths `[2049,18570,10976,13168,228,2]`, (N=16384), at
macro boundary 1,657,062. The certificate generator proposes
finite checkpoints and jumps; Lean checks each jump with
the existing tall, short, or F-repeat theorem, and checks
the intervening literal macro steps by reduction. The macro
count is certified, not the separate counted-model primitive
clock. The standalone Lean workflow generates and verifies
this certificate; the pinned-machine workflow continues to
check the earlier entry and local theorems.

### Third blank-derived donor and a finite limit on repeated episodes

The generator also certifies the next donor from blank, at macro
boundary 7,042,284: clock 65,536 and widths
`[127113,29664,14564,10656,13088,208,2]`. The additional long A
jump uses the proved `aLongRepeat` rule and a kernel-checked
budget. The standalone workflow checks this along with the
earlier donors.

The measured scale and word-count shift of (2^{1514}) and 757
words continues through events 14–18 (matching 4–8), covering
nine exceptional returns. The next projected deadline differs:
event 9 consumed right index 5 after 183 ordinary cycles, whereas
event 19 starts at a freshly aged word at left index 280 after
281 ordinary cycles. Events 19–25 then match 10–16 again with
a different scale and word-count shift, (2^{1192}) and 596
words. None of these comparisons establishes whole-packet
equality, a universal cycle, or reachability from blank.

On the inherited part, each ordinary return costs (14/4) times
a word's right-aligned debit. The nine measured exceptional
costs in quarter-units are `22,26,17,3,4,22,10,14,14`. With
596 ordinary returns, one whole proposed episode costs 8,476
quarter-units per inherited coordinate. The right coordinate
1146 after event 18 has only 39,229 complete units left. Thus,
if that coordinate inherits the same fixed debit in each later
episode, it cannot pay a fifth one. The kernel-checked
`dTwoRepeatedDebitDeadline` proves that upper bound from
the assumed transfers. The finite audit does not predict
whether the divergence is a renewal or a different outcome.

### Direct counted origin of the late donor

A direct run of the counted model from the blank seed now reaches
the (2^{390}) donor in 13,666,003 compressed calls, without
loading the earlier saved checkpoint. The full tape (194 widths),
macro time and counted primitive time agree with the separate
resumption from that checkpoint. The finite run is not a Lean
proof of the whole path and says nothing about an eventual stop.
With Node, reproduce it as follows (use a new ledger file):

```sh
H452_DONOR_LEDGER=/tmp/h452-fresh-ledger.jsonl node bb6/h452-donor-from-blank.cjs 390
```

The portion from the 12-word donor at scale (2^{26}) to this
checkpoint has 182 ordinary returns that satisfy the existing
conservative geometric guards. They split into two blocks of
30 and 152. The gap contains one otherwise ordinary-model step
whose width violates the stronger proof guard, followed by five
exceptional returns. The planner and certificate emitter in this
directory identify the blocks and generate proposed Lean
instantiations; the figures about those blocks are finite algebra
and replay checks, not a claim that the whole route is certified.

The second scaled episode also completes all nine measured
returns through event 27. The next projected depletion again
is the fresh age-279 case, with exponent 4546 and 2,272 words.
This is more evidence for the 596-word episode, whose fixed
inherited debit still cannot repeat indefinitely without renewal.

### Kernel-checked blank path past W12

The emitted Lean certificates now check every macro transition
from blank to `dTwoEighthDonorMacroAt`, the first D2 packet
after W12 rollover. Its macro index is 309,105,204,257, the
clock is 268,435,456 and the left packet has 13 words. Each
compressed jump uses a proved core or repeat lemma; remaining
steps are checked by reduction. The local kernel reports only
the ordinary Lean axioms for this theorem, and the standalone
CI now checks the same certificates. The route from this
donor to the (2^{390}) donor is still only counted replay.

### Direct replay through the first projected deadline

The direct counted-model continuation from the blank-derived
(2^{390}) donor reaches (2^{648}) in 23,186,976 additional
compressed calls. Its complete 323-word packet equals the
earlier event-0 projection. This is a finite replay of the
actual input path in the counted model, not a Lean certificate
of the full path and not a halt verdict.

```sh
node bb6/h452-donor-from-blank.cjs 390 > /tmp/h452-390.json
H452_MODEL_RESUME=/tmp/h452-390.json node bb6/h452-donor-from-blank.cjs 648
```

Large exceptional transitions can now checkpoint at a call cap.
Keep the preceding packet ledger and save a cap with
`H452_STOP_FILE`. On resume, set `H452_RESUME_LEDGER` to that
ledger and `H452_RESUME_CAP` to the cap file. Use
`H452_EVENT_CALLS` to choose additional calls to allow. The
runner checks the projected input hash, the cap payload hash,
and the event index. This checks consistency, **not** ancestry
of externally supplied checkpoints. An event-0 split run
reproduced the uninterrupted packet and elapsed macro time
exactly.

The cap at exceptional event 29 was not a stop. Resumption passed
its three-million-call boundary and returned after 3,148,908
total compressed calls at scale (2^{4556}), still the
predicted four-exponent increase for that event.

For the repeated nine-return schedule, the first three returns
and their ordinary intervals spend 4,895 quarter-units. Add
four prior complete episodes and the debit is 38,799.
From the recorded reserve at right index 1,146, only thirty
ordinary guards can still pass at that point. The kernel-checked
`dTwoFifthRepeatGuardFailure` rules out the next guard *if*
the coordinate is inherited and has paid those exact debits.
This is a falsifiable limit on repeating the unchanged episode,
not evidence that the actual machine stops there. An earlier
branch change or reserve replacement would invalidate the premise.

### The certified extension to the tenth donor

A second local kernel check covers the bridge from the exact
eighth packet to the ninth and tenth. It takes the eighth
reachability fact as a premise, with precisely the same packet
and 309,105,204,257 macro index as the standalone Lean check.
The tenth donor at scale (2^{26}) is at 5,987,798,184,869
macro steps. The standalone workflow composes the stages
from blank. This supplies the starting fact for the first
block of thirty guarded ordinary returns, not a proof of
those thirty returns or of the subsequent thin edge.

### Ordinary ancestry: kernel reduction and the thin-word guard

The exact ninth and tenth donors are checked from blank in
[standalone Lean CI](https://github.com/james99991/dot-workspace/actions/runs/48007806111).
For the next ordinary stretch, the certificate generator now transports
between concrete and geometric configurations using closed kernel
decisions instead of asking the elaborator to find definitional equality
of large stacks. The default certificate composes the existing exact
D2 and D4 theorems for the 30 returns from the tenth donor to the thin
D2 donor at scale 2^86, with 42 words and absolute macro index
773403039543541332064323433949. Check it in the standalone workflow.

The f=28 non-head threshold is 4w ≥ 19D+8 for an even width at scale
D divisible by 16, omitting the terminal W2. A born-on-line retired
head at scale D > 12,200,080 crosses below this threshold at age 278
while it can still pay the full ordinary debit and leave W2. This
distinguishes a failure of the sufficient Lean guard from a physical
depletion. For a finite ordinary span, every inherited word has fixed
D and maximal accumulated debit at its last pre-return appearance.
The endpoint guard therefore implies earlier guards for that word;
fresh heads satisfy the separate recharge inequality. Lean checks the
arithmetic facts in H452FourEvenD2StrongGuard.lean.inc, not a generic
iterated macro theorem yet. The thin 2^86 transition still needs its
own proof and the blank-tape verdict is open.

### A checked arithmetic interpreter for longer ordinary intervals

The [ordinary ancestry workflow](https://github.com/james99991/dot-workspace/actions/runs/48010412132)
checked the older expanded certificate from blank through the 42-word
donor at 2^86. The new `dTwoCheckedOrdinaryRun_sound` factors out the
macro-level argument by proving the exact one-return rule directly in
physical widths for arbitrary guarded depth, then lifting it over an
arithmetic loop. The Boolean checker requires both head recharge and
every nonterminal word's evenness and reserve at every step. Kernel
evaluation of the arithmetic loop certificate needs only the endpoints.
The 152-return certificate is conditional on the packet after the six
early transitions; it does not prove that packet reachable from blank.
The width-260 word at right index 2 of the 2^86 donor explains why the
next return still needs a distinct proof: only f=22 fits this word,
whereas the current whole-arc theorem requires f=28.

### Exact packet forecasts across the repeated exceptions

`h452-renewal-front-forecast.py` fits the earlier counted episodes at
events 0–8 and 10–18, checks complete held-out packets and macro times
in the following episodes, and produces SHA-256 forecasts for their
remaining returns. It uses bounded front lengths that depend on the
phase, a uniform geometric debit on the inherited tail, and separate
affine edge debits in phases 0, 1, 2 and 8. The first three
prospective tests from the fourth episode (events 33–35) reproduced the
entire counted-model output tape, scale and exact macro time. A fit,
even one that predicts the whole tape, does not prove the local
symbolic transition or that old widths can continue paying the
debit indefinitely. Formalize the bounded active portions and the
uniform tail transport separately; a strategy that assumes all later
episodes follow this schedule still fails the old-reserve deadline.

### The prepared older-reserve failure regenerates the depleted coordinate

The four prospective forecasts for returns 33–36 matched the counted
tapes and macro durations exactly; the next phase-0 return (37) also
matched the whole-tape formula. This alone does not establish that the
same circuit can be repeated to the projected old-reserve failure.

Starting *as a prepared tape* at the projected old-reserve failure
(scale 2^8320, 4,159 words), the counted model returned after 2,455,564
compressed calls at scale 2^8328, with 4,163 words. The depleted
right-index 1,146 goes from 10 usable quarter-units to 3,581.
Right indices 1–1,144 instead pay a uniform 13-quarter debit;
index 1,145 pays 13 × 4^1145 − 2 in width units. The new head is
short (width exponent 6,773) and the next ordinary guard fails
immediately, so this is not yet a return to the ordinary circuit.

For 2,910 of the 3,012 old interior positions in the rewritten
region, the same sampled identity holds. If J is the right index,
H the new head width and h=4159, its new width is

    4·old_width + K·4^J − (H−2783241)/4^(h+3−J) − 15250106

with K in {12, 180, 3540, 14292, 229332}. The 102 other positions
cluster into short contiguous bands. The audit script checks all
identities, the exception set, and the complete output digest of
this prepared run. It does not assert these rules for other tapes
or assume authentic ancestry at the projected failure. The exact
fourfold recharge is a stronger target for a general transport proof
than another finite simulation horizon.

The separate arithmetic lemma `dTwoRegrownQuartersLowerBound` in
`renewal/quarter-lemmas.inc` checks that this form of transport
preserves at least four times the old usable credits plus K−1
when the combined residual levy fits one quarter-unit. It complements
the exact credit-translation and 29th/30th threshold lemmas in the
same include. These are arithmetic implications, not a proof of
transport beyond the sample.

The optional `renewal/ordinary128.inc` certificate applies the
checked ordinary interpreter from the exact scale-2^390 donor
through 128 returns to scale 2^646, with 322 words. The next
input fails only the stronger certification guard at left index
279 (uniform f=24 still fits), not the ordinary budget in the
counted model. The extra certificate takes the 2^390 donor as
a hypothesis; it does not certify ancestry across the six earlier
gaps or the one later thin return to 2^648.

### What follows the prepared renewal

On the 2,910 fitted positions the coefficients share the exact form
K = 56·4^r − 44, for r in {0, 1, 3, 4, 6}, and the checked
fractional residue produces carry +1 in every one of those positions.
If p is the old usable-quarter count, the new usable-quarter count
is exactly 4p + 56·4^r − 43 on these sampled bands. The Lean lemma
`dTwoRegrownQuartersCarryOne` proves the arithmetic implication from
the exact word update and two residue inequalities. This does not yet
identify a local machine operation that causes the band parameter r.

The same prepared run then recovers twice from the short-head
condition (events 59 and 60), returning to scale 2^8320, again with
4,159 words. At right index 1,146 those two repairs each spend
exactly three quarter units, leaving 3,575. The next 255 ordinary
counted returns spend a further 3,570. The first failing coordinate
is again right index 1,146, now with five usable quarters at scale
2^8830. This sets up a second test of the same deep-renewal route.
No prepared-path result establishes that the authentic blank run
reaches this situation.

The [first thin-width blank-root bridge](https://github.com/james99991/dot-workspace/actions/runs/48025024582)
now passes at row 33, scale 2^88 and macro index
3093612158174165312294144265239. [Five subsequent Lean jobs](https://github.com/james99991/dot-workspace/actions/runs/48025303914)
each check an exact conditional transition up to row 38. The linked
proof through the following guarded blocks is a separate CI check.
