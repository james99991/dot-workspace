# The fixed later-buried floor in H452

The phase after the W2 leaf is not immediately homogeneous. From the
post-reentry tall-core frame two independent packets (the actual scale
2^784 recovery and a prepared scale 2^2298 recovery) follow this exact
compressed schedule to the first homogeneous short chain:

```
0 → 8 → 27 → 35 → 54 → 73 → 92 → 111 → 119 → 138 → 146 → 165
  → 173 → 203 → 211 → 230 → 249 → 279 → 298
```

Numbers are counted engine calls, not elapsed macro transitions. Each edge
uses one budgeted tall or short core followed by an exact 7-, 18-, or
29-transition connector. The eleven distinct connectors are in
[`renewal/buried-floor.inc`](renewal/buried-floor.inc). All eleven passed the
local Lean kernel with generic widths and arbitrary unchanged tails; their
axioms are subsets of `{propext, Quot.sound}`. The [integrated job](../.github/workflows/h452-shallow-leaf.yml)
checks them against the pinned compiled package and rejects unexpected axioms.

The [budget audit](h452-buried-floor-budget-audit.cjs) checked the whole old
right packet at every core boundary, not just its head. If it entered with
`m` words, the floor's elapsed time is `1262809620 * 4^m - 20`, and the
last right packet has `m+14` words: 14 new leading deposits and the swept
old tail. At original zero-based interior index `j`, the old tail pays
`280624360 * 4^j`; the terminal word gains the same amount at its index.
Both samples have `m=353`, which is independent of the width of the left
packet. The exact coefficient comes from 18 weighted core durations and
the sum of the literal connector durations.

The [deposit audit](h452-buried-floor-deposits-audit.cjs) perturbs the initial
large left widths individually and together. On both samples it identifies
the same deposits, plus the same old-tail budget and the same next short
frame. The first consumed short width is the initial physical width at
zero-based left token 41 minus 2. Subsequent leading `Z1/W` pairs are
unchanged. The oldest deposited width in the new right packet is the
original physical width at left token 1 minus 70,156,090; the youngest
is the original width at left token 39. The audit prints all intermediate
signed offsets and the exact per-deposit lower bounds for the 18 core
calls, separate from the 14 new deposits' later short-chain budget.

These two samples and the affine perturbations are independent checks of
the proposed composition, not a proof of the whole floor transition.
The next proof obligation is to join the eleven verified connectors to
the core plans under both the old-tail bound and the deposited-word
bounds, then connect that theorem to the residue-nine entry and the
existing parametric short chain and terminal recovery.

The [blank-tape certificate through scale 2^1078](https://github.com/james99991/dot-workspace/actions/runs/48058735385)
and the [short-chain residual budget proof](https://github.com/james99991/dot-workspace/actions/runs/48059561255)
were verified separately with standard Lean axioms. The former is a finite
prefix and the latter is conditional. Neither gives a halt/nonhalt verdict.

To reproduce the first floor audit from the saved model snapshot:

```sh
gzip -dc bb6/renewal/fixtures/post-w2-2.json.gz > /tmp/h452-post-w2.json
node bb6/h452-buried-floor-budget-audit.cjs /tmp/h452-post-w2.json
node bb6/h452-buried-floor-deposits-audit.cjs /tmp/h452-post-w2.json
node bb6/renewal/buried-floor-generate.cjs "$PWD/bb6" /tmp/h452-post-w2.json
```

The snapshot is only the counted-model input for these audits. It is not
a substitute for the independent kernel-linked blank-tape proof.

## Exact old-tail obligation

[`renewal/buried-floor-budget.inc`](renewal/buried-floor-budget.inc) formalizes
the arithmetic independently of the unproved operational composition. For
the fixed 18-core schedule, paying every old-packet charge and leaving any
specified residual reserve `b` is equivalent to
`ClockBudget (280624360+b) R` at entry. The final old packet is one
`clockSweep 280624360 R`, and the schedule's clock formula is proved
for positive `m`. For any intervening deposit prefix, the kernel also verifies
exactly how its own guard separates from the old-packet reserve. Thus in
composing the complete operational theorem no old-packet rail needs a
step-by-step check; only the finite deposit and control stencils remain.

[Integrated CI](https://github.com/james99991/dot-workspace/actions/runs/48066372448)
verified all connectors, the exact old-tail reserve, and the clock formula
using only standard Lean axioms. The [opening theorem](renewal/buried-floor-opening.inc)
joins the first two paid cores and their connectors for arbitrary right tails
satisfying the reserve: the old packet pays 8 and gains exactly one leading
deposit, with no restriction to a particular power of two. This theorem and a
uniform interface to both paid cores passed the local Lean kernel. Joining
the other sixteen verified pieces to the corresponding paid cores is the
remaining step in this fixed-floor proof.

## Complete fixed-floor transition under a uniform guard

`bBuriedFloorThroughShort` joins all eighteen exact segments. It exercises
a strong uniform guard: each of the fifteen participating variable
stored widths is at least 2^30 (with the specified parity), and the
nonempty old right tail after its first word has reserve 1,122,497,440.
It returns the exact left and right tapes at the homogeneous short-chain
entry, with the exact sum of the core and connector clocks. The left tail
after token 41 and the old right tail are arbitrary under those premises.
The two samples generate identical proof source. The local Lean kernel
checked the root of this conditional theorem with only standard axioms.
The workflow independently checks all eighteen segments and their join.

This is not yet a recurrence from blank. The next join must derive the
floor's input shape and guard from the verified residue-nine descent and
produce the short-chain and terminal guards from its exact output.
The uniform 2^30 guard is convenient, not a sharp guard.

## Smaller floor guards and one reserve for the whole recovery

The sharp variant of the emitter verifies the same floor with individual
parity-rounded lower bounds (in its `sharpBounds` table), replacing
the uniform 2^30 bound. At the endpoint each of the 15 leading right
rails is an affine function of one input width. The same candidate
was generated from both samples; its 18 segments and full join
passed the local Lean kernel.

For a short chain of length `j`, let `G = (2*4^j-2)/3 + 10*4^j`.
The new `bBuriedFloorSharpThroughTerminal` composes the fixed floor,
all short advances, and the W1 recovery. The inherited old right
tail needs only one entrance check at `1122497440 + G*4^15`.
The 15 leading rails and the later short-chain deposits have separate,
explicit conditions. The [sharp-rails lemma](renewal/buried-floor-sharp-rails.inc)
pulls the old-tail check and the last two explicit rails back to
`ClockBudget (4*(w-1) + (70156090 + G*4^13))` on the original
post-mark tail, using the exact descent sweep. It does not assert that
all future blank-tape runs reach an entrance with that budget.

For the authentic floor fixture followed by 27 short advances, the
independent model arithmetic reproduces residual reserve 42, bound by
short-entry rails 361 and 365. The theorem needs reserve 10 to pay for
the terminal recovery. This is separate from the [verified finite
blank-tape checkpoints at scale 2^1080](https://github.com/james99991/dot-workspace/actions/runs/48065406808);
the two checkpoints at the same scale are distinct, and neither
provides an unconditional verdict.

## Joining the late buried cut through W1

The sharp floor and short-chain join passed [integrated Lean CI](https://github.com/james99991/dot-workspace/actions/runs/48069437473).
The next layer, `bH452LaterBuriedCutThroughTerminal` in
[`renewal/buried-floor-descent-join.inc`](renewal/buried-floor-descent-join.inc),
starts at the late buried cut before descent. It requires the exact residue
equation, the authentic two-token left suffix, a virtual core guard, and
a uniform reserve of **12** on the older prefix. It supplies the terminal
recovery without assuming the intermediate floor/short-chain guards.

Each high child-1 move sends reserve `q` to `4*(q-1)`, exactly the
recurrence for the needed short-chain reserve plus two. It also produces
the next short-chain deposit. On the fixed 13-digit floor the extraction
debits and reinsertion charges cancel to one sweep of size 2, except that
the last rail receives a credit of 2. Thus the remaining prefix pays
the thirteen reinserted rails as a group. The virtual core already covers
the entire original right-tail bill with a reserve difference of 76,250,534;
a separate right-tail premise is not needed.

The arithmetic and tape-shape lemmas passed local Lean; the full join was
type-checked locally against the precise interfaces of the already verified
operational lemmas. Integrated CI checks the full join against the actual
verified imports. This does not yet connect every genuine D2 donor to the
cut or establish a closed return invariant from blank.

[Integrated Lean job 147495411725](https://github.com/james99991/dot-workspace/actions/runs/48071550065/job/147495411725)
printed `bH452LaterBuriedCutThroughTerminal` with only the three standard
Lean axioms. The job's audit initially rejected two auxiliary facts because
Lean reported that they used **no** axioms; the audit now recognizes that
output as well as an explicit list of permitted axioms.

The [terminal-tail lemmas](renewal/buried-floor-terminal-tail.inc) isolate
the restart guard. The original right suffix survives as one exact sweep
of the combined debit. Spare reserve on just that suffix, not on all new
deposits, ensures that the last three reversed rails have the shape needed
by the existing redistribution theorem. Two extra units in the original
right packet suffice; the virtual-core slack above is much larger. These
lemmas do not themselves join the remaining restart to the donor map.

## Through redistribution and restart

The [cut-to-restart theorem](renewal/buried-floor-descent-restart.inc) extends
the same conditional cut through redistribution and the 226-offset restart
to the entrance of the first ordinary peel. It needs at least five
original right rails, so three inherited rails survive after the two
leading ones are removed. The virtual core supplies all the extra
reserve needed for the restart; the transient deposits need no
stronger guard. The conditional join typechecked against the precise
interfaces of the verified lemmas and is in the integrated workflow.
The complete ordinary peel and the qualifying incoming D2-to-cut
transition are still separate proof obligations.

## Through the first full peel, and the incoming marked rail

[Integrated CI run 48075981209](https://github.com/james99991/dot-workspace/actions/runs/48075981209)
verified the cut-to-restart theorem with standard axioms. A stronger
[cut-to-peel theorem](renewal/buried-floor-descent-peel.inc) passed [integrated CI run 48077952978](https://github.com/james99991/dot-workspace/actions/runs/48077952978). It uses old-prefix reserve 28 instead of 12, an explicit
right-tail bill for residual 26, and a lower bound on the original terminal
rail. Paying 10 for the terminal leaves reserve 16 for the first ordinary
peel. The short chain restores the original left-head parameter. The
conclusion is the exact settled B frame with the one-token right side, not
just the restart before the peel. The exact settled B frame is therefore certified from its stated cut guards.

For the other direction, the [marked-rail lemmas](renewal/buried-floor-marked-cut.inc)
prove how to replace a single interior marked rail in a paid tall or short
core without changing the macro duration, the unmarked rails, or the left
output. If the measured pre-cut schedule is the right one, the preceding
maximum is `45*e+4`, the blocked tall core requires `46*e+2`, and the
cut has spent exactly `45*e`, with `e=4^(j+14)`. The arithmetic lemma
proves that the genuine width given by `3*m+76250530=136*e` lies in this
interval and becomes precisely the residue needed by the recovery.

The [counted-model audit](h452-later-cut-guard-audit.cjs) checked the
pulled-back guards on the actual-size scale-2^784 input and the prepared
scale-2^2298 input. Both had the same 79 side changes of the marked rail
and the same offsets at those changes when expressed in units of `e`.
There were only paid tall/short B cores and literal macros in those
schedules. This is a strategy for proving incoming transport under
parametric guards, not a proof that every late buried donor follows
the measured schedule. The full D2-to-D2 and all-time invariants remain open.

## Connecting the exceptional sweeps

The new [reset-seven join](renewal/buried-floor-reset-seven.inc) accepts
the real tape at that reset, together with a virtual reserve-62 seal
differing by one deposit. It derives the weaker reserve-14 seal for the
real tape, reuses the already-proved transition to the first tall guard,
and then executes the buried recovery to restart. The
[marked-rail support](renewal/buried-floor-marked-literal.inc) includes
the literal transfer stencils, the bill of the measured charge histogram
and a proof that the real marked rail fits the ordinary first D2-to-D4
arc. The histogram identity is conditional on the schedule, not a proof
of that schedule for all inputs. In particular, establishing the real
reset-seven packet from the D4 donor still requires the intervening
sweeps with a thinner buried rail than the uniform lemmas assume.

The [post-peel lemmas](renewal/buried-floor-postpeel.inc) address a
distinct later thin rail. They give its deficit, exact radix-4 descent
digits, the consequent W2 reentry under the cut guards, and an induction
over the homogeneous O2-pair transfer after reentry. They do not prove
that all donors reach that cut or that the full repeat budget is met.
No blank-tape halt or nonhalt verdict follows.

### Narrow reset-seven reserve

[CI run 48081638617](https://github.com/james99991/dot-workspace/actions/runs/48081638617)
verified the reset-seven join and the second cut-to-reentry theorem. The
first version's virtual seal is stronger than necessary. The first
late-buried input and its larger counterparts have a fixed outer rail
that is 26 short of the reserve-62 seal even after lifting the marked
rail; the newer direct theorem instead asks for reserve 48 on the
already debited prefix, and only the amount needed by the virtual core
on the older suffix. This removes the extraneous outer-rail premise.

The [low-reserve source](H452FourEvenD2LowReserve.lean.inc) extends
the ordinary first arc and the first seven D4 sweeps to the thin
donor, requiring explicit local sixth-sweep reserve instead of the
uniform reserve needed for the entire return. The [counted audit](h452-later-reset-seven-audit.cjs)
checks those guards, both sides of the reset's marked deposit,
and the exact reset-seven tape and time against the counted
semantics. [The pinned original-machine bridge passed](https://github.com/james99991/dot-workspace/actions/runs/48083225564). Neither result closes exception scheduling
for all future donors.

The counted audit matched four inputs at scales 2^784, 2^2298,
2^3490, and 2^4682. The [bootstrap](renewal/buried-floor-postpeel-bootstrap.inc)
checks the 694 macro steps from the singleton right reentry to
the three-rail input of the homogeneous O2 repeat. It accounts
for the short W word in the opening, rather than starting the
repeat before its two-rail premise holds.

The [zero-band theorem](renewal/buried-floor-postpeel-zero-band.inc)
now derives the full 351-pair transfer budget from the geometric
right reserve at the start of the 352-zero descent. It gives the
exact resulting right packet and duration. It does not assume each
pair independently, nor does it cover the next phase after the
homogeneous transfer.

The [prefix join](renewal/buried-floor-postpeel-prefix.inc) derives
the extra reserve from the earlier descent itself: consuming a
digit `k` changes the virtual reserve `j` to `4*(j-k)`.
The repeated threes keep reserve 4; the first fixed 2 doubles
it to 8. This is enough to prove the last slot of the following
zero band is not too short. Thus the second marked cut, under the
original reserve-4 premise, reaches the 354-right-rail output of
the homogeneous transfer. The route from that output back to a
renewed donor and its all-time recurrence are still separate.

### Final rotations

[CI run 48085112679](https://github.com/james99991/dot-workspace/actions/runs/48085112679)
verified the joined second-cut theorem through the zero band. The
[final rotations](renewal/buried-floor-postband-close.inc) prove
unbounded 11-step pulls and 7-step turns, the distinct end cases, and
the two one-word tall cores that reach a non-geometric pre-donor. These verify the rotations from
their explicit pull input; the width conditions at that interface
are still separate. No unconditional verdict follows.

The [preserved reserve](renewal/buried-floor-postband-reserve.inc)
at the 354-rail output is 305002134. This is exactly the sum of
the sixteen observed core charges pulled back to an old rail
before any new deposits. The proof carries the reserve through all
351 transfer pairs; the bill identity does not itself verify the
mixed-band schedule or the guards for its thirteen new deposits.

### The 16-core mixed band

The [mixed-band generator](h452-postband-mixed.cjs) reconstructs
264 counted calls (16 paid B cores and 248 literal steps) with
affine width parameters. Its proposed steps are not the certificate:
the emitted Lean checks the literal steps and the exact clocks
independently, retaining the old suffix as an arbitrary list rather
than instantiating the 354-word packet. The generator's reduced seed
matches both prepared and actual-size counted traces, coordinate
by coordinate. The proof obligations are checked by the shallow
workflow.

The [left-ledger join](renewal/buried-floor-postband-join.inc)
records the actual head transferred at each descent digit along
with its positional reserve. For the fourteen fixed digits this
supplies all fourteen left lower bounds of the mixed band. The
right-head bound and the remaining old-suffix reserve come from
the zero-band theorem. This connects the guarded second marked
cut to the input of the long return rotations; applying those
rotations still needs the exact high-digit strip and minimum widths
on the surviving right packet. It does not settle blank-tape
reachability or the all-time recurrence.

The exact mixed-band clock is `1372509603*4^m - 8` for `m`
initial right rails. The final rotations end at a **pre-donor**:
its right side has the D2 token pattern, but the scale is not a
power of two and the left packet is not the geometric D2 packet.
On the size-2^784 fixture, 69,534 further counted calls reach the
first normalized donor at scale 2^786; on the size-2^2298 fixture
the corresponding continuation takes 160,374 counted calls.
These are model replays, not a proof of the normalization stage.

### Normalization opening

The [opening and strip certificates](renewal/buried-floor-normalize.inc)
verify the four-step entrance and any finite sequence of paid transfers
in the non-geometric pre-donor's first normalization strip. Each pair is
a short core, 13 literal steps, a tall core, and 18 literal steps.
With (r) initial right rails and (k) pairs, the exact elapsed time (t)
satisfies `t + k + 9*4^r = 9*4^(r+k)`. The guard is precisely the same
six-unit reserve recurrence as the zero-band transfers, even though the
operational relay and the clock are different. In both counted traces,
366 whole pairs fit, then a short core fits but the next tall guard fails.
The architecture permits arbitrary strip lengths; the exact depletion
continuation, not another application of the strip rule, is the next
obligation. This is not a blank-tape verdict.

[CI run 48095221717](https://github.com/james99991/dot-workspace/actions/runs/48095221717)
checks the guard-to-mixed join, exact rotation vector, paid-strip
normalization opening, and the 27-step relay after the first short
payment. That relay reaches a new tall entrance, not a normalized donor.

The [three-tall normalization cell](renewal/buried-floor-normalize-tall.inc)
then provides a guarded route for the long descending stretch. Each
cell pays three tall cores, executes 7, 25 and 14 literal steps, and
consumes one right width. It charges the surviving right suffix a
48-unit sweep. For a finite guarded run of `k` such cells, with
`r` initial and `r-k` final rails, its elapsed time `t` satisfies
`t + 11*k + 72*4^(r-k) = 72*4^r`. In two full counted fixtures,
a 344-cell run has exact matching clocks and configurations at every
cell, starting with 353 rails and ending with 9. The next theorem below connects this run to the startup and
its marked terminal variant; subsequent stages still need proofs.

[CI run 48095919996](https://github.com/james99991/dot-workspace/actions/runs/48095919996)
checked the exact mixed-to-rotation join under its explicit positive
width conditions, the leading-third-child pack, and the long tall
run and clock. The current [marked descent and exit](renewal/buried-floor-normalize-marked.inc)
explains the length of the long run: in both counted witnesses, the
right packet at counted boundary 12,537 has a single deficient
nonterminal rail at zero-based index 345. Its stored width is
`16*4^345 - 25`; every other nonterminal rail has at least
`16*4^i + 9` and is odd. The guarded rule pays until the marked rail
is second, at exactly width 39. The separate exit can then pay four
cores and execute 59 literal steps to the next F-four entrance.
Reaching the guarded startup shape and finishing the later
normalization stages remain separate proof obligations.

[CI run 48097256450](https://github.com/james99991/dot-workspace/actions/runs/48097256450)
checks the exact right-packet debit, the width-39 guard, and the
guarded descent and marked exit into F-four.

The [startup generator](h452-normalization-startup.cjs) covers the
427 counted calls between the first paid post-fork tall entrance
and the start of the long marked descent. It emits proofs for 24
paid tall cores and 403 literal calls, with 19 affine width
parameters, an untouched left suffix, and an arbitrary protected
right suffix. For a suffix of length `m`, the exact clock `t`
satisfies `t + 53 = 2632800888*4^(m+1)`. The protected packet pays
`2340267456` at its first position; deeper positions scale by four.
Both counted fixtures match every boundary, including the temporary
change to the separator of the first surviving right word.

The [startup join](renewal/buried-floor-normalize-startup.inc)
connects this proof and the marked run to the F-four entrance,
when the incoming right widths satisfy the stated healthy-vector
bounds with one named deficient position. The strip gives the exact
prior right vector as an aged reverse list of deposits and an old
suffix with an explicit sweep. Connecting those shape and reserve
conditions back to an authentic donor, and normalizing the later
F-four/A phases, remain open. No halt or nonhalt verdict follows.

The next F-four block pays exactly 7,266 uniform repeats on the
two counted witnesses. Its fourth right width drops from 2,790,155
to 11 (stored counts). The [guarded F-four theorem](H452FourEvenNormalizeFStart.lean.inc)
checks that repeat and its exact exit for any packet satisfying the
stated budget. It also checks that the next uniform repeat cannot
pay. A failed repeat guard is not a halt.
