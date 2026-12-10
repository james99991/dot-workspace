# H452 fifth repair: fixed-schedule surplus transport

The scale-2592 starting point is reachable in Lean. On the same witness,
its head, 1,293 tail widths (count only), limiting inherited width, and
elapsed time from scale 2300 are fixed by
`blankH452Scale2592Readout`. The absolute clock and every individual
width are not known from that theorem.

The fifth repair from 2592 to 2594 is still a **prepared** calculation,
not an authentic blank-tape extension. An audit starts at the proposed
lower values of the 16 unpinned dimensions and gives each a distinct
positive even tag. It checks every chosen step, including every
fixed-width or disappearing-width test that could make the literal
or compressed schedule depend on a tag. All 215,510 calls pass:
204,640 literal steps, 6,640 tall B cores, and 4,230 short B cores.
No A repeats or F-four repeats are used by this repair. The candidate
duration is about 2.00989 × 10^782 macro steps; the full decimal is
printed by the checker. The output is the prepared scale-2594 packet
with 1,296 words, with unchanged surplus at depths 786–800 and
surplus moved from depth 1148 to 1147.

Why the width tests matter: on a fixed literal schedule, W widths are
copied, incremented, added when W records merge, or decremented. A
positive even surplus cannot change W parity but can prevent a width
from disappearing when it is decremented at one. Those cases are
explicitly rejected unless the disappearing width is untagged. At a
short B core, the exact leading W width must likewise be untagged.
A tall core only requires a lower bound. On a fixed paid core,
the per-rail debit is determined by the rail count, not the surplus.
The existing Lean lemmas `h452TallCorePayloadExact` and
`h452ShortCorePayloadExact` verify this last step for arbitrary even
nonnegative offsets. This audit checks the counted trace, not all the
literal equations or the root-to-family bridge in Lean.

Run after generating `donors.jsonl` and `ranges.json` as in
[NEXT-REPAIR.md](NEXT-REPAIR.md):

```sh
node guarded-offset-regression.cjs "$bb6"
node guarded-offset-replay.cjs "$bb6" donors.jsonl ranges.json
```

The regression exercised 31,110 literal moves with two even increments,
5,523 prepared terminal replies stable under those increments, and
609 chosen accelerated steps across the six model core types. It also
identified 1,602 disappearing-width tests for which this argument
does not apply. None of these prepared terminal replies are blank
halts.

The imported `H452Rooted2592AnchorReadout.olean` was audited with Lean
4.36.0-rc2: `blankH452Scale2592Readout` uses only `propext`,
`Classical.choice`, and `Quot.sound`. The built object's SHA-256 was
`25c48dc9d99be82363141c93612cfbe9dd8fe05984daeeb66fbee21e68ebcd18`.

Three reusable Lean rules in `H452OrdinaryOffsetReadout.lean` preserve
the same symbolic surplus across an ordinary span: one for inherited
rails and one for the original head after it retires. Both require
the lower representative itself to pay the whole debit. A third rule
derives that a retained rail has even surplus over any even lower
bound after a paid span. Lean checked all three with `propext` and
`Quot.sound` only.

An exploratory counted continuation shows why the proposed scale-2594
packet is **not** yet a return to the ordinary cycle: its head does not
pay the first ordinary charge. In the first same-scale bridge, the
prepared packet kept its 1,296 words, spent exactly four times the
depth unit at depths 1 through 1,293, and still had a head too small
for an ordinary return. The following bridge reaches scale 2604 with
1,301 words and another failed head guard. These prepared checkpoints
are not a proof of future closure.

The next prepared bridge shrinks from scale 2604 (1,301 words) to
2598 (1,298 words). The counted ordinary recurrence then pays eight
returns. Its next guard failure at scale 2614 comes from depth 1294,
not the head. This rules out simply assuming every prepared recovery
raises the packet's scale, even along this candidate trace.

To reproduce the post-repair counted exploration:
```sh
node check-post-repair-donors.cjs "$bb6" donors.jsonl 3
```

`H452ExposedOffsetReadout.lean` checks how the 15 source-based exposed
lower bounds carry through a paid ordinary span on the very same tape.
The optional `--with-exposed` build then proves
`blankH452MarkedThrough2592Exposed`, putting all fifteen lower
bounds on the same actual scale-2592 witness. Verifying the next
machine path is separate.

Two more generic Lean rules, in `H452ExactBankAfterOrdinary.lean`,
join the exact protected-bank and front-bank readouts to the same
verified ordinary span. The companion arithmetic audit reproduced
1,279 exact widths of the proposed scale-2592 packet and verified
that its other 16 widths are above the indicated floors by even
amounts. That checks the arithmetic, not the claimed reachability
of the proposed complete packet.

```sh
python3 check-2592-width-bands.py "$marked_fixture_tools" "$ordinary2" donors.jsonl ranges.json
```

## Kernel-checked symbolic rules

`H452SymbolicLiteral.lean` checks symbolic literal moves in all five
macro modes against the pinned source. Each variable contributes an
arbitrary even nonnegative amount. The checker refuses to erase a
tagged width at a zero boundary instead of testing one representative.
`H452SymbolicCore.lean` checks both accelerated B-core types under
a paid lower representative and composes chosen literal and core
steps. `literal_sound`, `core_sound`, and `replay_sound` use only
`propext`, `Classical.choice`, and `Quot.sound`. The interpreter
is general; its existence alone does not certify the prepared path.

The optional `--with-bands` build gives the exact 785 protected and
347 front widths and the 15 exposed lower bounds on the **same**
rooted scale-2592 witness. It also checks the separately exported
result that each of those 15 exposed widths is its decimal lower
representative plus a nonnegative even surplus. This is still a
statement about the existing checkpoint, not a proof of the repair.

The counted tagged comparison can be continued across the three
following prepared bridges to scale 2598. It accepts 2,617,393
chosen calls, including a few A/F compressions (which are **not**
covered by the symbolic B-core Lean interpreter). The sixteen
surpluses have the same final depth map as at scale 2594.

```sh
node check-post-repair-donors.cjs "$bb6" donors.jsonl 3 all-donors.jsonl
node guarded-offset-replay.cjs "$bb6" all-donors.jsonl ranges.json 5
```

Two generated slices were replayed by Lean's kernel on full symbolic
packets: the first 25 counted calls (129 macros), and calls 4801–4840
around the first payload-sensitive boundary (40 calls including two
checked B cores). Both theorems quantify over every assignment of the
16 independent even increments. Their input cases are still
prepared; reaching the entry and composing all slices is separate.

```sh
node emit-symbolic-slice.cjs "$bb6" donors.jsonl ranges.json 0 25 RepairInitial > H452SymbolicInitial25.lean
node emit-symbolic-slice.cjs "$bb6" donors.jsonl ranges.json 4801 4841 RepairActive > H452SymbolicActive40.lean
```

Compile those generated files with the same pinned `LEAN_PATH` as
`H452SymbolicCore`. They print their axiom dependencies.

The `--with-head` build includes the original retired head as the
sixteenth even-surplus width (physical depth 1148). The protected
and front exact readouts and the exposed lower readouts still refer
to that one authenticated witness. The tail-recursive replay wrapper
also checks the same semantics in `replayTail_sound`; set
`H452_USE_ACC=1` when generating a larger slice.

## Composed symbolic prefix

Lean also checked calls 0–4800 as one prepared symbolic tranche
and joined its exact output to the checked 40-call payload-sensitive
tranche. The result `h452RepairThrough4841Symbolic` covers 4,841
consecutive calls for every assignment, after its stated start
configuration. It is not yet a statement about the blank run.

```sh
node emit-symbolic-slice.cjs "$bb6" donors.jsonl ranges.json 0 4801 RepairToActive > H452SymbolicToActive.lean
```

Compile `H452SymbolicToActive` and `H452SymbolicActive40`, then
`H452SymbolicJoined4841`. Its imported tranches meet by definitional
equality, not approximate comparison of prepared tapes.

## Whole fifth repair, executable comparison

Running the compiled Lean interpreter (not a kernel replay theorem)
on the entire prepared symbolic repair accepted all 215,510 calls
and exactly matched the independent JavaScript final tape, surviving
variables, and macro clock. The elapsed macro count is about
2.009891051079 × 10^782. This checks compatibility of the
two implementations, not blank reachability or the all-time result.

```sh
H452_USE_JSON=1 node emit-symbolic-slice.cjs "$bb6" donors.jsonl ranges.json 0 215510 RepairFullCandidate > symbolic-full.json
lean --run run-symbolic-json.lean symbolic-full.json
```

The remaining suffix after call 4,841 is split into 44 generated,
contiguous kernel-check candidates (no pre-claimed successes).
Each candidate uses the same tail-recursive proof checker and names
its input and output explicitly. `emit-symbolic-join.py` joins any
completed prefix by exact Lean equality. 

The checked 4,841-call prefix has since been joined to another 500
symbolic calls, giving `h452RepairThrough5341Symbolic` on the same
prepared seed. The new exact boundary is independently generated:

```sh
node emit-symbolic-slice.cjs "$bb6" donors.jsonl ranges.json 4841 5341 RepairNext500 > H452SymbolicNext500.lean
```

The inherited suffix has a simple candidate ledger even where the
front grows or shrinks. The prepared replay shows debits of 3, 4,
22, and 10 times the depth unit on successive repairs, with each
hold covering at least the first 1,145 depths. Across all four,
the effect is exactly a debit of `39*4^d` at each retained depth
`1 ≤ d ≤ 1145`. It does not show that those payments can continue
forever. `analyze-repair-debits.py all-donors.jsonl` reproduces the
numerical check, and `symbolicSuffixDebitOfCheck` is the Lean rule
that removes any dependence on the surplus when two symbolic
widths have the same variable list.

## The blank-root symbolic seed

Lean theorem `blankH452HasSymbolicSeed` now puts the actual
scale-2592 configuration in the symbolic family. The statement
chooses one assignment of the sixteen even surpluses and one
authentic blank-root clock; it fixes every other width exactly.
No measured absolute clock is substituted. To combine with the
prepared-prefix certificates, the generated start packet still
needs to be checked equal to this rooted symbolic seed.

The first prepared repair's endpoint ledger is also checked in
Lean: `h452FifthPreparedDebit` accounts for a debit of `3*4^d`
at all 1,145 old depths, for every assignment. This arithmetic
statement does not assert reachability of the endpoint.

```sh
python3 emit-symbolic-debit.py symbolic-full.json 3 1145 > H452SymbolicFifthPreparedDebit.lean
```
