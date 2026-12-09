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
