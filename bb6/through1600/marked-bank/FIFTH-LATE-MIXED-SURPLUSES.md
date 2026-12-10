# H452: reuse the mixed-digit bank without equating unknown widths

This is a continuation of the prepared model, not an assertion that
the blank machine reaches these cuts.

At prepared counted call 348,315 the 520 stored widths are exactly
`mixedPreparedBase` and the 516 decisions are exactly
`mixedScheduleBase`. The chosen schedule uses 153 zero-tall, 8
one-tall, 8 two-tall and 347 three-tall blocks. It reaches 366,837,
where the previously checked right bank has four widths and physical
W12 at its head.

In an independent comparison, even increments 2,4,…,32 start at right
indices d−2 of the 258,345 turn, for donor depths d=786,…,800 and
d=1147. They are the only differences at the mixed bank and have
moved to d−779, i.e. indices 7–21 and 368. The exact paying mark at
516 and the four final widths have no differences. This comparison
is a transport test, not a proof of the positions of symbolic offsets
on the authentic run.

Lean verifies the stronger conditional transfer in two pieces:

- `H452DigitSurplusLift.lean` checks that any fixed paid schedule
  still pays under nonnegative even additions on the right, with
  the exact same clock for an equal-length bank. If the suffix
  after dropping the schedule length is unchanged, the whole final
  right bank is unchanged. The left tape is allowed to incorporate
  the actual promoted widths.
- `H452MixedSurplusSplice.lean` applies this to the existing
  concrete 516-digit plan and the following tall exit. Thus the
  proof does not need equality of all 520 input rails: even offsets
  with an unchanged four-width suffix suffice. The following tall
  exit costs a further 4,589 stack macros.

```bash
node audit-late-mixed-surpluses.cjs ../.. \
  fifth-repair-input/scale2592-proposal.jsonl \
  fifth-repair-input/uncertain-ranges.json
```

With Lean 4.36.0-rc2 and prebuilt dependencies on `LEAN_PATH`,
compile `H452DigitSurplusLift.lean` followed by
`H452MixedSurplusSplice.lean`. No nonstandard axioms are used.
