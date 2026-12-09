# The late repair's deep left reserve

`bH452GuardedD2ThroughLongGapTied` preserves an exact ancestry for the
actual left repair columns, in addition to the old right-side ancestry.
For second-cut index `q` with `11 ≤ q < j`, the strip column
`U[365 + (j−1−q)]` has twice its half-width equal to the raw donor at
index `q−1` minus `48 · 4^q + 1` (natural subtraction).
The intervening pre-cut, high/short, calibrated cut, and strip debits are
checked individually.

`h452StripRawTailPhysicalSharp` pulls the deep left repair guard all the
way back to the original physical D2 input: it is **exactly 17 quarter
credits** above the two-cell baseline, at raw index `r=q−1`, including
`r=10`. The current 15-quarter traversal guard does not imply it.
The theorem does not pay the separate right-hand exposed columns or
establish an invariant from blank. The inexpensive absolute tests on
the bottom are separate from the deep per-word test.

## Counted diagnostic, not a proof of recurrence

Starting with the official through-1644 certificate's final donor,
the mixed projected/counted ledger visits marked repair inputs at
scales `2^2298` and `2^3490`. The nine returns between them include
three shrinking scale changes. In that one measured block, the widths
at right-aligned depths 1 through 797 each lose `8476 · 4^depth`;
the last width stays 2. Compare corresponding projected packets using:

```sh
node bb6/h452-marked-tail-drift.cjs path/to/projection-ledger.jsonl 12 21
```

The measured block removes 33,904 cells from the depth-1 width, which
is 7,123,666 at the second input. If that same debit continued with
no replenishment, at most 210 further repetitions could preserve a
width of at least two there. This is a conditional budget calculation,
not a forecast of the machine's next exception or of a halt.
