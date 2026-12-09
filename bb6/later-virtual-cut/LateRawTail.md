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

## Whole marked repair from its source

The exposed strip now has an exact source rule too. The 14 mixed
controls have distinct digit offsets, but all those offsets cancel
against their own sweep slopes. The remaining zero-band word has
the same readout. For every exposed slot `i < 15`,
`2·U[364−i]+2 = A[j+i] − 4·4^(j+i) − 1` at the second cut.
The first 13 are funded from the newer original source; the last
two are funded by the existing older-bank guard.

`bH452MarkedD2CompleteReturn` proves one whole marked return,
including the exact donor tape, from the original guarded D2 machine
configuration. It takes 17 quarter credits across newer source
indices 10 through `j+11`, the absolute bottom width at least 70,
and the existing marked traversal guards. It requires no independently
supplied intermediate strip witness or separate repair funding
hypothesis. It does **not** show the blank run keeps meeting its
input guards, or that its output is in a family closed under future returns.

For retained deep deposits, the same theorem also certifies the physical
width across a marked return. At right-aligned depth `d=q+2` for
`11 ≤ q < j`, the marked return subtracts exactly `17·4^d` from
the original width. This is the machine-level debit for **one** marked
return, not the nine-exception block's measured total debit. It agrees
with every one of the 773 and 1,369 covered widths in the two counted
fixtures.
