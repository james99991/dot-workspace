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
`2 ≤ q < j`, the marked return subtracts exactly `17·4^d` from
the original width. This is the machine-level debit for **one** marked
return, not the nine-exception block's measured total debit. The same debit holds for the three nonzero-depth tail anchors, which
lose 68, 272, and 1088 cells, respectively. It agrees with the covered
widths in both counted fixtures.


## Ordinary-price convention and next-return checks

A retained word at depth `d` measured from W2 has ordinary price
`4^(d+1)`, not `4^d`. Its ordinary debit is therefore `14·4^d`,
and sufficient physical width for the conservative test is `19·4^d+2`.
On the measured 12→21 block, 8,344 of the 8,476 units come from
ordinary arcs and 132 from exceptions. The auditor reports the two
totals separately.

`h452ExposedPhysicalDonorReadout` certifies the exact outgoing
width on the 15 exposed slots. Separate source-width lemmas give
sufficient **31/36** newer quarter credits for payment/conservative
re-entry, and **17/18** for the two older shifted slots. These
are per-slot results, not a proof of the next return: head and
other inherited-word checks remain separate. The 22-credit
lower bound alone cannot imply the conservative next guard.

The next measured block, from rows 21 to 30, has the same nine
stage rates, the same 596 added words and the same total debit.
It matches through retained depth 1393. The second anchor near
the bottom has fallen to 7,089,762; the same unreplenished debit
would leave at most 209 further blocks with that word at least
two cells wide. This is again a finite conditional budget, not a
proof of the next branch. The third counted marked repair
connects scales 2^4682 and 2^4684.

## Composing the debit certificates

`h452OrdinarySuffixSpent` proves that any checked weak ordinary
interval of length `n` pays exactly `14n` units of `4^depth`
on its original right-aligned tail. The proof uses the paid
guard to establish addition, not a possibly saturated subtraction.
`bH452MarkedD2CompleteSuffixTransport` proves that the guarded
marked return pays 17 of those units on the youngest `j+1`
columns of the **actual input and output token tapes**. The two
relations can be composed at their shared right depths. They do
not cover the intervening non-marked exceptions.

A separate fitted forecast using only counted rows 10–27 (two
complete nine-event blocks) matches the held-out rows 28–36
word-for-word and in machine time. It independently produces the
previously documented prepared failure at 2^8320, at depth 1146,
after 30 rather than 146 ordinary returns. This is a forecast
conditional on repeating fitted branch transfers, not a proof of
reaching that input from blank.

```sh
python3 bb6/h452-frontier-phase-holdout.py PROJECTION_LEDGER.jsonl
```
