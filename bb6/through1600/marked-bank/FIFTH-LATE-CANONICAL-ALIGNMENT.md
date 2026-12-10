# H452: two guarded local connectors before the later triple fold

The entry at 310,216 is on a prepared route. The lemmas check
transitions from their inputs, not blank-tape reachability.

- **60 counted dispatches:** `h452LateCanonicalSixty` uses cores
  at offsets 0, 19, and 30 and 57 original stack moves.
  From the narrow canonical exit on the left, its right bank
  prepends the first new deposit, and the old physical widths
  pay (or at the terminal receive) 28·4^i. With n old widths,
  the exact clock is 504·4^(n−1)+6. The guard checks the old
  bank's even physical widths and the 112-unit reserve on the
  suffix after the first old width.
- **15 counted dispatches:** `h452LateTripleAlignment15`
  uses one tall core and 14 original stack steps. It removes
  the first right width, which becomes the first left width
  minus 4. The surviving old right widths pay (or at the
  terminal receive) 16·4^i, counted from the surviving first
  width. The exact clock is 18·4^n−5 with n incoming widths.
  The original 14 steps are checked even if different prepared
  data would offer an optional acceleration midway.

The independent model audit reproduces both exact tape
transformations and clocks on the prepared tape, 256 synthetic
inputs to the first block, and 192 synthetic inputs to the
second. The resulting prepared cut at 310,291 is the existing
triple-fold input. These are local guarded transitions.

```bash
node audit-late-canonical-sixty.cjs ../.. \
  fifth-repair-input/scale2592-proposal.jsonl \
  fifth-repair-input/uncertain-ranges.json
node emit-late-canonical-sixty.cjs ../.. | cmp - H452LateCanonicalSixtyLiteral.lean
node emit-late-triple-alignment.cjs ../.. | cmp - H452LateTripleAlignmentLiteral.lean
```

`h452LateCanonicalTripleEntry75` composes both blocks. It uses
a single sufficient 176-unit reserve on the surviving tail, with
the stronger explicit head guards. For n incoming old widths,
its combined clock is 792·4^(n−1)+1. It is also conditional.
