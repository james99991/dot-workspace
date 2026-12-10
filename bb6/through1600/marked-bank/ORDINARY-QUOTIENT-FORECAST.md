# Exact forecast of H452's ordinary branch

For an inherited physical width `w` at depth `d` from the right,
use `floor((w-2)/4^d)` as its reserve. With the parity and physical
floor checked separately, Lean proves that an ordinary return
requires at least 14 reserve units at every inherited width and
subtracts exactly 14. A sufficiently large donor that can take
one ordinary return then has a fresh head and an even, paid tail.
Each subsequent ordinary return adds a new reserve of exactly 3909.

`h452FreshOrdinaryIff` proves that a fresh donor can take exactly
the requested span of `n` ordinary returns if and only if

- `n ≤ 280`; and
- every original inherited reserve is at least `14*n`.

The same forecast applies after the first paid return from a large
repair output via `h452PaidOrdinaryIff`. The requirement of a *fresh*
head is not imposed on the repair output itself. In addition
`h452FreshOrdinaryOutput` gives the entire reserve vector after
a checked span: a front of `3909-14*i` for `0 ≤ i < n`, followed by
each old reserve reduced by `14*n`. These are kernel theorems
with only `propext`, `Classical.choice`, and `Quot.sound`.

The check `verify-ordinary-forecast.py old-donors.csv closure-ledger.jsonl`
reproduces both earlier/late 97-return spans and the later divergence
of 183 versus 281 (281 includes the first paid return from the repair
output), using the prepared comparisons in [MATCHED-REPAIR-PAIRS.md](MATCHED-REPAIR-PAIRS.md).
This takes ordinary projections out of the all-time proof burden.
It does **not** close the exceptional transitions selected at the
end of a span, nor decide whether the machine halts.

## Authentic opening through 500 repair calls

Lean also checked `blankH452ThroughContextNear500`, in
`H452ContextRootNear500.lean`. It extends the authentic scale-2592
starting witness by exactly 38,654,705,648 macro steps. Only the
first 37 left tokens (17 W widths) are needed to join this
certificate. Every deeper token is carried through exactly, with
no added assumptions. The checker uses only `propext`,
`Classical.choice`, and `Quot.sound`.

```sh
H452_USE_JSON=1 node emit-symbolic-slice.cjs "$bb6" donors.jsonl ranges.json 0 500 ContextNear500 > context-500.json
python3 emit-context-certificate.py context-500.json 37 ContextNear500 > H452ContextNear500.lean
python3 emit-context-root.py context-500.json 17 ContextNear500 > H452ContextRootNear500.lean
```

This is still a finite prefix inside the fifth repair.
