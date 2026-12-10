# The first 25 calls of the fifth H452 repair, from blank

Lean checked `BB6.H452.Symbolic.blankH452ThroughContext25`:
there exist an actual blank-run macro time `n ≥ 10^784` and an
assignment to the symbolic width offsets such that the machine is
at the displayed repair state at time `n + 129`. This composes
`blankH452HasSymbolicSeed` with the kernel-checked contextual replay.
The join compares just eight active W widths and the small initial
frame; the full untouched suffix remains an exact symbolic list,
not a new assumption. `#print axioms` reports only `propext`,
`Classical.choice`, and `Quot.sound`.

The source is `H452Context25.lean` and
`H452ContextRoot25.lean`. Reproduce the sources from the fixture
set out in [NEXT-REPAIR.md](NEXT-REPAIR.md):

```sh
H452_USE_JSON=1 node emit-symbolic-slice.cjs "$bb6" donors.jsonl ranges.json 0 25 Context25 > context-25.json
python3 emit-context-certificate.py context-25.json 19 Context25 > H452Context25.lean
python3 emit-context-root.py context-25.json 8 Context25 > H452ContextRoot25.lean
```

This reaches into the fifth repair from blank, but only through its
opening. A separately checked 500-call certificate still needs
its own numeric root join (or an exact longer continuation linked
to this one). The all-time return property remains open.

## A sharper way to compare repaired tapes

The raw widths at the paired early and late checkpoints in
[MATCHED-REPAIR-PAIRS.md](MATCHED-REPAIR-PAIRS.md) did not scale
by a simple affine expression. Their exact integer **reserve
quotients** often do match. At head-relative width index `i`,
take `floor((width-2)/4^d)` for that tape's depth `d` from the right.
The later tape has 757 more word widths. Compare at the same
head-relative index (different depths).

| Pair | Before repair, equal quotients from head | After repair, equal quotients from head |
| --- | ---: | --- |
| 1100→1094 vs 2614→2608 | 507 | 504 |
| 1288→1278 vs 2802→2792 | 601 | first 596 except index 103 |

Both deficient input words have 11 reserve units, at index 11
in the first pair and 600 in the second. In the second pair,
the exceptional output quotient at index 103 changes from
615,727,809 to 615,727,805; a much larger mismatch starts at
index 596. These are exact checks on the two earlier/late
pairs, **not** a universal repair identity; the later
checkpoints are prepared.

`H452ReserveBisimulation.lean` proves that two widths with
equal normalized reserves and at least two physical units
make the same arithmetic guard decision, regardless of depth
or remainder. The equality survives the same paid debit.
Parities, head guards, and the behavior of an exceptional
repair itself remain separate. This suggests using reserve
quotients for ordinary guard selection without requiring
literal equality of scaled tapes.

Reproduce the numeric comparison with
`python3 compare-normalized-reserves.py old-donors.csv closure-ledger.jsonl`.
