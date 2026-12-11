# F321: the first mixed origin of the adjacent g=8 arm

**No blank-tape verdict.** This follows the higher phase-two `g=8`
adjacent arm of the older G12 route. The
[complementary proof](F321-G12-COMPLEMENT.md) already excluded an earlier
High-only interval to either immediate parent. Here the earlier
interval has the shape `H^r F H^g`: the `g` in this document is the
final High length of that *earlier* interval, not the fixed adjacent
length 8.

## All-index results

The adjacent anchor `(b,2)` has `b+2=4V`. Its exact odd part satisfies
`V=1 mod 8`, `V=5 mod 7`, and `V=0 mod 3`. These residues follow from
the exact reset equations, with no bound on the index j.

- **Far parent:** Lean rules out every `H^r F H^g` interval from either
  reset phase, even before requiring its start to be authentic. That
  parent has shifted second counter `3V−1`. Its forced first High
  depth is `r=h−1` in phase 1. The exact two equations put its last
  shifted second counter between incompatible bounds for `g≤10`
  and `g≥11`.
- **Middle parent:** A genuine earlier reset can only have `r=h−2`.
  At `r=h−1`, the initial phase would have to be 1. Authentic reset
  residues leave only `g=4` or `g=10`, and the ledger contradicts
  both modulo 7.
- **Lower depth still open:** Phase 1 requires `g≥11` and
  `g=11 mod 24` or `g=5 mod 8`; when `g=1 mod 3` it also requires
  `g=5 mod 7`. Phase 2 requires `g≥8`, `g=0 mod 4`, and excludes
  `g=4 mod 16` at even j or `g=12 mod 16` at odd j. When
  `g=1 mod 3` it additionally requires `g=0 mod 7`.

The exact lower ledger is

    (3·2^g+1) · 194889330376768 · Z = D · 2^h + W,

    D = 389854770659584 (phase 1), or 584744101036352 (phase 2),
    W = 146176511579199h + 194889330376768(3g+24) + 468535454679516.

Lean applies the earlier moving-modulus proof to both phases:
with B=3^floor(h/g)·W, a valid path requires
`3·2^g+1 ≤ D(B+D)+B`. Since g<h and W is linear, this implies
square-root-scale growth of g. The checked theorem is the exact
inequality, not a sampled bound.

For j divisible by 4, the adjacent anchor has `V=1 mod 32`.
`nineG12AdjacentEightOneFarAtFour` then excludes the phase-one
`g=11` case entirely: its proposed reset would have first counter
16 mod 32, so its unique Equal predecessor would have forbidden odd
valuation. In the phase-two `g=8` case at those indices, the proposed
earlier reset cannot itself have a Far origin.

## Independent tests and what remains

The residue audit checks all 3,652 representative adjacent integrality
lifts from the earlier CRT audit. None of the higher phase-one lengths
survives the authentic reset mask, consistent with the separate
all-index Lean result. The lower ledger still has candidates. A
symbolic audit verifies exact integrality and guard inequalities for
these two **prepared segments**, without expanding the enormous 2^h:

| Earlier phase | Final High length | j | h |
|---|---:|---:|---:|
| 1 | 11 | 16777094724 | 541161967438236 |
| 2 | 8 | 59927607892 | 1933024920185244 |

`eightLowerOneFarPreparedThroughMiddle` reconstructs the exact
counter run from such prepared inputs through the Middle step.
Both displayed indices are divisible by 4. The stronger Lean result
rules out the phase-one sample's prepared start from blank. It rules
out a Far origin of the phase-two sample's start, but not a Middle
origin. Neither sample is a blank-tape halt witness. Other indices and
other mixed histories remain open.

## Reproduce

    bash recheck-f321-g12-older.sh
    node f321-g12-adjacent-eight-onefar-audit.cjs
    node f321-g12-adjacent-eight-onefar-prepared-audit.cjs

The raw table and the exact counter semantics are unchanged.
