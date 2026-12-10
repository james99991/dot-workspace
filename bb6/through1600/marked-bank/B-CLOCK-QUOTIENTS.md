# H452: normalized budget for the two accelerated B cores

`H452BClockQuotients.lean` verifies that the B core's executable
budget test, on the proper tape shape, is an oddness test on the
stored counts plus a lower bound on each nonterminal reserve.
The index here is from the head outward, unlike the depth used
for the ordinary donor bank. For stored width `b` at index `i`
the reserve is `floor((b-1)/4^i)`. The first core charges four
units, the short core charges two. The last width does not pay:
it receives the same fee. Lean checks the quotient update
before applying the separate extra unit on the first output
width. These equalities and both directions of the guard
use only `propext` and `Quot.sound`.

An exact counted audit of the **prepared** fifth repair visits
215,510 calls. When the expected B-core geometry is present,
the quotient test agrees with the counted model:

| Core | Accepted | Rejected for insufficient funds | Rejected for odd physical widths |
| --- | ---: | ---: | ---: |
| Tall | 6,640 | 1,146 | 0 |
| Short | 4,230 | 798 | 0 |

The first rejected tall candidate, at call 42,762 (zero-based),
has reserve 3 at right rail index 1,145 in a sweep of 1,295 rails.
The first rejected short candidate is at call 42,796, at the same
rail index, with reserve 1. This identifies the first concrete
repair boundary where a proof must transition from the grouped
B rule to a different case. It does not imply a halt. The counted
path is not the authentic path unless separately linked; the
blank run is currently checked only through the opening of this
repair.

```sh
node audit-b-clock-quotients.cjs "$bb6" donors.jsonl ranges.json
```

Unlike [ordinary spans](ORDINARY-QUOTIENT-FORECAST.md), the whole
repair does not evolve on this vector alone. Literal transitions
move widths between the two tape sides, change indexing, or
merge words. Those branches still need exact transfer rules.
