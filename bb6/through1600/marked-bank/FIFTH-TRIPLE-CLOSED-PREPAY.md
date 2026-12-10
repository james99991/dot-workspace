# H452: one-pass certificate for the 776-block prepared phase

The exact initial budget for a sequence of paid triple blocks can
be checked once, without rebuilding every intermediate right bank.
For a planned k repetitions, an original interior rail at depth d
must be odd and meet the following stored-width floor:

- If d < k, it will become the right head. It needs
  `16*4^d + 3`, which leaves at least 19 when that happens.
- Otherwise it stays in the bank throughout those repetitions.
  It needs `16*(4^d - 4^(d-k)) + 1` to stay positive after paying.
- The terminal rail only needs oddness, since it receives a credit.

Lean checks the pullback of each floor under a sweep and rebase,
proves the single-pass Boolean checker sound, and independently
certifies both prepared right banks for all 776 blocks. The clock
also has a closed form: if the initial bank has N rails, time plus
`11*k + 72*4^(N-k)` equals `72*4^N`. Neither prepared input
is asserted reachable from blank.

The former 776-block audit is now backed by a kernel check of its
exact input budgets, not by an unchecked assumption about them.

## The next phase reads the remaining base-four digits

Starting with q=11 after the 776 paid blocks, an independent audit
followed each marked width all the way to depth zero. For each of
the 516 blocks on each prepared tape, it chose 0–3 tall calls using
the high two-digit quotient, and independently compared the exact
counted trace, both full tapes, each duration, and the next digit.

Both had 153 zero-tall, 8 one-tall, 8 two-tall and 347 three-tall
blocks. The two trajectories disagreed on which blocks used one
versus two tall calls near the first fork and have different exact
macro clocks, despite matching the aggregate counts and ending
their digit phase at the same counted boundary (151,327).
The slide identity and the paid local routes explain the prepared
behavior; this is not a blank-tape proof or an all-time invariant.

Recreate the prepared bank input and compile the two checks:
```bash
node extract-triple-bank.cjs ../.. donor-minus2.json donor-plus2.json donor-plus4.json 94781 > banks.jsonl
python3 emit-triple-prepay.py banks.jsonl
# With the same imports and pinned Lean 4.36.0-rc2:
lean H452TriplePrepayBase.lean
lean H452TriplePrepayPlusFour.lean
```

Reproduce the conditional digit-phase experiment:
```bash
node audit-payer-digit-dispatch.cjs ../.. donor-minus2.json donor-plus2.json donor-plus4.json 132805 516 516
```

## The prepared runs return to the same scale, not the same tape

From call 151,327, each prepared tape reached another donor after
130,179 counted calls, again at scale `2^2594` and 1,296 left widths.
Compared with its own opening donor, each closing donor changed 1,295
physical widths. All 1,294 inherited reserve quotients decreased by
exactly four. In fact 1,293 inherited physical widths paid exactly
`4*4^depth`; the largest-depth inherited width retains an extra
remainder even though its quotient also drops by four. Both returned
banks have the same quotient vector and still have 149 differing
physical widths from one another. The minimum inherited reserve went
from 10 to 6, so this is not a closed cycle and cannot be treated as
indefinitely renewable without a different recovery rule.
