# H452 fifth repair: a closed budget for the mixed digit phase

Scope: the two **prepared** fifth-repair examples at counted call 132805.
Neither example is asserted to be the authentic blank-tape configuration.
The method follows a proof pattern from [Skelet #17, Sections 2–4](https://arxiv.org/html/2407.02426v1):
use a numeral coordinate to price a whole block before checking how the
machine exits it. Here the numeral is base four, not Gray code.

Let a bank have stored right widths indexed from (i=0) (its current
head). A dispatch digit (m_t) funds a fee (16m_t4^{i-1-t}) on
a surviving rail at original index (i>t), and credits the terminal
rail by the same amount. The head leaves the bank. For (k) phases let
(b=min(k,i)) and let (P_b) be the value of the first (b)
digits in big-endian order. Then the accumulated fee or credit is
(16P_b4^{i-b}). At a rail that is promoted and used as a head
((i<k)), require odd stored width at least fee + 19. At any remaining
nonterminal rail require odd stored width at least fee + 1. The
terminal rail only needs oddness, provided (k) is shorter than the
bank. Stored width is physical width minus one.

The supplier of the digits is separate from the proof of paying them.
For the prepared examples the marked payload is (x=w-2), with (w)
the **physical** width at bank index (d=516). If (x<4^{d+2}),
then digit (t) is (lfloor x/4^{d+1-t}floormod4).
The one-pass script obtains that stream from the prepared input and
compares its budgets with the recorded counted replay; there is no
claim that an arbitrary bank pays the stream supplied by its marked rail.

The script checks both banks of 520 widths. In each, it verifies all
516 digits, with counts [153,8,8,347] for digits 0,1,2,3 and minimum
nonterminal slack 10 stored units. The streams differ and are checked
individually. The lowest slack includes the head threshold. The audit
agrees exactly with all 516 digit choices in the independent replay.

## Kernel check

The checker validates a proposed digit list, without assuming that
every bank follows the schedule of either example. Each step uses the
exact original-machine connector for the supplied digit and the
verified bank guards.

- `H452DigitClosedPrepay`: finite mixed iteration under paid budgets.
- `H452DigitPrefixDebit` and `H452DigitPrefixChecker`: the weighted
  prefix identity and a single-pass verification of the full entry bank.
- `H452DigitPrefixEndpoint` and `H452DigitPrefixClock`: closed
  surviving bank and clock. The weighted core-time term is
  `72 * digitPrefixValue ms * 4^(R.length-ms.length)`, with the
  literal-connector times added and `19 * ms.sum` subtracted.
- `H452DigitPrepayBase` / `H452DigitPrepayPlusFour`: both exact
  prepared input banks fund their own 516-digit schedule.
- `H452DigitAdvanceBase` / `H452DigitAdvancePlusFour`: original
  machine semantics, exact relative macro clock, and all four surviving
  stored right widths. Both end with stored head width 11 (physical W12).
  The theorem requires the indicated entry; it does not prove that the
  blank execution reaches it. No nonhalting inference follows.

All of these were checked with Lean 4.36.0-rc2; the named machine
results depend on `propext` and `Quot.sound` only. No GitHub Actions
verification of these particular results has been claimed.

To regenerate the two bank files from the counted-model prepared donor
files, set `DIGIT_INPUT` to an output prefix when running
`audit-payer-digit-prefix-prepay.cjs`. Its first argument is the
directory containing the model; the next three are the -2, +2, and +4
prepared-donor JSON files, followed by `132805 516 516`. Then run
`python emit-mixed-digit-prepay.py PREFIX-base.json PREFIX-plus4.json`.

## Sensitivity to the marked width

For a fixed other rail, if its cost is `residual + charge *
floor(x/place)`, it is paid exactly when `x < (floor((w-residual)/
charge)+1)*place`, provided `w >= residual`. Intersect these
ceilings; the retained mark itself pays its prefix and keeps its
remainder. In both prepared banks, the other widths fund the **whole**
admissible marked payload range, not only the two measured schedules:
even the all-3 schedule keeps minimum nonmarked slack 264 stored units,
at index 518. Only the marked width varies in this test. It is not a
claim that the authentic run reaches a bank with these other widths.
