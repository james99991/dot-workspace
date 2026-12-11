# F368: first-wide protection does not survive a latent separator

Exact table: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
No blank-tape halt or nonhalt verdict.

Let P = `101`, Q = `011`, K = QP = `011101`, and A = `01`. A
left digit b is the physical pair `0b`; words are read outward
from the head.

## Exact recovery from an aligned thin remainder

Thin A1 consumes the leading one digits and the next zero digit
at 12 moves each, prepending A for each. Thin A0 then consumes
one pair and reaches D0 in 14 or 16 moves, prepending K. The
subsequent D0 grammar handles arbitrary finite pair banks, not
just the freshly deposited banks:

| Digits | Defined moves | Right stamp |
|---|---:|---|
| `11b` | 8 or 10 | K |
| `100b` | 20 or 22 | K A |
| `101 1^a 0b` | 32+12a or 34+12a | K A^(a+2) |

The shorter time applies for b=1. These rows leave the unread
left and right unchanged. With implicit zero padding, Lean proves
the grammar always reaches its wide exit from a finite aligned
thin bank. The exit emits P before the stamps. In particular,
if a latent separator was introduced with right `P P K^g P S`,
the first wide entrance retains the marked P, preceded by at
least one K. That first right side is **not** of the dangerous
form `P A^(3j+2) P R`, for any j or R. This does not imply
safety of the next wide episode.

## Prepared counterexample with arbitrary older left

From thin A1 take left `1000100010001 U` and right
`1011 A^(3j+3)` through EOF, where j≥0 and U is arbitrary.

| Defined moves | Exact cut |
|---:|---|
| 15 | The latent branch fires, retaining the aligned remainder. |
| 44 | Wide A0, left `1U`, right `P K A² P A^(3j+3)`. |
| 71 | Wide A0, left `101011 U`, right `P K A^(3j+4)`. |

The protected separator is gone at move 71, but the left side now
contains adjacent `11`. The next scan discharges the whole fresh
bank, then D0 reads the packets `101` and `011`. Lean verifies
the first undefined transition is D1 after exactly **127+14j**
defined moves. If the original right is instead
`1011 A^(3j+3) P R` with arbitrary R, the same cuts hold with
the farther P and R retained, and the total is **125+14j**.

The EOF family needs no second inherited separator. It rules out
a proposed closure based solely on a paired remainder, one K
before the new separator, and immediate removal of that separator.
Neither family is known to be accessible from blank. The next
proof obligation is provenance of the latent source, or a stronger
joint condition on its inherited left and right words that excludes
the second-wide stop.

Independent literal replay checks 12,288 aligned-bank settings and
1,080 prepared halts, including both arbitrary-tail formulas.
Reproduce with:
```sh
LEAN=/path/to/lean bash bb6/recheck-f368-latent-halt.sh
```
