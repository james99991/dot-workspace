# H452 fifth repair: a candidate continuation through the marked width

**Status:** counted-model replay of a prepared lower proposal, not a proof
from blank. The checked blank-tape frontier is still call 42,796.
The already checked 363-call relay needs a formal proof of its
524,287-unit reserve at that frontier. The new mixed-phase plan needs
that link and a pointwise proof for the other authentic widths.

Start at the proposed call 43,161, two literal transitions after the
363-call relay. The 1,286-rail right bank has a marked interior width
at depth 1,136, with stored payload (width minus one)

`16 * 4^1136 - gap`, where `4^368 < gap < 4^369`.

For k rounds with three paid cores each, this width owes
`16 * (4^1136 - 4^(1136-k))`. The inequality permits 769 consecutive
three-core rounds and rules out the 770th *on this same route*.
The resulting index is 367 and the normalized quotient is 9,
so two, not three, cores are scheduled in the next round.

An independent counted replay matched both tapes and the exact clock
through all 769 rounds (to call 80,842) and all 367 base-four
digit rounds (to call 86,915). The 367 rounds have digit counts
7, 340, 7, and 13 for digits 0 through 3. The old marked width has
then reached the head: stored width 9, or physical W10.
This is too small for the 19-width re-entry guard. In prepared
replay it has two ordinary tall cores before a literal connector;
it is not a stop. The continuation must not use the W12 exit
from the older prepared branch without rechecking.

The proof can price the whole phase at entry. For any proposed digit
list with digits at most 3, at original rail index d the floor is at
most `16 * 4^d + 3`. Thus only the identified mark needs an exact
calculation if the stronger floor for the other real widths is
proved. At the mark, the sum of the weighted fees leaves stored
width 9. The rest can remain symbolic all the way through the
checked mixed-iteration theorem; there is no need to identify
actual blank surpluses with those of the prepared input.

Reproduce both model segments and their full tape/clock checks:

```bash
node audit-rooted-full-digit-proposal.cjs ../.. \
  fifth-repair-input/scale2592-proposal.jsonl \
  fifth-repair-input/uncertain-ranges.json
```
