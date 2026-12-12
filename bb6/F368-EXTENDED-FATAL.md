# F368: a second right separator can preserve or recreate the fatal pair

**No blank-tape verdict.** Exact table (BB(6) community group 265):
`1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`. The undefined query
is D1. All lengths below count defined primitive transitions
before the query.

Read both tapes head-outward. Set P=101, K=011101, A=01.
For prepared A0, old left `1L` with arbitrary suffix L, and right
`P K^N A^(3m+2) P A^j`, with N≥1 and m≥0:

| Right exponent | Exact stopping clock | What causes the stop |
| --- | ---: | --- |
| `j=3t` | `30N+30m+39+14t` | The extra triples are drained before the original fatal left strip is exposed. |
| `j=6t+1` | `30N+30m+95+84t` | A second adjacent pair is formed. The odd-parity repair clears that newer overlay, exposing the earlier fatal strip. |

[Lean](F368BirthRepair.lean) checks both formulae and the complete
end tapes with L symbolic. This reuses the already checked
[repair map](F368-BIRTH-REPAIR.md), not a new long run. In
particular, local repair of a newly formed pair is not sufficient
if the old left already carried another pair.

## An all-scale blank-rooted exclusion for j=1 and j=3

Both complete `j=1` and `j=3` families are **unreachable at the selected
successful episode boundaries** of the literal blank run. N=1, m=0
and empty L give real 125- and 83-move prepared stops respectively.
The prior allowed language admitted both. The new invariant excludes
both entire families.

The search works backward from the prepared halt language, in
the spirit of [Finite Automata Reduction](https://discuss.bbchallenge.org/t/decider-finite-automata-reduction/123).
A fixed 105-state forbidden superset closes under successful
predecessors in the existing 68-state allowed language.
[The generator](f368-generate-extended-fatal.cjs) leaves search
out of the trusted proof: Lean checks 258 rows relating the
114-state refined input language to the previous one, and 820
successful-episode product rows against the padding-aware
forbidden DFA. [The literal bridge](F368ExtendedFatal.lean)
starts at the checked seven-move blank cut, removes exterior
zeros without changing the represented tape, and shows every
successful selected endpoint stays outside the family. The
alternative of earlier D1 remains in the theorem. It does not
claim the family is absent from arbitrary intermediate A visits.

The independent [audit](f368-extended-fatal-audit.cjs) performs
forward and backward automata inclusion checks and replays
2,520 prepared examples, checking exact clocks, both tape
halves, and the undefined query after 931,140 total raw moves.
The separate wider attempts allowing all `j=3t` or `j=6t+1`
did not yield an invariant. For N=1, m=0 and empty L, the prepared
`j=6` and `j=7` stops (97 and 209 moves) still pass the refined
boundary language. Determining their origins, or closing a larger
repair-aware family, is the next obligation. No witness here starts from blank.

Recheck with pinned Lean 4.36.0-rc2:
~~~sh
LEAN=/path/to/lean bash bb6/recheck-f368-fused-boundary.sh
~~~
