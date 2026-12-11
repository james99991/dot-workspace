# F368: an inductive nine-state right-tape language

Exact table: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
No blank-tape halt or nonhalt verdict.

At the seven-move authentic blank entry and every later successful
normalized return, the right tape through its last one is `101`
followed by tokens `01`, `101`, and `1101`. Two `1101` tokens must
be separated by a `01`; `101` does not reset that flag. There is no
fixed bound on the number of tokens. The Lean theorem
`acceptedTokenWord` equates this grammar with the following DFA (0
start; 4 and 8 accept):

| State | Read 0 | Read 1 |
| --- | ---: | ---: |
| 0 | 1 | 2 |
| 1 | 1 | 1 |
| 2 | 3 | 1 |
| 3 | 1 | 4 |
| 4 | 3 | 5 |
| 5 | 3 | 6 |
| 6 | 7 | 1 |
| 7 | 1 | 8 |
| 8 | 3 | 6 |

## Closure from the real blank tape

The right sweep removes `1v` pairs. At the delimiter, the remaining
finite word is empty or starts 0. Only DFA states 5 and 6 can accept
a remainder starting 0 after reading a prefix of such pairs. After
that zero their states are 3 and 7. The continuation language from 7
is included in the continuation language from 3.

On the left sweep, a new bank starts with zero. Its first consumed
packet (if any) therefore pushes P=`101`; later packets can push P or
Q=`011`. The output prefixes allowed by the F or normalized B exits
are P, P(P|Q)*P, 10P, 10P(P|Q)*P, and 1Q(P|Q)*P. They put the DFA in
accepting state 4 or 8. Both go to 3 on the first old zero, so either
can take any old delimiter remainder. The explicit proof
`outerDfaTotal` gives either a D1 stop or a positive-time normalized
return into this language, and `blankRightDfa` supplies the exact
blank entry. D1 is still possible on other tapes in this right class.

## What this buys for the seam problem

The penultimate scanned right pair's data bit is always zero
(`penultimateZero`), so the first deposited digit is always one. The next pair starts
with zero, hence the first D packet is necessarily `010`;
`firstPacketP` checks the resulting three defined moves to the
ordinary P mode, with no possible early F or D1 exit.
This removes an earlier *assumed* right-side guard; it is no longer
an empirical condition. Two internal data ones separated by fewer
than two data zeros drive the DFA into its sink
(`noCrowdedData`) as soon as the next pair starter is read. In
particular, the deposited digit bank at head zero avoids both
`00` and `010`; at head one omit its distinguished final zero
before making that statement.

`firstPAdaptor` and `noPAdaptor` expose a packet-level description:
after the initial P, the right scan reads `01` and `1101` blocks as
data `0` and `10` until the next separator P. That separator leaves
its `01` and the complete farther suffix intact. If it never occurs,
the last pending starter draws a virtual data zero and zero delimiter.
This is a route to a token-level return relation instead of a larger
bit-level DFA.

## Independent tests and surviving counterexamples

The audit compares full literal tapes against the model on 26,112
prepared inputs admitted by the DFA, including 3,742 stops. At every
successful output the right language is preserved. It also checks
the old 73,000-return blank diagnostic prefix, including all 310
wide entrances; this is not a bound for the theorem.

The old 38-, 65-, and 85-move prepared sources are excluded by the
new right language. The following still pass the indicated stronger
entry tests and reach D1, independently replayed and Lean-checked:

| Prepared input (head 0) | Stronger entry test passed | Defined moves before D1 |
| --- | --- | ---: |
| L=`1`, R=`1010111010101101` | right DFA and prior pair/seam guards | 69 |
| L=`10101`, R=`101011101010101110101011101` | also residual bank begins 101 after stripping complete groups for a seam, and left ends 0101 | 171 |
| Empty L, R=`101011010110101101` | same strongest tested class | 115 |

At move 27 of the 69-move case, L becomes `101011`, breaking the
single-seam left shape. In the 115-move case, returns occur at moves
19, 46, and 73. The left stays empty at 19, becomes `10101` at 46,
and then becomes `1010110101` at 73. The right invariant survives
through the returns. The additional residual-bank and left-ending tests are **observed**
on the diagnostic blank prefix, not proved invariants. Even requiring
the longer observed right prefix `101011101011101` at each initial
single-seam entrance only removes the two-episode counterexamples
from the bounded search. The 115-move prepared input starts with
empty left, so it still passes this stronger test. A surviving
counterexample is prepared, not a proof of blank reachability.

Intersecting the reversed nine-state language before determinization
kept the blank seed in six descending safety layers (75,655 states
at layer six); layer seven hit the 180,000-state determinization cap.
The stronger left hypotheses did not produce a fixed point either.
The remaining work is to connect newly deposited right-derived tokens
to the inherited left seam along authentic returns.

```sh
LEAN=/path/to/lean bash bb6/recheck-f368-right-language.sh
```
