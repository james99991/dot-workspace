# H452: maximal sweeps and the obstruction at direction changes

**No blank-tape verdict.** Exact table (BB(6) community group
452): `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`, undefined F0.

The [earlier gate-star work](H452-GATE-STAR.md) repeated tiles that
returned to their original mode. This pass instead reads a whole
left- or right-going sweep, including all control-mode changes,
before considering the next reversal.

## Checked sweep and turn interface

[Lean](H452MaximalSweep.lean) computes a maximal directional pass
on any finite input word. The trace is an exact sequence of
primitive moves with both untouched tape tails preserved. Beyond
the last represented cell there is at most one extra left move or
two extra right moves on zeros. A positive sweep either ends at an
undefined query or must reverse. The checked nonhalting interface
therefore lets an invariant close at turn boundaries, not at every
primitive configuration.

[Turn provenance](H452TurnProvenance.lean) computes the preceding
write visible immediately behind the new head. The only possible
left turns are A1 with a 1 immediately left, B0, or C1 with a 0
immediately left. The only possible right turns are A0, C0 or D0
with a 1 immediately right, or B1 with a 0 immediately right.
The initial all-zero A0 is a separate rightward seed. A terminal
F0 reached by a leftward sweep has a 0 immediately right.
A second checked interface restricts the invariant to these turn
shapes and the distinguished seed.

## Why exact turn saturation alone cannot settle it

[The turn ladder](H452TurnLadder.lean) is a family of prepared
halting tapes. A left-going D entrance on the tile `11000`
returns to D after 15 moves, placing `11011` at the front of the
other tape. One tile makes four genuine direction changes.
After any number n of tiles, the left cap `10010` reaches F0 in
six defined moves with two more changes. The proof leaves the
farther tails symbolic and verifies the 15n+6 clock and 4n+2
changes. It also starts a second version at a **genuine C0
right turn** inside the first tile: no exact halting trace from
that version can be represented by fewer than 4n+5 homogeneous
segments. Thus even a completely accurate finite-depth
turn-by-turn search cannot catch all prepared halts. Nothing in
this family is claimed to occur on the blank run.

The obstruction persists **after all four checked C clamps**.
[Lean](H452TurnClamps.lean) verifies that every primitive
prefix of the genuine-turn family avoids the three sparse C
patterns and the C blank-left escape pattern, for every n and
every choice of opaque tails. The cap step is protected by the
last written tile. For every budget k there is therefore a
prepared halt starting at a valid turn, staying outside these
clamps, with no halting trace expressible using k directional
segments. The assertion is about the four proved clamps; the
program's additional backward-expanded filter is separate.

## Independent search

[The executable](h452-direction-saturation.cjs) builds a single
finite preimage for all paths in one fixed direction, allowing
the mode to change within that path. The endpoint-only variant
requires the first actual turn or undefined query. A second
variant alternates separate left and right turn domains.
[The independent audit](h452-direction-saturation-audit.cjs)
checks 6,912 one-direction cases against primitive execution,
766 authentic turns in the initial 2,500 defined steps for domain
discrimination, and all 880 prepared ladders for exact tapes,
clocks and turn counts. Another 880 genuine-turn variants check
the clamp predicate at every primitive prefix. The NFA implementation itself is not a
Lean equivalence theorem.

At a 60,000-state determinization cap, exact alternating turn
preimages complete 34 one-pass rounds (17 ordered pairs) and
then exceed the cap, without accepting the blank seed. Testing
the known clamps and the turn-domain restriction did not close
the language. Widening at order 4 invented a protected
blank-prefix turn after five completed rounds: C0 after 182
defined moves, with all-zero left and right `10110110111101111`
(head outward, then zeros). That is a false alarm of the abstraction. Next use transfers that can turn
inside a tile, or a guard on the inherited tape that rules this
ladder and its analogues out; raising the turn cap will not be
a general solution.

~~~sh
LEAN=/path/to/lean bash bb6/recheck-h452-maximal-sweep.sh
node bb6/h452-direction-saturation-audit.cjs long
~~~
