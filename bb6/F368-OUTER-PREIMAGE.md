# F368: symbolic predecessor languages for normalized episodes

Exact table: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
No blank-tape verdict is established here.

This search works backward over regular languages on full tapes, not
over a window of fixed tape width. It accelerates over the checked
two-sweep representation; optionally it combines a whole thin phase
with the preceding outer return.

## Tape ordering and the finite transducer

Encode a normalized A tape as `reverse(R)#xL`, where both half tapes
are normally read from the head outward. An initial transducer state
copies the far right and guesses the first right-sweep delimiter. The
rest of that right segment must parse in reverse as `v1` pairs, have
at least two pairs, and its last data bit must be 0 (normal right starts
101). A valid guess is unique: another guess aligned to the head would
either be on a pair starter 1 or leave the true delimiter inside the
reverse pair chain. The right sweep deposits `0 !v` in the same order
the reverse reader sees the next data bit; the last deposit uses the
original head bit. This supplies the input to the left sweep without
storing or reversing a tape half.

The D0 reader buffers at most two pending bits and the last right
packet in reversed order. A consumed left packet pushes 101 (P) or
011 (Q) onto the right. The reader emits the old buffered packet
and holds the new one. On a stop it marks D1; on a normal return it
emits the new head marker and copies the unread left. The two fused
restarts in `F368EpisodePreimage.lean` are checked against the exact
zipper in Lean:

- F/P: 12 moves change the reversed top 101 to 10101, leaving a
  buffered 101 and feeding virtual `!b`.
- B/QQ: 12 moves replace the newer Q by P, keeping the older Q,
  and feed virtual `00`.

Other F/B exits remain nonthin in fused mode. Two virtual far-right
zeros suffice to make a delimiter explicit. At EOF the transducer
finishes on implicit left zeros. Extra zero padding does not change
the represented tape. The audit checks padding invariance over
each generated minimized automaton as well as against sample tapes.

## Exact symbolic search, not a proof of closure

Given a DFA for a tape language, the script specializes the transducer
to its state, includes transitions that reach D1, determinizes, and
minimizes. Beginning from the empty language this computes successive
bounded-*episode* halt sets, each containing tapes of **unbounded**
length. The new JS implementation and its DFA construction are
audited, not end-to-end certified in Lean. The check compares full
tapes (and stops) on 32,768 prepared configurations in each mode,
checks 8,192 tape/padding pairs per depth, and independently verifies
the shortest newly included stopping tapes against the literal table.

The plain outer-return version distinguishes nine layers, reaching a
67,206-state DFA. The fused version distinguishes five, reaching
26,955 states. The next determinization in each mode exceeds
the configured 180,000-state cap; the blank root is outside every
completed bounded layer. This is not a fixed point. Moreover the
unfused layers are intrinsically strict: the prepared left stencil
`(01)^n 11 L` at a thin A1 makes n alternating returns before its
last sweep halts after a further 12 moves. Lean verifies the
arbitrary-length literal composition and primitive clocks. Fusing
the thin episode removes that artificial source of layers.

## Checking a proposed inductive language

The same construction checks a DFA C by testing whether
`C intersect (D1 union preimage(not C))` is empty. It reports the
shortest leaving word and its actual successor. Use
`node bb6/f368-outer-preimage.cjs --candidate candidate.json` with
transition columns `0,1,#`, start state 0, and a Boolean array of
accepting states (`t` and `a` fields). A closed result would still
require an independent proof/certification of the exact transducer
and a blank bridge before reporting a verdict.

The left pair-or-single-seam guard from the last pass gives a
16-state DFA with head 0 and right prefix 1010. Adding the first
deposited digit 1 condition gives 23 states. Both contain the
normalized blank seed and fail the exact closure check: the shortest
words leave in 15 and 21 moves respectively. These are size-minimal
leaving words in this encoding, not globally minimal literal clocks.

Intersecting the strengthened 23-state guard with the three-episode
halt language gives a smaller prepared input: head 0, **empty left**,
right `1010011100101`. Its first two nonthin returns are at 21 and 42
defined moves and D1 is at 65. Unlike a counterexample starting with
a preexisting seam, this one starts empty and creates the seam later.
The first return loses the penultimate-pair condition; the next creates
the bad seam. Lean checks the literal 65-move stop and Node checks
the transitions independently. The same tape also has the proved
far-right suffix below. None of these tapes starts from blank.

## Authentic far-right invariant and an inductive-subset search

`F368RightEnd.outerEndTotal` proves that every successful full return
preserves the far-right terminal word **101** (last three bits through
the final 1, ignoring the infinite zeros beyond). At the right-sweep
delimiter either all three bits remain, the last two remain as 01, or
none remain. The first P packet repairs all three cases. Any later
left packet prepends bits; the B connector also preserves the repaired
ending. `blankEnd101` gives the exact seven-transition blank entry.
Thus this is an all-return invariant from blank, not an observed
finite suffix or an assumption on a prepared tape. It does not exclude
D1.

The checker also tries finding an inductive subset of the guarded
family (C) with this added suffix constraint. Each step retains
exactly those tapes in (C) whose next fused episode exits into the
previous retained language. A fixed point containing the blank seed
would be a candidate nonhalting certificate, even if unrestricted
backward languages never stabilize. The guarded determinization
discards states that cannot finish inside (C); the checked script
also reproduces each shortest excluded tape's trajectory out of the
class. The suffix restriction does not, by itself, close the family.

Reproduce with:
```sh
LEAN=/path/to/lean bash bb6/recheck-f368-outer-preimage.sh
```
