# H452: two exact C0 origins behind the mixed A0 entrance
Machine: `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA` (group 452).
Left strings include the current head; both sides are read away from it.

Write `W = U G = 11 X`, where `U` is any finite word over tiles
`1110` and `110`, and `G` is `1100` or `11100` followed by a positive
odd run of ones, then `0` and an arbitrary tail.

`BB6.H452.OlderSource.haltIffOlderSources` proves that H452 halts on blank
iff the blank run reaches either of these two C0 configurations:
* Relay: `001 X | 100 R`. Its three steps are C0, A1, F1, into the
  previous mixed A0 criterion, with both tails unchanged.
* Fork: `00 W | 01000 R`. Its single C0 step reaches that A0 criterion
  after inserting tile `110` at the front of the word.

The four inverse stencils check every possible predecessor. One alternative,
`000 (odd ones) 0 L | 01000 R` in C0, is excluded at every length
by the previous regular invariant: the odd-run loop is states 49, 36 and 19;
after the final zero it lands in state 19, which accepts every outer tail.
This is a proof about the authentic blank orbit, not a length cap. The
independent sparse-tape simulator also checks forward composition (including
F0) on prepared instances; those samples do not establish reachability.

## Search result and next step

Closing the entire fork by iterating literal inverse moves did not converge
in 32 rounds (781 C-mode DFA states for the two-leading guard and 767 for
the three-leading guard). Applying exact whole same-direction inverse
sweeps did not close it either; these reached the DFA construction cap by
round eight. Even relay with the tile word empty still grew: 738/661
C-mode states at round 31. None of these growth observations implies
halting or nonhalting. A useful next cut is to distinguish the exact
predecessor of C0 in the two families by its first controlled cell beyond
the turn, and transport a common symbolic relation over the revealed tiles,
rather than increasing the DFA cap.

Run `bash bb6/recheck-h452-atomic-direct.sh` (Lean 4.36.0-rc2).
