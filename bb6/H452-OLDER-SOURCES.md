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

## All-length fork reduction

`H452ForkPump.lean` improves the fork arm without automaton-state growth.
Let `P_n = (100)^(n+1) 0 R`. The fork at depth n is
`C0: 00 W | 0 P_n`. Its complete inverse stencil either:

1. Finds `C0: 001 X | 10 P_n` five moves earlier (`W = 11 X)); or
2. If the next tile is `110`, removes it and grows the right bank by one
   `100`, giving the same fork at depth n+1 three moves earlier.

There is never an unbounded peel on a fixed tile word. The four finite
cylinder certificates cover both gate stems and both possible prefixes of
a positive odd run, excluding an endpoint with no tiles at every n>0.
Two more cylinders exclude the exceptional short route for the two-leading
stem at n=0. In particular there is **no terminal short-only route**.
The five- and three-move forward rules preserve arbitrary tails and give
the converse, not just a necessary-condition sieve.

`haltIffRelayOrExit`: the exact remaining blank reachability question is
now C0 on one of two **common left forms** `001 X`, paired with right
`100 R` (relay) or `10 (100)^(n+1) 0 R` (fork exit). For the second form,
`n=0` or the retained tile word is nonempty. The independent literal
replay checks 896 additional local transfer instances including n=1000.
No reachability of either exit has been established.

### A doubly unbounded exclusion inside the fork exit

The same closed DFA excludes the fork-exit family with n>0, a nonempty
retained word `(AB)^k` (A=`1110`, B=`110`), and the three-leading
gate `11100 (odd ones) 0`. It allows arbitrary outer tails and independently
arbitrary n and k. The right-bank reader loops at state 21 on another
reversed `100`; reading the first AB block reaches state 242, which
loops on another `1110110`. The two loops, gate parity, and trailing
padding use the already certified literal backward-closed set.
See `BB6.H452.AtomicDirect.noForkDoublePump`.

As a diagnostic for what to try next, the existing DFA sees these positive
banks through just three states at tile boundaries: after an A or B from
the beginning it is at 148 or 8, respectively; 148 takes B to 242, 242
takes A to 148, and the other tile moves go to the sink 8. Only 242
accepts the whole three-leading gate family, and none of these states
accepts the whole two-leading gate family. This does not exclude other
words by this invariant and does not decide the original machine.
