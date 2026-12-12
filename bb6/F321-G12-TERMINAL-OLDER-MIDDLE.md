# F321: go back through one more reset

**No blank-tape verdict.** Target group 88:
`1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`.

The [prior terminal-Far result](F321-G12-TERMINAL-FAR.md) forces
`H^(h−1) F H^9 F` on its higher, two-Far branch. Its phase-one
anchor (b) is 22 mod 24, excluding Equal. Here we trace the
alternative where that anchor was produced by a genuine Middle. A
Far that outputs second counter 1 is **not** a Middle and is not
ruled out by these results.

This follows the proof pattern of [Skelet #26](https://discuss.bbchallenge.org/t/skelet-26-and-15-do-not-halt-coq-proof/183):
move the proof obligation through the exceptional reset, preserving
its restrictive factor information. For F321 the factor is a
power-of-two ledger as in [Pomme's proof](https://github.com/google-deepmind/cryptids/blob/main/BusyBeaver/BB6/Pomme/NonHalt.lean),
rather than the trailing factor of Skelet #26. No tape replay cap is
used for the Lean claims.

## Kernel-checked cuts

Let `P=2^h`, `h=20892+32256j`, and write `W,Z` for the
previous terminal-Far ledger coordinates. For the older Middle input
`(x,d)`, set `V=x+2` and `X=d+3`. The two reset ledgers join as

    1537 Z + 3 W = 8P + 51
    4V + h + 18 = W + 512Z
    12V + Z + 3h + 3 = 8P.

Lean checks `13P/20 < V < 2P/3`, `P < 256Z`,
`V mod 8 = 2(j mod 4)`, `V = 0 mod 3`, and `X = 1 mod 3`.
These facts are derived directly from the prior guarded route and
the assumption of a genuine Middle in
`nineG12TerminalFarFromOlderMiddle`, not from a prepared tape.

- For either odd index class, no nonempty Far block can immediately
  precede the older Middle. A history consisting only of High from
  an authentic phase-one/two anchor is impossible on classes 1 and
  2 mod 4. In the other two classes that history is forced to start
  at phase one with exactly `h−2` High moves.
- On `j = 1 mod 4`, the higher one-Far history of the older Middle
  can only be `H^(h−1) F H^3` or `H^(h−1) F H^5`. To see why
  the gap cannot grow, the one-Far ledger has
  `3X+Q+3V=8P+3g+24`, `X=2^g Q`. Thus `Q≥Z>P/256`,
  but `X<2P`: in particular `g≤8` uniformly in the scale.
  Phase and authentic source residues leave only the two gaps.
- The gap-three anchor has first counter 8 mod 24, so an authentic
  predecessor is forced to be Equal. Its first counter cannot be
  16 mod 32: the Equal input would then have a shifted coordinate
  with odd 2-adic valuation, impossible for an authentic even
  second counter. The gap-five anchor has first counter 6 mod 24,
  excluding Equal from every nonseed input.

The independent modular audit checks the combined periods of the
two divisibility tests within the `j0=35269` class. It finds 52
arithmetic completions for each gap in its own period. The new
Equal valuation cut removes 13 of the gap-three completions. The
first remaining lift indices are 49,472 (gap three) and 135,080
(gap five); satisfying these congruences is not a reachability proof.

    node f321-g12-terminal-older-middle-audit.cjs
    bash recheck-f321-g12-older.sh

The lower depth, words with more Far moves, the other index classes,
and the possible Far-to-phase-one predecessor still need work.
