# F321: go back through one more reset

**No blank-tape verdict.** Target group 88:
`1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`.

The [prior terminal-Far result](F321-G12-TERMINAL-FAR.md) forces
`H^(h−1) F H^9 F` on its higher, two-Far branch. Its phase-one
anchor (b) is 22 mod 24, excluding Equal. Here we trace the
alternative where that anchor was produced by a genuine Middle. A
Far that outputs second counter 1 is **not** a Middle. The
second proof below handles it separately and joins the two cases.

This follows the proof pattern of [Skelet #26](https://discuss.bbchallenge.org/t/skelet-26-and-15-do-not-halt-coq-proof/183):
move the proof obligation through the exceptional reset, preserving
its restrictive factor information. For F321 the factor is a
power-of-two ledger as in [Pomme's proof](https://github.com/google-deepmind/cryptids/blob/main/BusyBeaver/BB6/Pomme/NonHalt.lean),
rather than the trailing factor of Skelet #26. No tape replay cap is
used for the Lean claims.

## Middle predecessor: kernel-checked cuts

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

## Far-to-one predecessor: kernel-checked cuts

`phaseOneTwentyTwoParent` checks the literal counter transition:
a reachable anchor in the required residue comes either from a
Middle with odd gap or from `(x,3x+1)` by Far. In the latter case,
the same ledger gives `X=3V−2` and the stronger upper bound
`200Z<P`. High alone cannot reach this right counter from either
reset phase. A single Far between two High blocks forces initial
depth `h−1`, phase one. Its final High gap (g) would satisfy

    X = 2^g Q
    Q = Z + 3h + 3g + 33.

The physical bounds force `256Q<X<512Q`, so no such gap exists.
This excludes **every** one-Far history of this form, not just
particular gap lengths. Combining the Middle and Far cases,
`nineG12TerminalFarOlderParentNeedsFar` excludes High-only
ancestry for either genuine parent on classes 1 and 2 modulo 4.

## Two-Far histories of the Far-to-one predecessor

The guarded block proof also covers exactly two Far moves. The
first High depth must be `h−1` for either reset phase, independent
of both later gap lengths. An adjacent pair of Far moves would
require `64Q<X<128Q` on the only possible phase; there is no
power of two in that open interval for `X/Q`. For a separated
pair, the physical first-gap bound and exact quotient force
phase one and first gap 9. Then `Q>P` and `X<2P`, excluding
every positive final High gap. On either odd index class, a zero
final gap also fails: the final Far requires `V=0 mod 4`, while
the exact joined ledger requires `V=2 mod 4`.

This gives **at least three Far moves** on the older interval of
the Far-to-one branch for those two index classes, assuming the
interval starts at one of the two reset-shaped phases. See
`nineG12TerminalFarFromOlderFarNoTwo`. It does not impose that
bound on the alternate Middle branch.

The lower depth of the main G12 history, longer older histories,
and the remaining index classes still need work. No surviving
ancestry has been linked to the blank run.
