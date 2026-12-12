# H452: exact backward gate and repeated-tile certificates

**No blank-tape verdict.** Exact table:
`1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA` (group 452).

The [existing literal reduction](H452Backward.lean) proved that blank
halting is equivalent to reaching B or E with the head-outward left
word `00 1^(odd positive) 0`, including the scanned cell. The right
side is unrestricted. That is the target of this new backward search.

## Why literal backward unfolding alone cannot finish

[H452GateCalendar.lean](H452GateCalendar.lean) gives an infinite prepared
ladder. Start at E with left `(011)^n 0010`, including the head, and
allow arbitrary farther-left and right tails. Each `011` is consumed by
the literal E0/C1/D1 cycle. The first target gate occurs at exactly
**3n defined moves**. The C visits have 1 at the head and immediately
left, so none matches the existing C clamps for head-zero cylinders
or the all-zero-left escape. The cumulative exact bad languages strictly
grow from depth `3n` to depth `3n+3` for every n. None of these tapes
is asserted reachable from blank.

## What was accelerated

- [H452GatePreimage.lean](H452GatePreimage.lean) proves exact one-step
  left and right reader constructions on arbitrary finite tape words.
  It also gives a kernel-checked interface: a family of backward-closed
  readers covering the exact gate and excluding the blank seed suffices
  for nonhalting. Any smaller domain used by the certificate must be
  proved to cover reachable tapes. No such certificate is supplied here.
- [H452DirectionalStar.lean](H452DirectionalStar.lean) certifies nine
  left-going cycles and three right-going rotations, with exact
  written bits. It proves literal tape and clock equations for any
  number of repetitions over arbitrary surrounding tails.
- [H452MixedTiles.lean](H452MixedTiles.lean) additionally certifies
  fourteen fixed loops that turn *inside* the consumed tile before
  exiting its far end in the original state. For example from A,
  `0110` is replaced by `1001` on a right-going tile in six defined
  moves; the two outside tapes are never inspected. The general
  repeat lemma applies without bounding the repetition count;
  append lemmas also cover arbitrary mixtures of same-direction tiles.

The [regular preimage implementation](h452-gate-preimage.cjs) and
[loop-star search](h452-left-loop-preimage.cjs) explore the backward
language. One symbolic round can now include arbitrarily many
repetitions of a selected loop, or an arbitrary mixture of admitted
same-direction tiles, not just another fixed number of primitive moves. The independent audit checks 972 one-step inputs
and 34,944 loop/preimage cases, plus 336 mixed-choice cases, including
zero padding. The executable
star transducers as a whole are not proved equivalent to Lean.

Exact primitive predecessor rounds with the certified C clamps exclude
blank through depth 105, then exceed the search cap. Small two-sided
widenings eventually spuriously admit blank. Directional and mixed-tile
star searches still grow and have not found a closed reader family.
The combined mixed-tile search reaches the DFA cap at round 14,
so this acceleration trades finite depth for language complexity.
The exact ladder explains why increasing only the primitive depth
could not solve this. The remaining issue is closure across transfers
that switch between the repeating tiles.

Reproduce with [the pinned checker](recheck-h452-gate-star.sh)
under Lean v4.36.0-rc2.
