# F368: exact return to a right tape containing 11

**No blank-tape verdict.** Exact table:
`1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` (group 265).

Call an episode boundary *rich* when its right tape contains adjacent
ones. A return without adjacent ones on the right is *flat*. These
are classifications of the normalized, fused episode endpoints,
not all primitive A-state configurations.

## Lean results

- [FusedFlatRank.lean](F368FusedFlatRank.lean) checks that the first
  rich boundary is reached after exactly **28 defined moves** from
  blank. It is A0, with empty left and right `101011101`.
- At any finite certified entrance, a completed **flat** return
  discards a prefix of the **original** left tape whose last bit is
  1. This is stronger than erasing a prefix of newly deposited
  data: even the farthest occupied cell on the old left strictly
  decreases, when measured from the new head.
- There cannot be two consecutive flat outputs. F over QP, F over
  QQ, and B over QP all leave right 11. The remaining flat output
  is B over P, with head 0 and right prefix `10101`. Its next
  scan deposits at least three true pair digits. After the startup
  packet, the scan's old-left stream begins with `10`, which
  cannot begin the flat exit chain. Lean checks the exact
  stop-or-rich alternative in **at most two fused episodes**, not a
  finite simulation window.

The strict decrease has a separate proof: the only adjacency-free
right exit can use thin F connectors and final B/P, and it consumes
an even-length stream ending in 1. Reattaching the three boot bits
makes the last consumed bit sit at an even index. All even positions
of the deposited pair bank are zero, so this bit is strictly beyond
the bank. A flat return cannot be explained by changing the relative
head alone.

The [exact flat scanner continuation](F368-FLAT-WORD.md) certifies the raw consumed word, clock and minimum right length. It removes the remaining short-flat parent of the head-zero shortest-rich halt cylinder in the executable return model.

The [PQP origin proof](F368-PQP-ORIGIN.md) kernel-checks an unbounded-prefix left restriction when the exact right is `101011101`, ruling out several otherwise valid halt cylinders at these rich cuts.

## Use in the decision search

The [rich-only automata search](f368-rich-quotient.cjs) starts from
the exactly rooted 28-move cut. Its post-image retains rich outputs
and composes once through a flat output. Its hazard language includes
D1 in the first episode or in the second after a flat intermediate.
The independent literal audit exercises **504** flat outputs: 458
return to a rich boundary and 46 from prepared tapes reach D1 on the
next episode. The audit checks the occupied-left deletion and composed
clocks, not merely the right tags.

The automata do not yet close: two-sided continuation abstractions
still splice right tapes to incompatible inherited left tails.
For example at continuation depth 12 the search first invents
a prepared A0 state with left `10100010101` and right
`1010111010101101010101010101`. Its next exact rich return has
left `1010110100010101` and right `10101110101010101010101`, then
reaches D1. This is not a blank-witness path.

The [success-only predecessor engine](f368-success-preimage.cjs)
drops immediate hits and nonproductive transducer branches before
determinizing. It agrees with the older preimage method on the
checked languages. With the four Lean-derived tags it exhausts
all ancestors of the previously invented cut-24 precursor at
depth 12 and of the cut-8 halt cylinder with arbitrary farther
left at depth 3. It also excludes all halting words with right
`101011101`, head 0, and a left prefix `11` at depth 2,
and the exact continuation-depth-12 inventor at depth 7.
Broad families still exceed the cap, and widening
the full backward hazard can reintroduce a guarded blank-prefix word.
Those are findings about the executable model, not Lean proof of
the transducer implementation.

Next target: certify a closed family at rich cuts, with the one
possible flat intermediate already accounted for, or expand the
regular reverse cuts around the first invented richer tapes. No
increase in the ordinary blank-run cap is needed to use this
reduction. Run [the scoped checker](recheck-f368-fused-boundary.sh)
with pinned Lean v4.36.0-rc2.
