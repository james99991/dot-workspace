# F368: an invariant on literal blank-rooted episode boundaries

**The blank-tape verdict is still open.** Exact machine (community
group 265) is `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
The undefined query is D1. The frontier here is an inductive
language, not a longer finite simulation.

## What is excluded

At every boundary on the exact buffered episode orbit started from
the seven-move blank cut, the tape is in the checked allowed
language, up to the harmless omission of exterior zeros. In
particular, **no such boundary** can be A0 with left side beginning
in one and right side
`P K^N A^(3m+2) P` for any `N,m≥0`, where `P=101`,
`K=011101`, and `A=01`. This is the entire final-`P`
prepared-halting family from the [birth and repair proof](F368-BIRTH-REPAIR.md),
including the zero-group case with this left entrance condition.
It is not a claim about arbitrary intermediate A configurations.

The root is literal, not a prepared simulation: `blankSeven`
connects the six-state table's all-zero initial tape to A0 with
zero left and `101` on the right. From an allowed anchor, the
kernel theorem `nextAnchor` computes a positive-time literal
episode and proves a disjunction: reaching D1, or returning to
another allowed A anchor. `authenticTrail` iterates the exact
return case for arbitrary finite numbers of visits unless literal
D1 is already reached. `fatalAbsentOnTrail` excludes the entire
family at those anchored visits. Neither theorem chooses between
an eventual halt and arbitrarily many returns.

The allowed language alone does not exclude D1. A0 with
left `011` and right `10101101` reaches D1 after 19 defined
moves. This is the shortest modeled allowed stop word
`10110101#0011`; its shortestness is an independent DFA check,
not required for the theorem. [ShortOrigin](F368ShortOrigin.lean)
extends the exact halt to any old left suffix after `011`,
then proves that **none of this second infinite family can
occur as the output of a successful allowed episode**. The
seed is not in this family either, so the exact blank-rooted
anchor sequence can also avoid the entire family. This
strengthens the previous prepared witness without deciding
the D1 alternative for the rest of the language.

## Proof layers and trust boundaries

1. [BufferedStep](F368BufferedStep.lean) checks every buffered
   bit command and composes their exact primitive clocks and
   full tape effects. [BufferedFrame](F368BufferedFrame.lean)
   preserves the right-tape language. Nine virtual zeros suffice
   to resolve the scanner; the packed checker supplies twelve.
2. [CanonicalPath](F368CanonicalPath.lean) connects a whole
   physical episode to a successful symbolic path, or to D1.
   Both cases of an implicit zero delimiter are handled: the
   last datum can also be implicit zero. The third start is for
   an explicit delimiter. These are exactly the three entry
   rows of the packed model. [BufferedTable](F368BufferedTable.lean)
   kernel-checks all supported outgoing rows and finish words.
3. [AllowedClosure](F368AllowedClosure.lean) proves that a
   successful path from an accepted 68-state input word has
   an output in the zero-padded same language. The independent
   subset certificate proves that this padding claim contains
   an actual accepted inner word, not just an accepting DFA
   bit obtained by computation. [CodeWords](F368CodeWords.lean)
   proves removing the padding preserves both physical tape
   halves and gives the unique canonical right representation.
4. [AuthenticAllowed](F368AuthenticAllowed.lean) assembles the
   literal closure and proves exact final-`P` rejection at all
   scales. The product computation skips a row only after the
   input reaches independently checked, rejecting sink state
   1 on the wire alphabet. No such row can lead to any accepted
   input; no successful allowed input was discarded.

The [independent audit](f368-authentic-allowed-audit.cjs) tests
regular-language closure with a separate forward-image
construction, finds and replays the prepared residual stop in
the primitive simulator, and records which delimiter starts
occur in the known authentic prefix. It independently verifies the
empty allowed predecessor language of the shortest-stop cylinder,
complementing the kernel-checked 313-row product. The proof files'
`#print axioms` outputs are checked by CI. No finite replay
or prepared tape substitutes for the blank-rooted theorem.

Next obligation: exclude or reach the residual D1 language
inside the allowed invariant. The independently built residual
DFA has 113 states; proving any of its preimages reachable needs
new ancestry constraints. Enlarging the replay cap by itself
does not attack that question.


A separate [descending post-image experiment](f368-residual-peel.log)
takes successive exact successful images of the allowed language.
The shortest remaining encoded stop grows from 13 to 29 bytes
through seven images, but stops are still present and the eighth
image hits the configured determinization cap. The
[script](f368-residual-peel.cjs) checks inclusion at every layer.
These finite eliminations are diagnostic, not a forever
certificate for the full remaining stop region.

The independent [residual-origin split](f368-residual-origin.log)
partitions the 113-state stop language by when the read-only
scanner first sees its stop: 39 states for a stop on the first
old-left bit, 114 for a stop later in the old left, and empty
languages for bank-only or EOF-only stops. These DFA sizes
are for the parts, not a count of halting tapes. Both nonempty
parts survive all seven exact image descents. The smallest
seam example is `101011010101#01`. The [classifier script](f368-residual-origin.cjs)
checks pairwise disjointness and recombines the parts to the
original full stopping language. This is diagnostic work in
the compiled model, not an all-time exclusion of either part.
