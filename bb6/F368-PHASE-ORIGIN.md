# F368: symbolic closure test for separator and left-tape phase

Exact machine: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
No blank-tape halt or nonhalt verdict.

This tests a proposed language of **whole normalized wide tapes**
against the exact-episode transducer developed earlier. It is not
a fixed tape window. The candidates combine the established right
token language, the earlier left-pair/erasure guard, and a new
separator partition:

- No internal P.
- Right `P K^n P R`, n≥1, with empty left or the short seam `10101`.
- Right `P K A² P W R` with empty left.

Here A=`01`, W=`1101`, P=`101`, and K=AW=`011101`.
The two narrower variants also require the observed correlation
between left shape and exposed right prefix: the seed P has no
left; an empty or seam left has prefix P K; and a nonempty paired
left has prefix P A A W. The strict variant additionally restricts
the left digits: start with 1; separate zeros by at least two 1s;
and use either the digit word `11` or a word with an internal zero
and exactly three terminal 1s. These are **candidate** constraints,
not proved reachable invariants.

All four candidates include all 310 previously checked wide
entries and the normalized blank seed. The code computes five descending
layers of the largest subset retaining the candidate after a further
episode. The first through fifth strict-candidate DFA sizes are
371, 1,242, 4,284, 14,394, and 47,694. The sixth determinization
hits the 180,000-state cap. All completed layers retain the seed,
but every one is strictly smaller. Independent literal replays
check the counterexamples to closure. This is a negative search,
not a decision.

## Exact provenance of a prepared obstruction

The strict candidate's first exit is prepared A0, left `0101`,
right `101010111010101`. Its first return, in 31 moves, has left
`10101010101`, too many leading pairs for that candidate. Lean
checks that the same 31-move transition works with arbitrary old
left L: the output is a leading 1, three `01` pairs, and L, with
right `P K`.

There is a second exact return for every prepared alternating left
`(01)^n`. The two-wide-return clock is 8j+117, 8j+105, or 8j+103 for
n=3j, 3j+1, or 3j+2 respectively. The left becomes empty; the
right is `P K A K^(j+1) P A³` for residue zero, or
`P K^(j+2) P A³` for the other two residues. Thus simply allowing
a longer alternating seam does not complete the proposed partition:
one branch has a mixed prefix before a new separator. The Lean
kernel checks the quantified formulas; literal replay checks all
three residues.

A follow-up theorem absorbs the wider mixed-separator family. For
empty left and any old right tail S, write the input as
`P K A K^n P S`. With H=`K A³`, n=2m returns empty left and
`P K² H^m A S` in 56m+35 moves. For n=2m+1 it returns empty left
and `P K² A⁴ H^m A S` in 56m+89. The original separator disappears
in either case. Left alignment and delimiter guards are stated in
the exact Lean cuts.

A fourth candidate adds these two prepared shapes backed by the
exact returns. It still fails closure on a different first witness,
and its fifth retained layer has 48,350 states. The sixth again
hits the cap. This rules out the repaired partition, not symbolic
proofs in general.

The symbolic predecessor calculation finds **no** one-episode
predecessor *inside the strict candidate* for the prepared right
word `101010111010101`, regardless of the older left. It is safe
to excise that right word relative to this candidate and the seed.
Removing the first three predecessor-free right words does not
close the candidate: a later leaking seam has a concrete predecessor
within the remaining language. The calculation does not establish
nonreachability from blank unless the whole candidate closes.
The JS transducer still needs end-to-end certification for any
claimed result.

Reproduce with:
```sh
LEAN=/path/to/lean bash bb6/recheck-f368-phase-origin.sh
```
