# F368: candidate exclusion of every stop at a short right border

Group 265: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
This is a candidate local-episode exclusion, **not an unconditional
blank-tape verdict**.

The target is the **whole stopping language** of the
[certified recognizer](F368-STOP-RECOGNIZER.md), restricted to a
canonical right half of at most 16 bits. There is no left-length,
stop-clock, or selected-literal-frame restriction. Starting from this
entire language, three nonempty predecessor layers grow a fixed
1,838-state forbidden DFA; the fourth adds nothing. The independent
model audit verifies exact predecessor inclusion, exact forward-image
exclusion, and containment of the seven-move blank cut in the allowed
complement.

The candidate Lean certificate combines older exclusions, the fixed
30-bit 19-move cone and the new border cone. There are 5,319
allowed-language agreement rows, 13,237 successful-return closure
rows, and 4,717 finite-product rows checking that the refined language
admits no stop with a canonical right length at most 16. The stop
recognizer is recoded as a copying transducer so the same checked
product machinery verifies disjointness. `smallStableReturns`
lifts the claim to an actual positive literal return at a stable
anchor with canonical right length at most 16.

Regenerate the decision data and run the pinned kernel:
~~~sh
node bb6/f368-recognized-all-border.cjs 16 -1
node bb6/f368-generate-stop-border.cjs audit
bash bb6/recheck-f368-stop-border.sh
~~~

Status: full numerical certificate and literal bridge are pending
independent CI. The standalone stop-graph adapter and right-width
recognition lemma passed local Lean kernel checks.

Separate unintegrated searches close all stops with left length at
most 4 (227 states), jointly right at most 20 and left at most 8
(864 states), and jointly right at most 24 and left at most 5
(678 states). Right lengths 17–24 with no left bound and left length
5 with no right bound still hit the determinization cap. The
missing obligation is an all-width invariant or an authentic stop
witness; this does not assert the blank run keeps a short right half.
