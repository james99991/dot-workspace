# H452: exclude the positive pure-A three-leading fork bank

Machine: `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA` (group 452).
Left strings include the current head; both sides are read away from it.

In the [fork exit criterion](H452-OLDER-SOURCES.md), positive bank depth
gives C0 right `10 100100 R` after absorbing excess bank and the old
tail into R. Let A=`1110` and B=`110` denote the left tiles.

* Lean `peelAA`: if C0 has left `00110 A X` and right
  `(10)^d 100100 R`, d≥1, it came from C0 with left `00110 X` and right
  `(10)^(d+2) 100100 R` eight moves earlier. Small ordered cones close finite
  alternatives; the only nonlocal F1 alternative is excluded by a separate
  two-move inverse rule that removes each remaining right `10` and adds
  `11` to an A1 left rail. The endpoint and C0 side branches have exact
  finite certificates.
* Lean `noPositiveBThenAOrGate3`: that same F1 exclusion bars the left
  prefix `0010111` on all positive banks. This catches a **leading** B
  immediately followed by A or by the three-leading gate; it does not bar
  an arbitrary interior BA in a mixed word.
* Lean `noPositivePureA`: apply the AA peel any number of times, including
  across the A-shaped opening of the three-leading gate `11100`. This
  leaves `00110010` or `001100111` with right
  `(10)^(1+2j)100100 R`. The 295-state, six-mode regular certificate
  excludes both families, with independent j and arbitrary outer tails.
  The checker normalizes both zero paddings, verifies predecessor
  inclusion for every defined literal transition, and uses only the
  three already certified C0 clamps.

`BB6.H452.ForkAA.haltIffRestrictedFork` inserts both exclusions into
the exact whole halt equivalence. The relay, n=0, and remaining mixed and
two-leading paths are not decided. These are all-length exclusions, not
a blank-tape verdict. The independent literal replay checks 128 local
and 640 composed runs (28,800 literal moves). Run
`bash bb6/recheck-h452-atomic-direct.sh` with Lean 4.36.0-rc2.

## Literal clock and B-only follow-up

`BB6.H452.ForkAA.aaWalk` checks the eight exact primitive steps with both
tape tails arbitrary. It is the forward converse of the inverse AA peel.

For the three-leading gate, `BB6.H452.ForkBB.noPositiveTwoOrThreeB`
also excludes positive-bank fork exits with **exactly two or three B tiles
and no A tiles** in the retained word. A single B before a three-leading
gate is already covered by `noPositiveBThenAOrGate3`. The two new
families are checked by a common 1,084-state regular certificate rooted
in the exact literal transition table and the same three known C clamps.
The right bank is still arbitrarily large, the odd run has arbitrary
length, and the farther tails are unconstrained. This does not claim
coverage for four or more B tiles or for the two-leading gate.
