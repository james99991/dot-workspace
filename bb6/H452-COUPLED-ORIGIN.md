# H452: coupled, exact chronology of the repeating halt arm

H452 (community group 452) is
`1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`. Let `P=1110110` and
`W=1011001`. Left words include the head and both sides are read outward.
This concerns **one arm** of the halt gate, not a blank-tape decision.

For an authentic C gate with tape `G | W^(n+1) S`, one of these is necessary:

* There is an earlier authentic C at `P^(n+1) G | S`, exactly `7(n+1)`
  defined steps before that gate.
* For some `1 ≤ j < n+1`, there is an earlier authentic A0 with
  `010110 P^(j−1) G | 10100001 W^(n−j) S`, exactly `13+7j` defined
  steps before that gate.

The earlier A0 tape is determined by the original C tape and `j`. In
particular, the two tails in the prior [fixed cylinder](H452-SHORT-RAIL.md)
cannot be chosen independently. The same index `j` counts added left
blocks and removed right blocks. Every predecessor in either alternative
is on the blank run; the statements do not presume that a gate is reached.

The proof is induction on the literal seven-move transfers. Each consumes
exactly one left block and prepends one right block, while preserving the
full farther half-tapes. The short fork is followed back to its seven-move
A0 entrance; its left and right transfers are also exact. See
`BB6.H452.CoupledOrigin.coupledRailOrigin` in `H452CoupledOrigin.lean`.
Replay with `bash bb6/recheck-h452-short-rail.sh` (Lean 4.36.0-rc2).
A separate sparse-set implementation compared the full prepared tape
at each of three boundaries on 3,072 paths over 179,712 primitive moves.

The exact coupled search now targets the A0 language with the additional
left block word and remaining right blocks. Exact backward experiments
close the two three-leading-one variants at `j=1,2` in the literal model;
they do not close all `j` or the two-leading-one variants. Ordinary
direction-accelerated regular saturation over all `j` had not stabilized
after 100 passes, and simple state merging either added an observed blank-run
configuration or exhausted its state budget. These are diagnostics, not
exclusions from blank. The unbounded conclusion above is the stated
necessary ancestry, not success of that saturation.
