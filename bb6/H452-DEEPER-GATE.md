# H452: prune the right side of the C halt gate

**No blank-tape verdict.** Exact H452 group 452:
`1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`, F0 undefined.

The [earlier exact C gate](H452-GATE-RIGHT-PREFIX.md) needs left
`1100` or `11100` (including the head), followed by an odd, positive
run of ones and a terminating zero. The right (excluding the head)
begins with `10011`, `10110`, or `10111`. Split each left branch
into the one-one case and the case with at least three, with no
assumption about the farther tail.

The width-seven proof excludes `100111`, `101110`, `1011111`,
`1011000`, and `1011010` across all four left cases. It leaves five
right prefixes: `1001100`, `1001101`, `1011001`, `1011011`,
and `1011110`. The width-twelve generator proposes 63 of the 384
right prefixes for the `1100` arm and 21 for the `11100` arm.
Within each arm this list is the same for the one-one and longer
subcases. See the two verification jobs for proof status.

The discovery search has caps; **the proof does not**. The second
pass reconstructs complete sparse predecessor sets with no clamp
assumptions. The indexed checker verifies that each list of
predecessor indices supplies exactly the literal `back` result,
that all the indices are valid, and that no row matches the blank
configuration. Induction then rules out the excluded cylinders
at every primitive time. The final theorem also proves the reverse
direction of the gate criterion (a reachable tape in the narrower
gate still implies a halt). The remaining prefixes are not claims
of reachability. They are the next cases to attack.

```sh
bash bb6/recheck-h452-deep-gate.sh 7
bash bb6/recheck-h452-deep-gate.sh 12
```
