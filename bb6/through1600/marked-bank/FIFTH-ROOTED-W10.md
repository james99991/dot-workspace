# H452: the actual blank run passes the W10 exit

Machine: `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`.
This establishes a finite prefix, not a halt/nonhalt verdict.

The existing blank-tape proof reaches dispatch 43,159 of the
fifth repair. `blankH452ReachDigits86915` then checks the two
literal moves into the digit phase and all 1,136 base-four
digits, for 43,754 accelerated dispatches in that phase.
The proof carries the actual symbolic tape. It does not replace
it by the prepared model.

`blankH452ReachW10Exit86963` uses the exact stored head 9
(physical W10), checks the next widths pay both tall cores,
and then executes the 48-dispatch exit. The underlying W10 exit
accounts for two tall cores and 46 literal moves. Dispatch
counts are local to the fifth repair, not primitive TM steps.
The blank-reachability statements keep the macro clock
existential; the component lemmas retain exact clocks.

## Verification

With pinned Lean 4.36.0-rc2 and prebuilt dependencies on
`LEAN_PATH`, compile `H452CanonDigitLeanReach.lean` followed
by `H452CanonW10LeanReach.lean`. Both blank-rooted theorem
axiom reports are `[propext, Classical.choice, Quot.sound]`.

The earlier independent prepared replay is in
`audit-rooted-full-digit-proposal.cjs` and
`audit-w10-recent-prefix.cjs`. Unlike those model checks,
the two new Lean theorems use the existing authentic blank
configuration. The later guarded bridges still require exact
matching of the exposed tape at their entrances.
