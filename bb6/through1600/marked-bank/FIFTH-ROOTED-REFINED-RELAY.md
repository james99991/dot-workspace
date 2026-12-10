# H452: blank-rooted fifth repair through counted call 43,159

Pinned Lean 4.36.0-rc2 checks
`BB6.H452.Symbolic.CanonJoin.blankH452ReachPostpay43159`
in `H452CanonPostpayOpaqueReach.lean`. It starts with the existing
authentic blank-rooted checkpoint at 42,796, applies the verified
524,287 budget on that tape, and executes the entire already
checked 363-dispatch relay. This advances the prior blank-rooted
42,911 checkpoint by 248 counted calls. The actual bank retains
its symbolic surpluses. No prepared surrogate is substituted.

The relay has 341 literal stack moves and 22 tall cores. Its exact
stack clock is given by the imported `h452RootedPostpay363` theorem;
the new blank-rooted wrapper asserts reachability with an
existential clock, rather than evaluating an enormous elapsed
number. These counts are accelerated dispatches, not primitive
Turing machine transitions.

With Lean 4.36.0-rc2 and prebuilt dependencies on `LEAN_PATH`,
compile `H452CanonPostpayOpaqueReach.lean`. The axiom report for
`blankH452ReachPostpay43159` is
`[propext, Classical.choice, Quot.sound]`.

The next proof target is the exact digit-phase connection and W10
exit. This remains a finite prefix, not a halt/nonhalt verdict.
