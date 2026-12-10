# H452: exact marked rail and complete digit arithmetic

The authentic blank-root certificate through 42,911 counted calls
is unchanged by these auxiliary statements. The next interval
requires a bound on all of the other right widths as well.

`rootedActualPayerIndex` checks the stored width at index 1,136
of the authentic residual bank before the common postpay debit:
it is exactly `fifthExactPayerAt5008 - 16*h452Normalize33Reserve 1141`.
The unknown even tape surpluses do not enter that coordinate.

`patchedCanonicalDeepRel` checks that adding reserve to the
marked width before the transfer changes only index 1,136 in the
residual bank. The patched input and left-side guards are checked
for 732 aligned units. This is a way to bound the unmodified
indices, not an assertion that the blank machine ran on a patched
tape.

After the planned common debit of 4,128,752 at depth zero (scaled
by 4^i at depth i), `rootedTriplePayer769` and
`rootedTriplePayer770Fails` prove the exact marked width funds
769 triple-core rounds, but not a 770th triple round.
`rootedFullDigitsMarkResidual` verifies the arithmetic for all
1,136 digits (the 769 initial threes and 367 further digits).
After subtracting 16 times the digit-prefix value the marked
width is stored 9, or physical W10.
`rootedFullDigitCallCount` checks the 43,754 relative dispatches.
These are closed numeric statements and generic transport
lemmas, not the proof that the blank run takes every branch.

Recheck with pinned Lean 4.36.0-rc2 and prebuilt dependencies on
`LEAN_PATH`, compiling:
`H452CanonRootedResidualNextFast`, `H452CanonRootedPayerRead`,
`H452CanonLeft732`, `H452CanonOtherFloorBase`,
`H452CanonOtherFloorInput`, `H452CanonPatchGeometry`,
`H452TriplePointwise`, `H452DigitPointwise`,
`H452RootedTriplePayerArithmetic`, and `H452RootedFullDigits`.
The axiom printouts of the new theorems use only standard Lean
axioms.

## Other interior widths

`H452CanonOtherFloorTransport.lean` checks
`rootedOtherRailsFloor`: at the authentic residual bank before the
common postpay debit, every interior index i other than 1,136
has stored width at least `11993088*4^i+1`. The terminal width is
excluded because it receives a credit. The proof transports the
patched-input reserve through the checked canonical transfer and
uses the single-index patch relation to recover the original bank.
The axiom printout is `[propext, Classical.choice, Quot.sound]`.

The check does not itself execute the next relay. The separate
integration with the exact marked rail and guarded postpay proof
is required before advancing the blank-root frontier.
