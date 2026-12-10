# The canonical transfer preserves even surplus

Pinned Lean checks `h452CanonicalOutputEvenOffset`. Suppose the
canonical sweep starts from two aligned banks. Corresponding widths
in the larger bank have nonnegative even surplus; its left parameters
are at least as large. If the smaller bank pays both canonical budgets,
then every output rail in the larger bank is again an even increase
over the corresponding smaller output rail.

The proof verifies that the left budgets pay every deposit's eventual
age charge. It then transports the exact reserve arithmetic through
reversal, aging, and the sweep of the old right bank. It does not need
to guess individual extra widths. This means the checked lower-bound
model can fund the real fifth repair once its shape is identified.

The result is conditional: it does not yet link the actual blank-tape
state at call 5,008 to the canonical input, nor prove an all-time
invariant. It also does not preserve exact outcomes of later branch
tests. The prepared remainder experiment shows why the individual
critical rail must be read exactly rather than replaced by a bound.

Recheck `H452CanonBankOffset.lean` using pinned Lean 4.36.0-rc2 and the
same imports as `H452Normalize33Monotone`. Object SHA-256:
`c25489db2ef6b2fd057b502004e17d367f21fefc269325d872594452f4cce18a`. The output theorem depends only on
`[propext, Classical.choice, Quot.sound]`.

`H452CanonExactPayerClosed.lean` checks the candidate third old rail's
exact arithmetic separately. With the measured input value and 1,141
iterations, the reserve at output index 1143 is exactly 251. Under the
two later verified debit/relocation rules its reserve becomes 3 and
then 1 at index 1145. Each numerical theorem depends only on
`[propext, Quot.sound]`. This statement is about the value transported
by the canonical rule; the sweep's entry from blank remains separate.

The separate theorem `h452CanonicalThirdOldExact` reads this rail
without comparing the 1,141 newly deposited widths. If the third old
rail is `z`, the canonical sweep places `z-16·reserve(k)` at
head-outward index `k+2` after `k` repeats, assuming the left
payment ledger and a nonempty older tail after that rail. Thus the
authentic sweep only needs to carry the old input value rather than
rebuild its value from the rest of the output. Local Lean verified
the theorem with the standard three axioms.
