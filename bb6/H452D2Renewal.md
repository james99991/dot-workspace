### Renewal, rather than a permanently protected suffix

The kernel-checked `dTwoFiniteInheritedReserve` rules out an
infinite sequence of positive debit transfers at an unchanged
right coordinate, independently of how the prefix changes.
Its finite bound is in **quarter-debit units**. This says where an
inductive nonhalting argument must do more; it is not such an
argument by itself.

The earlier debit-only family actually breaks in the counted
model. After projecting 183 ordinary cycles from the return at
exponent 1278, the exponent-1644 packet fails the full guard at
right index 5 (width 9,408 versus required 14,338). It returns at
exponent 1600 with 799 rather than 821 words. At right index 5,
the new width is 166,000,894,784; at indices 1–3 the exact rule is
instead still a debit of 3D. A 25-word stripe at indices 8–32 has
a different, affine-in-index normalized change. The next projected
ordinary interval pays 281 cycles and ends at exponent 2162;
counted replay of that next exception returns at exponent 2166.
These are conditional prepared-packet results, not a proof of
ancestry or of the infinitely many later returns.

There are now two exact local proofs for the previously observed
W4-versus-paid split: `bDTwoEvenWordTransfer` moves the W4 to the
left in seven macro steps, keeping an O2 separator.
`bDTwoPaidThenTurn` checks the other route under its full budget
and the following turn, which instead leaves a Z1 separator.
`fDTwoSecondWordExhausted` handles a separate prepared right-edge
case: if the nearest nonterminal word has fallen to W2 at the
specified F boundary, the machine reaches a new tall-core entry
in 19 macro steps without requiring a positive reserve there.
It does not assert that the new core has enough budget. In the
recorded prepared 1644-scale example with that word set to 2
and the other failing width restored to 14,338, complete counted
replay returns at exponent 1646, and the next older word supplies
the new right-index-1 reserve. Details depend on the input width.

Reproduce the renewal check by saving calendar rows 0 through 9
(`h452-depletion-calendar.cjs 10` with `H452_PACKET_LEDGER`), then
pass the ledger to `h452-donor-renewal.cjs`. Set
`H452_RENEWAL_PROBES='[[1,2,true],[1,16,true],[1,18,true],[0,0,false]]'`
to include prepared perturbations and an independent counted
replay of the unchanged event. To continue from an explicit
prepared ledger, set `H452_RESUME_LEDGER` and use a separate path
for `H452_PACKET_LEDGER`; the indices continue from the last row.
