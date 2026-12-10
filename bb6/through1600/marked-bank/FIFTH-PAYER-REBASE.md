# The limiting H452 rail under a relative bank rebase

This is a reusable arithmetic implication, not a proof of a later branch.
It does not assert that the current blank-run certificate already meets
the competitor floor or that an actual relay shifts some rails unevenly.

Normalize two positive payloads at their initial bank units U and V.
If the marked quotient is q, the other quotient is at least g, and the
aligned debits are m and n, the following inequality is sufficient:

    g - n >= 4^s * (q - m + 1).

Assume both original debits are paid. If the mark moves e slots
shallower, and the competitor becomes at most s slots deeper relative
to that shift, then the competitor stays strictly above the mark. The
mark's complete upper interval scales by 4^e; the competitor's lower
interval dominates that endpoint even after its adverse relative shift.
No parity or exact remainder is used in this arithmetic step. A new
or overwritten width is not covered.

The independent prepared-model audit finds mark 4,128,767 at depth
1,136 and runner-up 16,711,679. After a common 3,604,480 debit,
two relative slots are covered by 4,718,591 units. To establish the
same result on the actual bank, it would suffice to prove an initial
floor of 11,993,088 on every other inherited interior rail. The
prepared regression also checks a way to prove that floor without
assuming the mark has it: raise only that initial old rail by
481 normalized units, check the patched budget, then transfer each
untouched coordinate back. The patch is not a machine step or a
different claim about the authentic run.

Lean source: `H452PayerRace.lean`.
The accompanying independent replay checks the prepared vector,
100,000 unequal-debit/rebase examples, and eight ties showing a
one-unit weakening need not preserve strict separation.
