# Compress the fifth repair’s first major transfer

The prepared lower-envelope model at counted call 5,008 fits the existing
`h452Normalize33Frame` from `CanonicalRenewal.lean`. Its subsequent
1,141 repeats of the generic tall/short normalization sweep end at call
42,661, just before the tail cleanup and the first B budget failure at
42,762. The conventional 33-call block begins at a B frame, offset
nine calls from the repeated E frame. This reuses the already-proven
`bH452NormalizeTallShortSweep`, rather than proving the same recurrence
again from sampled tapes.

The `audit-fifth-canonical-transfer.cjs` check verifies, on the prepared
model, the exact old bank guard `h452Normalize33Reserve 1141`, all
1,141 left-ledger guards, the entire resulting tape, and the exact clock.
The right bank expands from 152 to 1,293 rails; one O2 token remains
behind the four active left widths. The time increment has 780 digits.
The reserve guards and the recurrence’s exact result were
computed independently of the direct counted replay. No claim is made
that the unchecked next 37,653 calls are blank-rooted.

To reproduce from the marked-bank folder:
`node audit-fifth-canonical-transfer.cjs ../.. fifth-repair-input/scale2592-proposal.jsonl fifth-repair-input/uncertain-ranges.json 5008`.

`H452Normalize33Monotone.lean` verifies two bridge lemmas:
an aligned increase of the left parameters and the remaining widths
preserves the finite sweep's left payment test, and nonnegative even
offsets preserve the original right-clock budget. These allow the
sixteen variable widths of the genuine symbolic blank configuration
to be handled using lower-bound checks, once the canonical entry shape
and the alignment are proved. The object SHA-256 is
`4d66c697d0b27d24d1a90707be91b7cbfe6c84b20f2bd33b6742f1146de670ae`;
both lemmas depend only on `propext` and `Quot.sound`.

Next: join the exact symbolic frame at 5,008 to the canonical shape
using the retained rails formula, check the two lower-bound budgets
in Lean, and apply the existing sweep theorem. Then bridge the 101 calls
from its ending B frame to the parametric first-payer connector.

## Verified components

- The checkpoint at call 5,008 is independently joined to the original
  blank tape in `H452ContextRoot5008.lean`. It keeps 31 exposed left
  tokens and the same 2,260-token suffix. Object SHA-256:
  `da91372d50d037a732cbf5b11a24ceabc832b2ccc4abf5d10ef6bb8833155ae1`;
  standard axioms only. This is a different (earlier) checkpoint than
  the already-rooted call 5,341.
- `emit-canonical-transfer-budgets.py` generates the two Lean base
  budget checks from the same raw independent audit proposal. The
  resulting `fifthCanonicalBaseLeftPaid` and
  `fifthCanonicalBaseRightPaid` are both checked by the kernel on the
  concrete prepared minima and depend only on `propext`. Object
  SHA-256: `c939332cfc8e123b245b901ee5d4d62522127a00a90d6939f39494214d84e6d1`.
- Regenerate the budget proofs with
  `H452_CANONICAL_JSON=1 node audit-fifth-canonical-transfer.cjs ../.. fifth-repair-input/scale2592-proposal.jsonl fifth-repair-input/uncertain-ranges.json 5008 > canonical.json`,
  then `python3 emit-canonical-transfer-budgets.py canonical.json > H452FifthCanonicalBudget.lean`.
- Shape matching still to close: the live 31-token left prefix consists
  of the four canonical heads, eleven complete Z2/W pairs, and the next
  Z2 in front of the opaque suffix. The suffix contains 1,129 W/Z2 pairs,
  a final W2 (parameter zero), then O2. The only right-side symbolic
  offset is slot 15 in the fourth right rail (token index 9); the other
  fifteen offsets are in the retained left suffix. The four head
  parameters and the first right rail do not contain symbolic offsets.
  This reduces the root bridge to one suffix parity/equality check and
  the monotonicity lemmas, but it does not yet prove call 42,661 from blank.

`H452CanonicalSymbolicTail.lean` checks the generic symbolic suffix
readout (odd stored counts become canonical parameters; even slack
raises those parameters without changing the layout). The pending root
join now has a specific remaining obligation: compare the prepared lower
parameters with the 1,129 formula-backed widths carried by that suffix.
The blockwise comparison and join generators are working drafts and
do not by themselves establish the root extension.
