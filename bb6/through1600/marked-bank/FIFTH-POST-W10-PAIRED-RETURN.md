# H452: two growing passes and the forced narrow exit

This is a prepared-model result and an arithmetic certificate.
It does not extend the authenticated blank prefix beyond 86,963.

Take the first growing B entrance, with k odd physical deposit
parameters a_j, odd end control H ≥ 11, and right singleton W7.
The left tape is O2 W_(a0) O1 W_(a1), then Z2 W_(a_j+1) for
j = 2,…,k−1, ending in Z2 W_(H+1) Z2 W2 O2. Require k ≥ 2
and a_j ≥ 2·4^(k+1−j)+1.

The counted model checks that one growing/reversal cycle prepends
4^(k+2)+1, subtracts 4^(k+1−j) from each inherited deposit,
and changes H to H−4. Each original deposit keeps the same
age when its index and the length both increase by one. The
next pass therefore changes the newly added deposit exactly to
W1. The checked guarded narrow exit is applicable to the
resulting prepared shape. Set c_j = a_j−2·4^(k+1−j):
after the exit the E left is O3 W_(c0), then Z2 W_(c_j+1) for
j = 1,…,k−1, then Z2 W_(H−7) Z2 W2 O2. The E right is
W2 O2 W_(4^(k+3)) O2 W10.

The relative length is 80k+360 accelerated dispatches and
1440·4^k+12k+218 stack macros. The arithmetic for both budgets,
the forcing of W1, and the clock is checked in
`H452PostW10PairedArithmetic.lean`. It does not by itself prove
the whole symbolic tape transformation.

## Reproduce

```bash
node audit-post-w10-paired-return.cjs <bb6-root> \
  fifth-repair-input/scale2592-proposal.jsonl \
  fifth-repair-input/uncertain-ranges.json
node audit-post-w10-canonical-coarse-bands.cjs H452FifthCanonicalBudget.lean
```

The first audit matches both intermediate B tapes, the final E
tape, and the exact clock on 84 synthetic cases and the prepared
k=1294 case (111,630→215,510). The second audit recomputes the
canonical base widths from Lean source and validates the potential
coarse physical bands 8,388,626·4^i for i≤1135 and
2,097,168·4^i for i≥1137. Those minima are strictly stronger on
the base tape. The reduced floor that funded the earlier bridge
does not fund the growing passes. To use the coarse bands on
the actual machine, verify transport to the actual digit bank
and then the exact source/debit relation for later deposits.
