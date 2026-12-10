# The 135-call bridge across the two H452 budget failures

`h452CanonicalThroughTwoFailures` composes the checked 101- and
34-call transitions on the original macro relation. It starts at the
measured canonical exit, with the fixed shallow head and arbitrary
deep right bank `R`. If that bank can pay 220 units at its original
index 7 (`ClockBudget 3604480 R`), the 135 calls are safe. The
deep bank moves two rails out and finishes as `clockSweep 3604480 R`;
the exact clock increment is `3960*4^(R.length+6)-13` macros.

The companion `h452CanonicalDeepFailureIff` proves that both larger
tests on the relocated bank are the same original requirement:
`ClockBudget 4128768 R`, or 252 original units. The first test follows
188 units of debit and asks for 4 units at the new index; the second
follows 220 units of debit and asks for 2 at that index. Thus the
subsequent branches are funded even when both larger tests fail.

The exact old third rail is tracked by `h452CanonicalThirdOldExact`:
after `k` regular repeats it is at right index `k+2` and has lost
`16*reserve(k)`. It need not be reconstructed from unknown offsets
on the other rails. With the measured value, its canonical-exit
reserve is 251, and the two relocated reserves are 3 and 1.

Kernel axioms of both modules are the standard
`[propext, Classical.choice, Quot.sound]`:
- `H452CanonTailTwoFailures.olean` SHA-256
  `3b00ce2a03db5ad3192038d9de0ebbaba1b48a8f757d62906b65c5313d9fce99`.
- `H452CanonPayerIndex.olean` SHA-256
  `425b5b7a578a96346e07dc1e10378f14ffa84e698d8d5f79542150d5ca327ce6`.

These are conditional transfer theorems. The authentic blank run
is not yet linked through the intervening 1,141-repeat sweep, and
there is neither a halt nor a nonhalt verdict.
