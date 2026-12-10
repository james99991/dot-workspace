# The first 363 calls after the rooted transfer, conditional on reserve

The [rooted transfer](FIFTH-ROOTED-TRANSFER.md) ends at counted call
42,796. In `H452CanonRootedResidual.lean`, Lean proves that starting
from the actual transfer formula the remaining right bank funds a
uniform 507,904-unit debit. This is a lower bound, not a claimed maximum.

The next measured sequence can use a finer 524,287-unit bound if it
is established. The seven `H452PostpayShard*` declarations and
`h452RootedPostpay363` were checked by Lean 4.36.0-rc2 with standard
axioms. The combined declaration requires a nonempty right bank and
`ClockBudget 524287 R`. Under those premises it follows 341 literal
macros and 22 tall cores, spends exactly 524,272 units, and stops before
the first structural read of the abstract deep bank at counted call
43,159. These declarations do **not** link that endpoint to blank.
The actual finer reserve proof remains separate.

The shorter `H452RootedPostpayLead.lean` checks 100 calls using only the
coarser 507,904 budget and spends 491,520. That local implication and
the separately proved authentic floor are not a claim that the final
root join has already been checked.

Rebuild the prepared proposal and regenerate the larger certificate
from this directory:

```bash
node audit-postpay-near.cjs ../.. fifth-repair-input/scale2592-proposal.jsonl \
    fifth-repair-input/uncertain-ranges.json > /tmp/h452-postpay-near.json
H452_GL_COMPARE=/tmp/h452-postpay-near.json H452_GL_BUDGET=524287 \
    H452_GL_SPLIT=60 node emit-rooted-postpay.cjs ../.. 705
```

The proposed widths only choose the next local stencil. Lean verifies
each actual macro equation and each tall core against its explicit
reserve premise, with the old bank left symbolic.
