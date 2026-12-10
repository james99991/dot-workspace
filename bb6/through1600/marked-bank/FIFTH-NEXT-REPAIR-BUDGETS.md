# H452: exact quotient matching breaks once a changed rail reaches B

This is a follow-up to the [paired ledger audit](FIFTH-NEXT-REPAIR-LEDGER.md).
The pairs have equal tail quotient vectors at their unpaid donor
checkpoints. But in both pairs the quotients already **differ** at
the first paid B-core check on an interior right rail with a changed
width. This quantifies why equality at the donor alone is too strong
to maintain unchanged within the repair.

| Prepared pair | First differing B quotient | Paid checks on changed interior widths (including repetitions) | Exact quotient matches | Minimum slack over either tape |
| --- | ---: | ---: | ---: | ---: |
| Small | 3,674 | 597,690 | 554,738 | 51,013 |
| Large | 77 | 684,506 | 638,622 | 15 |

All checks above are on successful accelerated short/tall B cores
during the same 90,000 counted calls; terminal credits, failed skip
attempts, and other accelerators are not counted. Slack is normalized:
`floor((width-2)/4^depth) - fee`. Both first differing quotients occur
at depth zero and comfortably pay the short fee 2. This audit is
prepared evidence, not a proof of which budget pays a future repair.

Lean theorem `h452ReserveCapPaired` verifies an alternative:
if the two quotients agree after cutting them off at a known debit
horizon, then any aligned guard up to that horizon agrees, and
payment preserves capped agreement with the horizon reduced by
the fee. A real repair proof still needs the applicable horizon
and must handle changes of alignment and literal transports.

Reproduce with:
```bash
node audit-payer-local-budgets.cjs ../.. donor-minus2.json donor-plus2.json donor-plus4.json 90000
```
