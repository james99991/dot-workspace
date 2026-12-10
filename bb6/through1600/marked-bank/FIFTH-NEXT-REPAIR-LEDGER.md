# H452: where a shared reserve ledger stops hiding tape differences

A replay on four prepared tapes started from the two donor families
described in [the reset envelope](FIFTH-PAYER-RESET-ENVELOPE.md). Both
pairs match every reserve quotient at their next unpaid checkpoint, but
that does not make the differing widths invisible to the next repair.

| Prepared pair | Unpaid scale | Sole unpaid tail depth | First differing token in literal window | First width consumption | First B-core check on a differing right width |
| --- | ---: | ---: | ---: | ---: | ---: |
| −2, +2, after 109 ordinary returns | 2^2800 | 799, exact width equal | 3,580 | 3,582 | 3,674 |
| 0, +4, no ordinary returns | 2^2594 | 1,294, exact width differs | 0 | 29 | 77 |

Calls in this table are zero-based, relative to each pair's unpaid
checkpoint. For the small pair, E exposes the differing W token at
3,580 without using its numeric width. F consumes a unit from it
two macro moves later. The differing interval started at right-aligned
depths 1,145–1,289. Thus a proof can start with this interval opaque,
but must account for its transport near the head. In the large pair,
the differing initial heads are already in the input window, but their
values are first consumed by F at 29.

The paired audit compared both full tag lists, width differences,
skip kind, and relative macro increments. Over 90,000 counted calls,
all tags matched and the number of differing widths stayed exactly
145 for the small pair and 149 for the large pair (148 tail widths
plus the head). All differences had moved to the right by the end.
The audit does not prove a parametric transfer or check every offset,
and these are not authentic blank-tape runs.

To reproduce, save the prepared donors with delta −2, +2, and +4
using the reset-envelope command, then run:
```bash
node audit-payer-next-repair-value.cjs ../.. donor-minus2.json donor-plus2.json donor-plus4.json 90000
```

The proposed next proof should verify transports beyond the first
read: aligned guard thresholds can use a quotient, while a non-aligned
test needs the remainder only on the boundary quotient. This gives
a specific alternative to either exact tape equality or neglecting
all changed rails.

## Checked arithmetic

`H452ReserveBank.lean` proves that two aligned right banks sharing
stored-width parity and the same reserve quotient at each position
give the same answer to every aligned `ClockBudget` test.
`H452ReserveBankSweep.lean` proves that a paid aligned sweep with even
fee preserves that relation at unchanged alignment, including the
terminal credit. For a non-aligned guard, `H452StoredWidthQuotient.lean`
proves the remainder matters only in the equality case of the coarse
quotient. These facts give a way to prove paired core transport
without declaring all widths exactly equal. They do not prove that the
prepared traces have the same invariants between core calls, or that
the authentic machine reaches either checkpoint.

`H452NextRepairFirstRead.lean` checks the three literal macros at
the small-family exposure for arbitrary positive stored width and
opaque tails, and the final F connector alone for either family's
right context. F consumes a unit from the width and returns to B.
It does not test the deep reserve on this step.
