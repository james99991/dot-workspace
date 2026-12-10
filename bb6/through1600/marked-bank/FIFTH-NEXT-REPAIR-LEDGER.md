# H452: where a shared reserve ledger stops hiding tape differences

A replay on four prepared tapes started from the two donor families
described in [the reset envelope](FIFTH-PAYER-RESET-ENVELOPE.md). Both
pairs match every reserve quotient at their next unpaid checkpoint, but
that does not make the differing widths invisible to the next repair.

| Prepared pair | Unpaid scale | Sole unpaid tail depth | First differing literal input | First B-core check on a differing right width |
| --- | ---: | ---: | ---: | ---: |
| −2, +2, after 109 ordinary returns | 2^2800 | 799, exact width equal | 3,580 | 3,674 |
| 0, +4, no ordinary returns | 2^2594 | 1,294, exact width differs | 0 | 77 |

Calls in this table are zero-based, relative to each pair's unpaid
checkpoint. For the small pair, the first literal access is E reading
left token 1 (the second token). The differing interval started at
depths 1,145–1,289. Thus a proof can start with this interval opaque,
but must explicitly handle it by call 3,580; it cannot use a permanent
unread-tail assumption. For the large pair, the differing heads are
already exposed at entry.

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
node audit-payer-next-repair.cjs ../.. donor-minus2.json donor-plus2.json donor-plus4.json 90000
```

The proposed next proof should verify transports beyond the first
read: aligned guard thresholds can use a quotient, while a non-aligned
test needs the remainder only on the boundary quotient. This gives
a specific alternative to either exact tape equality or neglecting
all changed rails.
