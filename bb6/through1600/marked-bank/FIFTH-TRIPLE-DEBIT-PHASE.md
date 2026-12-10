# H452: a repeated three-charge repair block

A prepared large-family replay starts at the first unpaid
`2^2594` donor. At donor-relative call 94,781 it begins a 49-counted-call
block, with tall B cores at offsets 0, 8 and 34. The marked quotient is
15 before the first payment, then 11, 7 and 3. The next block has one
fewer right width and restores 15 at the marked width. This pattern
was observed at 19 successive depths, 1,292 down to 1,274. The observed
match is not an all-time pattern or a blank-tape reachability claim.

## Checked local block

The two warm seven-move relays, the middle 25 moves, and the final
seven-move rebase are checked as original macros, with symbolic head
widths and opaque tails. The three tall calls use the previously
proved B-core theorem. Each takes the same-length bank. They require
a 48-unit budget on the bank behind its first width; at the old first
width the combined debit is 12. The block deposits that first width
on the left, while the rest of the right widths keep their post-debit
values and move one rail nearer the head. This local contract does not
assume the checks will stay paid during subsequent repetitions.

## Marked-width fuel

For a width minus two with quotient 15 and k leading base-four
remainder digits 3, write
`x = 16*4^(b+k) - 4^b + r`, with `r < 4^b`.
The triple debit spends `12*4^(b+k)`. Moving the post-debit width one
place shallower gives the same formula with k−1. Thus the run of 3s
counts how many times the quotient 15 can be restored by this rule.
After k blocks the debit on this rail is exactly
`16*(4^(b+k)-4^b)`. Other bank and head guards remain separate.

## Where the prepared pair actually splits

The original and +4 prepared donor trajectories first diverge in
the counted dispatch at call 150,216. The only failed tall guard
is on baseline right token 301 (depth 149): quotient 2, compared
with quotient 5 on the +4 tape. Baseline takes an A-bound literal
move and +4 pays the tall B core; both moves are valid. Six earlier
successful changed-width comparisons already hit zero slack. The
first dispatch split is not a halt or evidence the pair cannot
rejoin later.

Reproduce the two prepared diagnostics with the saved donor files:
```bash
node trace-payer-three-tall.cjs ../.. donor-minus2.json donor-plus2.json donor-plus4.json 94781 49
node audit-payer-large-first-fork.cjs ../.. donor-minus2.json donor-plus2.json donor-plus4.json 150216
```

## Finite phase and its first underfunded triple

`H452TripleTallIteration.lean` checks any finite paid repetition and
its exact accumulated macro clock. Re-entry strengthens the removed
right head's stored-width floor from 13 to 19 so that it supplies the
next tall left head. `H452TripleMarkedTransport.lean` connects the
actual post-sweep interior rail to the exact 12-unit debit at its old
depth. Neither theorem assumes that the other widths always pay.

The prepared block audit compared the full left and right tapes and
the macro clock after every repeated block. Both tapes have exactly
774 leading remainder 3s at entry, and 775 successive blocks begin
with quotient 15. One more triple begins with 14 and still fits.
At call 132,805 the marked rail at depth 516 has quotient 11;
it cannot fund three tall debits. All 776 completed triples include
the same physical layout and timing *formula*, not tape equality
between the two runs. This fits the digit-exhaustion explanation
but is prepared evidence, not a certificate that blank reaches it.

Reproduce the two prepared 776-block checks and the failed next cap:
```bash
node audit-payer-triple-tail.cjs ../.. donor-minus2.json donor-plus2.json donor-plus4.json 94781 777
```
