# H452: all-length peel of the coupled A0 entrance

Group 452: `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`.
The [coupled halt-origin theorem](H452-COUPLED-ORIGIN.md) supplies a candidate
A0 ancestor whose two tapes are linked, not independent. Put
`P=1110110`, `S=1010100`, `B=10100001`. Left includes the scanned cell.

For a reachable A0 with tape `010110 P^k G | S^i B T`, if `k>0`, every
possible authentic ancestry goes through one of two tapes after undoing 11
moves:

* A0 with `010110 P^(k−1) G | S^(i+1) B T`.
* C1 with `10110 P^k G | 0111 drop(3,S^i B T)`.

The first alternative preserves the two allowed right-prefix cases, so the
same rule can be applied an arbitrary number of times. For either
three-leading-ones gate left word (`1110010…` or `11100111…`), the A0 branch
**cannot peel all the way to k=0**. Four exact finite nonreachability checks,
of 628–653 rows, cover that base for both right phases and arbitrary farther
tapes. Induction therefore requires an authentic C1 escape at some earlier
block. The second branch could still be reachable. The two-leading-ones
bases are also open. This is not a blank-tape halt or nonhalt verdict.

The theorem `BB6.H452.EntrancePeel.gateThreeLeadingEscape` composes
this with the coupled halt-gate origin theorem, preserving the original
farther tape. Each backward stencil checks every literal predecessor;
its small rejected-branch certificates use no auxiliary clamps. Separate
prepared replay tests both viable paths on 1,536 full tape pairs, totaling
16,896 defined transitions. Recheck with
`bash bb6/recheck-h452-entrance-peel.sh` (Lean 4.36.0-rc2).

## The C1 escape has two exact earlier entrances

For `m≥1`, trace C1 `10110 P^m G | 0111 D` backward. There are exactly two
candidate predecessor paths in the stencil:

| Earlier mode | Earlier left | Earlier right | Moves to C1 escape |
| --- | --- | --- | ---: |
| A0 | `0110110 P^(m−1) G` | `100110111 D` | 5 |
| C1 | `1111 P^m G` | `10111 D` | 7 |

Both tape suffixes stay exact. The proof `BB6.H452.EntrancePeel.followEscape`
uses the literal predecessor checker and exact state reconstruction. The
separate replay checks both paths on 1,024 prepared tapes, over 6,144 defined
moves. This further narrows the source of the escape, but neither alternative
has been excluded from blank.
