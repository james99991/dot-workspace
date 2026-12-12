# H452: the exact halt gate now constrains both halves

**No blank-tape verdict.** Exact table (BB(6) group 452)
`1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`, undefined F0.

In [the earlier exact reduction](H452-GATE-STAR.md), blank halting is equivalent to reaching B or E with the head-inclusive left prefix `00 1^(positive odd) 0`. The reduction put no restriction on the right half because the final sweep does not read it. The new proof uses **how the blank run can enter that gate**: every reachable halt-gate configuration has one of the following right prefixes, read outward **excluding** the scanned cell.

| Mode | Allowed right prefixes |
| --- | --- |
| B | `00110011`, `00110110`, `00110111` |
| E | `0110011`, `0110110`, `0110111` |

For each row, all farther cells are unrestricted, including the rest of the left odd run and the tape beyond it. The displayed possibilities are necessary, not claims that any of them occurs. E requires a split between a run of one left 1 and a run of at least three. In both cases the proof gives the same right prefixes. B needs only the nearest left 0 and the next 1, plus the scanned 0.

[Lean](H452GateRightPrefix.lean) checks a finite backward-closed set for each excluded pattern. It applies the exact primitive predecessor relation, retaining wildcard cells, and checks that every pattern in the set rejects the blank seed. The proof uses no run-length bound. There are 22 non-overlapping excluded prefix leaves across the three proof cases; the deepest cone needs 11 primitive predecessor levels. The final theorem `literal_halt_iff_reachable_coupled_gate` proves that reaching the resulting two-sided gate from blank is equivalent to halting from blank.

Pulling these prefixes back through the fixed left moves gives a single earlier C gate: the head-inclusive left prefix is `1100` or `11100` followed by the positive odd run and its zero, and the head-exclusive right prefix is `10011`, `10110`, or `10111`. Lean checks this equivalent test as `literal_halt_iff_reachable_c_with_right`.
The independent JavaScript audit reconstructs the sparse predecessor cones. Its search limits are used only to discover exclusions; they are not proof assumptions. Next, exploit the shared right pattern (B prepends one extra 0) to identify the common earlier origins. Surviving gate configurations are not known to be reachable.

```sh
node bb6/h452-gate-right-prefix-audit.cjs
# From the bb6 directory, with Lean 4.36.0-rc2:
lean -o H452Backward.olean H452Backward.lean
LEAN_PATH=. lean H452GateRightPrefix.lean
```
