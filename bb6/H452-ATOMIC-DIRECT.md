# H452: the direct family is impossible; the mixed entrance remains

Exact machine, group 452:
`1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`.

The [two-family halt equivalence](H452-ATOMIC-COVER.md) reduces halting
to a direct or mixed source in state C0. This certificate excludes:

* The entire direct family: left `000 (positive odd run of 1s) 0 L`,
  right `00 R`, for arbitrary L and R.
* The mixed family with no tiles and the specific right prefix `00001`:
  left `00 G`, right `00001 R`, for either original odd-run gate G
  and arbitrary farther tails. This is the empty-tile source that
  would lead to the `1011001` right arm.

The certificate is a regular backward-closed set containing these full
families but not the blank seed. Six deterministic automata have 223,
201, 268, 110, 68, and 119 states. Checks include all eleven defined literal
instructions, both sides' zero padding, and the arbitrary odd run and
outer tape tails. It uses only the three previously excluded C0 cylinders.

**Remaining exact condition.** H452 halts on blank if and only if it
reaches A0 with tape `01 X | 1000 R`, where `11 X = U G`, and U is
any word over `1110` and `110`. This is
`BB6.H452.AtomicDirect.haltIffMixedA0`. The additional empty-word
exclusion is `BB6.H452.AtomicDirect.noEmpty001`. Neither theorem is a
halt or nonhalt verdict; other mixed entrances are still open.

Run `bash bb6/recheck-h452-atomic-direct.sh` (Lean 4.36.0-rc2).

[Follow-up: exact earlier C0 origins](H452-OLDER-SOURCES.md).
