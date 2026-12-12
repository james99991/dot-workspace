# H452: tracing the deep gate back to its earlier C states

**No blank-tape verdict.** Exact H452 group 452:
`1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`, F0 undefined.
Left words include the head and read outward. Right words exclude
the head. All unspecified tape cells are arbitrary.

At the [deeper C halt gate](H452-DEEPER-GATE.md), take the surviving
right arm `1011001`. Its four left cases begin `110010`,
`1110010`, `1100111`, or `11100111`. Lean shows that any
authentic occurrence has a C ancestor exactly seven primitive moves
earlier. The forward instructions are

```text
C1  D1  E1  B0  C1  D1  E0  → C
```

All seven move left. The forward path consumes the left block
`1110110` and places `1011001` on the right, leaving both more
distant tails unchanged. The proof checks each exact predecessor
list and each rejected alternative, and exhibits the seven-step
path from a reachable ancestor.

This origin argument **cannot simply be iterated** with the same
unique predecessor. At a general C configuration whose left starts
`111` and whose right starts `101100`, the first four backward
moves are forced, but the B0 ancestor has an A0/E1 fork. Lean gives
an exact disjunction: an earlier C0 at distance six with left
`00111`, right `0000`; or an earlier C1 at distance seven,
with left `1110110111`. For the earlier C0 class, a separate
certificate traces a further seven moves back to A0 with left
`01` and right `1010000`.

An independent simulator observed the C0 class ten times in the
first two million defined transitions from blank. The **whole**
right side was blank each time. This refutes excluding the broad
C0 class and suggests studying when it can have a nonblank far
right tail. The observed tape condition is **not** proved for
all time, and neither fork is claimed reachable with every completion.
The other four halt-gate right arms still need to be handled.

```sh
bash bb6/recheck-h452-deep-origin.sh
```
