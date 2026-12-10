# The reset invariant must preserve the older left tail

The two synchronized reset branches do not give an all-time safety argument
with an arbitrary old left suffix. A canonical prepared F configuration
with the same proposed shape genuinely halts:

```text
left, from the head: O3 W1 O2 W1 Z1 W1 O1
right, from the head: Z1 W21 O2 W2 O2 W40
```

Here O/Z denote runs of 1/0, and a W word is a run of `011` blocks.
The independent simulator `audit-reset-thin-tail-literal.cjs` executes
the exact 12-entry H452 transition table, separately from the counted
stack model. For the tape above it executes 11,240 defined primitive
transitions, then queries undefined F0. Changing only W2 to W10 on the
right puts the example **inside the paying 578-move reset family**, and
this second tape still reaches F0 after 31,060 defined transitions.
Neither starts from blank.

For the first example, the word-stack model exposes the old suffix after
322 macro transitions: C has left `W1 O1` and right
`O1 W3 O2 W18 O2 W58`. The W1 merges with the adjacent odd one-run, F
removes the resulting even one-run, and the next query is F0. The W10
example has the same exposed left tail after 754 macro transitions.

## Why this obstruction matters to the measured reset

From the narrow arm of the existing prepared reset pair, an audit found
a second F reset with the interior right width exactly W2. It arrives
53 scheduler dispatches (including four accelerated moves) after the
578-move E transfer. The earlier guard y >= 10 cannot handle it.
For this thin case the candidate exact map in 322 literal macros is:

```text
F (O3 W1 O2 W1 Z1 ++ L) (Z1 W_x O2 W2 O2 W_z)
 -> C L (O1 W3 O2 W_(x-3) O2 W_(z+18))
```

It matches both full tapes on the measured prepared entry and 148
additional word-stack model cases (odd x >= 5 in the grid, z even >= 2).
On the measured entry the newly exposed W is **wide** (2,591 bits),
and its adjacent one-run is O2, not the fatal W1/Oodd case. The next
three macro transitions reach B. The all-time return/invariant still
needs to show that actual inherited tails always pass this test and
deal with subsequent guard failures. This is not a blank-tape verdict.

```bash
node audit-reset-thin-tail-literal.cjs
# Recreate /tmp/h452-reset-fork.json as in H452-SYNCHRONIZED-RESET.md:
node audit-reset-thin-actual-fit.cjs <bb6-root> /tmp/h452-reset-fork.json
```
