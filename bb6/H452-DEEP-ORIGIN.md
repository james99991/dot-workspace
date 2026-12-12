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

## Arbitrarily many repeated right blocks

`peelRepeated` applies to any reachable C with left prefix `111`
and any number of consecutive `1011001` blocks on the right. Either
there is a reachable short C0 origin with a 1 immediately beyond
its four right-hand zeros, or each long origin removes one whole
block and keeps the remaining right tail exact. This is an induction
over any number of blocks, not a bound on how long an orbit ran. In
the short arm, the target's seventh right bit is exactly the earlier
C0's fifth right bit. In the long arm, every farther right bit is
preserved after shifting the reference head by seven.
The theorem `gateRepeatedOrigin` applies the induction directly to
the four original halt-gate left cases: the first block is forced to
take the long path, and the same dichotomy holds for all additional
consecutive blocks.
An independent exact simulator checks both transfer paths on 1,024
prepared pairs that end on the same tape. In particular, the short
path with a 1 beyond the four zeros is physically possible from a
prepared tape; its blank-tape reachability is what remains to prove.

A separate Lean witness certifies that the broad short C0 class
really occurs at defined transition 235 from blank, with its whole
right half blank. Consequently that occurrence cannot produce the
`1011001` arm through the short transfer.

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

## Two blocks in the three-leading-ones arm

When the halt-gate left prefix is `1110010` or `11100111`, and the
right begins with **two** consecutive `1011001` blocks, Lean rules
out the short fork after the first long transfer as well. The
result supplies an earlier C exactly fourteen literal moves back.
All remaining cells are arbitrary. The new alternative exclusion
uses finite complete predecessor sets (646 and 659 rows in the
largest branch for the two respective left cases). This does not
apply to the two-leading-ones arm or to an arbitrary number of
consecutive blocks.

The right block itself cannot be forbidden everywhere: another
Lean witness reaches C with left starting `1111` and right
starting `1011001` at step 150 from blank. This witness is not
in any of the four halt-gate left cases.
