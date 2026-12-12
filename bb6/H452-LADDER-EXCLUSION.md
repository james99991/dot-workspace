# H452: a prepared turn ladder excluded from the blank orbit

**No blank-tape verdict.** Exact table (BB(6) group 452)
`1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`, undefined F0.

At a C0 right turn, read the left and right tapes outward, excluding the head. Consider left `0 (11000)^n 10010 U` and right `100 V`, with zeros after U and V. Here n is arbitrary; U and V can independently be any words of at most **five** bits. The [literal turn-ladder calculation](H452-MAXIMAL-SWEEPS.md) reaches F0 after exactly 18+15n defined moves, with 5+4n direction changes. The theorem `noBoundedTailTurnLadder` excludes every configuration in this family from the authentic blank orbit, at any primitive time. This extends the [four-bit certificate](https://github.com/james99991/dot-workspace/blob/b4f558dc7d4c6a1230a30c98bda6902f6be30b30/bb6/H452-LADDER-EXCLUSION.md) without imposing a bound on the number of moves or changes.

## Closing the new backward seams

Adding the fifth tail bit first exposed witnesses of the form `100111010101 1^j #01` in modes B and E (right tape far to near before the marker, then the scanned cell and left tape). Pumping that one prefix did not suffice: another family had two separated runs of ones. Pumping the first repeated run mistakenly kept the terminal run at a fixed length, exposing the same failure repeatedly. The successful discovery script pumps **the final run on the right, nearest the head**, or the final run immediately before a single zero. The full candidate closed at round 44, after 58 ray proposals, together with the existing paired pumps for repeating turn tiles. These proposals are not premises of the theorem.

The final six readers have 2,352 states. The generator enumerates every successor for the 11 exact primitive-product checks (7,761 rows); none is pruned. Lean checks closure, exclusion of the blank seed, acceptance of every target tape, and invariance under far-end zero padding. Only the two previously verified C clamps are needed. A separate literal simulator checks 24,576 prepared instances, covering 4,681,728 defined transitions and exact reversal counts.

There is also a separate, smaller Lean proof in `H452LadderSeams.lean`: every E tape with a 1 immediately right is impossible from blank, and B0 with left prefix `10` and right prefix `1` is impossible regardless of the far tails. The second claim needs only one backward level; the sole A0 parent has no predecessor and differs from the blank seed. This explains why many seam witnesses can be eliminated without knowing the right-hand prefix.

## Limits and reproduction

Neither tape tail is unrestricted in the ladder theorem. Exact unfolding with one unrestricted tail and the other limited to four bits does not close in 60 rounds for either choice of side. The experiments admit no blank witness; they do not prove an exclusion. The cyclic witnesses involve additional patterns when the tails are unconstrained. Other H452 halting routes remain open.

```sh
bash bb6/recheck-h452-ladder-exclusion.sh  # Lean 4.36.0-rc2 and Node
node bb6/h452-ladder-tail-diagnostic.cjs left 4
node bb6/h452-ladder-tail-diagnostic.cjs right 4
```
