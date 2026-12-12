# H452: exact entrance of the short halt-gate corridor

Target: group 452, `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`.
This is a reachability equivalence for one obstruction, **not** a blank-tape
halt or nonhalt result.

In the notation below the left word includes the head, the right word excludes
it, and both are read outward. For every integer m ≥ 3 and arbitrary tails L, R:

| State | Left | Right |
| --- | --- | --- |
| C0 at the short obstruction | `00 1^m 0 L` | `0000 R` |
| Exact earlier A0 entrance | `010 L` | `10 1^(m−2) 0000 R` |

The C0 tape is reachable from blank if and only if the corresponding A0 tape
is reachable from blank. The A0 tape reaches the C0 tape in exactly
5(m−2)+2 defined moves, with the displayed tails unchanged. In the repeated
gate's short branch, R must begin with 1. No such marked A0 entrance has been
shown reachable or unreachable from blank.

The last two moves, `A0 B1 → C0`, are forced: the competing E1 ancestor fails
a two-row exact backward closure. The `A0 B1 C0 A1 F1 → A0` tile transfers
one runway 1 to the left without inspecting either tail. To verify that
the tile is forced, partition runway lengths as 0, 1, 2, or ≥3. The largest
alternative-branch certificate has nine rows; the checker uses the literal
table without any assumptions on tails. Induction covers all lengths.
At the first A0 with just one left 1, the five-step return is no longer
forced and separate predecessor cases remain.

Lean statements:
- `H452ShortRail.lean`: `BB6.H452.ShortRail.shortRail` gives the equivalence
  and exact walk.
- `H452ShortRailGate.lean`: `shortObstructionRail` normalizes every live
  short obstruction (using finite support of reachable tapes).
  `gateRepeatedRailOrigin` plugs the new condition into the repeated-block
  theorem in [H452-DEEP-ORIGIN.md](H452-DEEP-ORIGIN.md).

Replay on Lean 4.36.0-rc2: `bash bb6/recheck-h452-short-rail.sh`.
The script regenerates the ordered predecessor certificates, checks them
with Lean, and independently tests 1,536 prepared single/composed paths over
30,336 literal moves. The prepared tests are not claims of blank reachability.

## The repeated halt arm needs only a fixed entrance

The general corridor theorem is useful for arbitrary short C0 tapes, but
the repeated-tile gate imposes a stronger requirement. The first long tile
forces the entire seven-cell left prefix `1110110` of the earlier C state,
not just its first three 1s. Each additional long tile has the same property.
On the alternative short step, the entire left half of the newer C is the
left half of the older C shifted by two cells; no bit in it is rewritten.
Hence any live short branch of the repeated gate has exactly three left 1s,
then a zero and `110`. Plugging m=3 into the corridor gives a **one-bit**
runway and exactly seven moves from the fixed A0 entrance:

```
A0, left 010110…, right 10100001…
```

This holds for any number of repeated right tiles. It neither asserts this
fixed cylinder is reachable from blank nor excludes all halt routes.
The exact front of the backward fork is C0 with left `00110`, right
`010100001`, or F1 with left `1010110`, right `0100001`. No assertion
that either is reachable is made. The combined theorem is
`BB6.H452.ShortRail.gateRepeatedFixedRail`.
