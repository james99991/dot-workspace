# F368: exact removal of right separators

Exact machine: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
No blank-tape halt or nonhalt verdict.

Let P = `101`, Q = `011`, K = QP = `011101`, A = `01`,
and W = `1101`. Let J = A A W A A. Side words are read outward
from the head. All returns below are checked against the literal
transition table in Lean.

## Homogeneous reset with an arbitrary inherited tail

Starting at wide A0 with empty left and right `P K^n P R`, for
any positive n and **any** R, the machine returns to wide A0 with
empty left. Its clock and right word are:

| n | Defined moves | Right output |
|---|---:|---|
| 2m+1 | 56m+73 | P K A³ J^m A² R |
| 2m+2 | 56m+75 | P K² A² J^m A² R |

For even n the same input with a leading 1 on an arbitrary old
left L instead strips just that leader and restores L. In that case
the output is `P A K A² J^m A² R` with the same clock. The named
separator is consumed, not moved deeper into the tape. None of the
new right tokens after the leading P is a separator. These are local
returns, not an inductive restriction on every new right word.

## The exceptional introduced separator

The unusual chain starting at observed return 9147 can be collapsed
before considering the right phase. At thin A0, the left word consists
of an initial pair, g groups of the form `01010b`, then `10101`
with only blank cells farther left. Write S for the inherited right
suffix after `1011`. The usual grouped scan reaches D0; a **57-move
literal connector** takes it straight to wide A0 with left `10101`
and right `P K^(g+2) S`. It creates and then consumes the same
separator without inspecting S. A later erasure is guaranteed under
the existing good-tag test on S itself in the EOF-token case; the
number of temporary QP groups does not affect that test.

At the intermediate wide boundary the right word is `P K A² P W T`.
The next **27 moves** give left `10101` and right `P K² T`,
preserving T. The W matters: replacing it with an A is consistent
with an older prepared counterexample that leaves adjacent `11` at
the next wide return. The theorem does not replace the condition on
the actual inherited tail with a guessed regular invariant.

## Independent cross-check

The literal replay reproduces all nine separator-bearing wide entries
in the checked blank-derived sample. Eight match a homogeneous reset
(five empty-left and three even seam resets). The other is 9149, the
intermediate wide boundary of the exceptional chain. At 9147 there
are 16 groups, seven with final digit zero, so the complete chain
takes 213 defined moves and leaves the original inherited suffix
unchanged. Its measured suffix tag is QP. The test also checks 474
prepared homogeneous inputs and 400 symbolic-form connector examples
with two-sided variations. There is no new blank-run frontier claim.

Reproduce with:
```sh
LEAN=/path/to/lean bash bb6/recheck-f368-separator-reset.sh
```
