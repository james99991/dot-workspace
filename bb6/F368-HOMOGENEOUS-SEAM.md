# F368: exact synchronized return across a homogeneous seam

Exact machine: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
No blank-tape halt or nonhalt verdict.

The [Skelet #10 analysis](https://www.sligocki.com/2023/03/14/skelet-10.html)
tracks matching phases on both sides of the head. Here the analogous
synchronization is an exact word transfer, not a local safety test or
an extrapolation of one finite run.

Let P = `101`, Q = `011`. Consider wide A0 with left side `1L`
and right side `P(QP)^n`, where the next token is either EOF or a
separator P with arbitrary tail. Let n be positive. The wide sweep
takes exactly 6n+14 moves at EOF, or 6n+12 with a separator. It puts
the head at thin A1 and leaves the left side
`(010001)^(n-1) 0101 1L`. The unscanned right suffix is stamped
with a delimiter-dependent prefix; the far tail after the separator
is unchanged.

Every pair of `010001` blocks then takes exactly 44 defined moves.
It deletes those 12 left bits and prepends `101110101010` just
past the fixed thin prefix `10110`, matching the growth of the
other tape word. This identity allows any left and right tails and
is iterated in Lean, not sampled in the proof.

- **Even n = 2k+2:** after an additional 44k+51 moves, the machine
  is back at wide A0 with exactly the original L. The leading 1 is
  erased, with no restriction on L. The remaining right tape is
  given explicitly by the 44-move stamps and the exit prefix.
- **Odd n = 2k+1:** if L begins with 0, after an additional 44k+36
  moves the head is at D0 with the remainder of L. The full right
  tape is again explicit. This is a D0 cut, **not** a wide return
  for arbitrary L. If the original whole left side was `10101`,
  eight more defined moves give wide A0 with an empty left side.

The first row covers five observed seams in the independently
replayed blank-run prefix (two EOF, three separator). The odd
general cut covers one more, at return 821. The other 20 observed
seams are not in the theorem's homogeneous input family: an A/W
word intervenes between the QP run and the next separator or EOF.
The 44-move identity is reusable inside such episodes whenever the
matching two left blocks reach thin A1. Closure across the interfaces
with the intervening A/W words and the inherited left tape is still
open. In particular, the exact output above is not known to return
to the same family repeatedly.

Reproduce with:
```sh
LEAN=/path/to/lean bash bb6/recheck-f368-homogeneous-seam.sh
```
This compiles the new literal-tape Lean theorems with their exact
dependencies and independently replays both parities, both endings,
and the six observed inputs. The same 44-move transfer also replays
390 times across all 20 mixed observed seams. No bounded experiment substitutes for
the quantified statement.

The same stamp is `A A W A A` in the right token language, where
A = `01` and W = `1101`. Its exact observer map swaps pending 01
and P:0, fixes P:1 and escape, and sends both QP and pending QP:00
to escape. Thus the previous good-tag set is not preserved by
this transfer alone. A useful next test is to pair the tag with
the old left suffix at the next exit, rather than require a good
tag at every intermediate thin return.
