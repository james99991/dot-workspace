# F368: separator transfer modulo three

Exact machine: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
No blank-tape halt or nonhalt verdict.

Let A = `01`, P = `101`, Q = `011`, K = QP = `011101`, and
H = K A³. All tape words are read outward from the head. Digit
b denotes the physical left pair `0b`.

## Arbitrary leading blocks and alternating pairs

For wide A0 with left L and right `P K^n A^r P S`, Lean proves
the exact 6n+2r+6 move scan to D0, with right `A S`. The deposited
left digits are `1^r (101)^n 11`. Equivalently for n≥1 they are
`1^(r+1) 0 (110)^(n−1) 111`, and for n=0 they are `1^(r+2)`.
Both original tails are arbitrary and preserved by the scan.

The weighted digit grammar then gives these exact cuts. The clocks
start at the original wide A0. The left words in the table are
physical bits unless wrapped in `pair(...)`.

| Parameters | Defined moves | State/head | Left | Right |
|---|---:|---|---|---|
| r=3j, n=2m | 56m+14j+6 | D0 | `0101 L` | `H^m K^j A S` |
| r=3j, n=2m+1 | 56m+14j+42 | thin A1 | L | `1011 A³ H^m K^j A S` |
| r=3j+1, any n | 16n+14j+16 | D0 | L | `K^(n+j+1) A S` |
| r=3j+2, n≥1 | 6n+14j+21 | wide A0 | `1 pair(drop₁((110)^(n−1)111)) L` | `P K^(j+1) A S` |
| r=3j+2, n=0 | 14j+18 | D0 | `01 L` | `K^(j+1) A S` |

The r=3j+1 row removes the entire fresh bank without reading old left.
The r=3j+2, n≥1 row instead creates a new leading 1. If S starts
with W = `1101`, the leading A joins it into one more K. If n=0 and
L begins with 1, three further defined moves reach D1. Thus
`P A^(3j+2) P S` with left `1L` is an infinite **prepared** halt
family, in 14j+21 defined moves. It is not blank-rooted.

## Separator provenance and the nine-zero guard

At thin A1 with left beginning in a leader 1, the first D0 sweep
has a virtual leading digit 1; append the paired old left digits
after it. Consume complete `11b` groups and charge 8 or 10 each.
After g≥1 such groups, residual digits `0c` give wide A0 with left
`c U`, right `P K^g P S` (where S was the thin payload), and three
more moves. When c=1 and U is an aligned pair bank, the next whole
episode safely erases adjacent `11` under the already-proved right
language. A different residual `10b` gives a **thin** return with
right `P P K^g P S` after six moves. This branch is real, including
g=0: prepared thin A1 with left `1` and right `101101` gives thin
A0 with empty left and right `10110110101` in 15 moves. Thus the
eight observed wide births do not exhaust the possible sources.

The exceptional grouped chain at 9147 requires only the finite
guard `10101 0^9` on left at D0. It restores `10101 U` after
57 moves, with U arbitrary, and preserves the inherited right suffix.
Eight zeros followed by a 1 do not suffice. The guard does not imply
anything about adjacent `11` inside U.

Independent literal replay checked 16,800 scan and residue cases,
247 prepared halts, 800 guard variants, and both thin source branches.
In the unchanged blank-derived prefix, eight separator births match
the wide source above. Only the 9147 birth uses the exceptional thin
chain; no latent birth or pair of payload separators appears in that
sample. This does not exclude either phenomenon later.

Reproduce:
```sh
LEAN=/path/to/lean bash bb6/recheck-f368-separator-residue.sh
```
