# F368: the terminal double-K family

Machine group 265: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
D1 is the undefined query. No blank-tape verdict is established here.
Write tape words from the head outward. Let P=101, A=01 and K=011101.

## Exact prepared counts

At A0, old left `011 L` and right `P A^(1+3m) K²` reach D1
after **77+14m** defined moves, leaving L and the right word
`P K^(m+2) A³`. The tail L is fully symbolic. The clock comes from
m six-move loads, a 64-move turn-and-boot, m+1 eight-move unloads,
and a five-move cap. Independent primitive replay checked all
320 prepared instances and both final halves across 112,000 moves.

The trailing variant `P A^(1+3m) K² A^(3t)` is a distinct family:
its clock is **77+14m+14t**, leaving `P K^(m+2) A³ K^t` and L.
The extra t blocks load to the left and unload into the right after
turning, while the rest of the finite boot leaves that tail intact.
This is a prepared-tape theorem, not an exclusion for general t.

## Origin exclusion for the terminal case

With **exact** old left `01101` or `011001`, no member of the
terminal family appears at a certified blank-run return point.
This condition does not cover every left word starting with `011`.
The two target families are excluded by a 78-state backward guard,
with two nonempty predecessor fronts. The checked output transition
proof has 2,345 rows, and its separate language agreement has 595 rows.
Two states suffice to verify rejection for every repetition count,
including arbitrary exterior zero padding.

This uses the older 407-state framed base, not the later right-width
16, right-marginal or short-left proofs. The earlier 114-state base
did not close in the eight-layer backward check. The model scripts
also reproduce the alternatives requiring the later width base (77
states), or the width and right marginal together (53 states).

The literal trail starts at the seven-move blank cut and closes
under the selected positive-time returns. A real D1 within an episode
remains possible, as do the other known prepared halt families. In
particular, the terminal exclusion does not extend to an arbitrary
trailing exponent t: model checks for fixed t=1,2,3 did close after
adding the newer model guards, but t=4,5,6 remained open in that
ten-layer test.

~~~sh
node bb6/f368-late-double-k-candidate.cjs framed json
node bb6/f368-generate-late-double-k.cjs audit
node bb6/f368-late-double-k-columns-audit.cjs
bash bb6/recheck-f368-late-double-k.sh
~~~
