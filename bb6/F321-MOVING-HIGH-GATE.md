# F321: moving-depth exclusions before inverse branching

Machine `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`.
No blank-tape halt or nonhalt verdict.

Write A=a+2, D=d+3. If an authentic physical d is even and above
the reset levels, factor A=4^k U with U odd. The existing Far-tower
theorem forces an ancestor with shifted coordinates (U,X), where
C=A+D−6k and X=C−U. Moving through j forced inverse High steps
from this ancestor gives (C−j−X/2^j, X/2^j). A further inverse High
is forced whenever the shifted first coordinate is not divisible
by four and the present physical second coordinate is above reset.

The following tests use X≥96. They act on the exact odd part at
the depth you reach in the tower, not on a fixed residue of the
starting counter.

| C mod 4 | v₂(X) | Consequence for an authentic source |
|---|---:|---|
| 1 | 2 | v₂(C−2−X/4) is even. |
| 3 | 3 | Impossible: the second High inverse violates odd-first congruence. |
| 3 | 4 | v₂(C−4−X/16) is even. |

The first and third rows apply the existing even-second valuation
theorem once the shifted second coordinate is odd. The middle
row lands at an odd first coordinate and physical d≠1 mod 4.

Lean checks these generic rules and proves that **none** of the
following terminal second coordinates d can occur on the blank
run (j is any natural number):

- 211 + 6144j
- 1267 + 1536j
- 3571 + 6144j
- 1771 + 24576j

The fourth progression passes the new immediate test. Its unique
inverse route begins H F H H and reaches a second even source,
(2818+39168j, 716+9984j), where the two-High test applies. Thus the
method can be repeated after successful guards instead of being
used as a one-shot residue filter. The checked `closeAboveReset`
lemma also allows composing exclusions across **both** guarded
parents when they exist. Neither result closes all terminal
families or resolves phases 1 and 2.

Independent BigInt replay checks every forward guard in the forced
chains. Among 1,819 even High-parent candidates that pass the older
tests and X≥96 in 4≤s<65,536, the three immediate rules reject 605
(485, 90, 30). It also replays 96 instances of the fourth ray and
78 prepared Equal-only High halts for which a new screen rejects the
Equal parent. The 78 count is a replay result, not a Lean theorem
about those specific prepared anchor progressions.

The reset solver has an opt-in `rejectAuthentic` callback, which
prunes only singleton states and leaves its default prepared-state
enumeration intact. In a complete test at High count 12, the filter
reduces visits from 2,394 to 2,323 with the same three reset candidates.
At High count 36 it prunes 1,011 singleton nodes, but the search
still hits its cap.
The technique follows the moving-depth use of divisibility in
Pomme's proof, not Pomme's full progress argument.

Reproduce with:
```sh
LEAN=/path/to/lean bash bb6/recheck-f321-moving-high.sh
```
