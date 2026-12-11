# F321: joining both inverse branches at the terminal diagonal

Exact machine `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`.
No blank-tape halt or nonhalt verdict.

Previous moving-High exclusions followed a unique backward route.
This step checks **both** possible parents on a whole terminal family,
then applies the moving-depth tests to the branch that survives.

## Exact join

For `d = 96j+85`, Lean proves that `(d+1,d)` is reachable from the
blank-derived counter seed **if and only if** `(42j+36,150j+127)`
is reachable. Both H and F are allowed at the original diagonal:

- Reverse **F H** ends at `(108j+93,84j+71)`: odd first counter,
  second counter = 3 mod 4, impossible.
- Reverse **H H H** ends at `(180j+160,12j+8)`: even second counter,
  shifted first counter = 2 mod 4, impossible.
- Reverse **H H F** gives the retained checkpoint. Forward F H H
  maps it to the original diagonal, with all guards checked.

This is an equivalence about the genuine seed, not a sampled
candidate list. One more forced H when j is even gives the exact
source `(234n+100,150n+62)` for `d=192n+85`.

## New all-scale exclusions

| Terminal d | Why it is impossible |
|---|---|
| 85 mod 384 | The surviving checkpoint's even parent fails divisibility. |
| 373 mod 384 | Both options at a second fork fail ordinary congruences. |
| 1045 mod 1536 | The even source has odd dyadic valuation. |
| 1429 mod 1536 | The forced Far tower peels to an impossible odd source. |

These disjoint exclusions remove ten of the sixteen residue classes
modulo 1536 in the original `d=85 mod 96` family. Lean restricts the
rest to `d=181 mod 384` or `d=277,661 mod 1536`.
The two parents for the first of those remaining arms are given by
`gate181RayParents`; it is not claimed that either is reachable.

Beyond the four lines above, the moving-High tests exclude four
further progressions: **2197+6144j, 9493+24576j, 29461+98304j,
46357+98304j**. These needed the branch join before the moving
valuation could be applied.

The independent BigInt audit checks the exact inverse alternatives
and replays the surviving route forwards for 2,304 ordinary
parameters and 12 very large ones, including 1,024 ordinary moving
rejections. Lean proves every displayed exclusion for arbitrary
natural parameters, without depending on the audit. The next
objective is to close the two retained arms, not to simulate further
from blank.

Reproduce with:
```sh
LEAN=/path/to/lean bash bb6/recheck-f321-branch-join.sh
```
