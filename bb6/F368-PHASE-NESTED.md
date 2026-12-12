# F368: three long prepared halts share a 24-move terminal gate

Machine: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`, D1 undefined, group 265. Use head-outward P=101, A=01, K=011101, M=011.

`F368PhaseNested.nestedMarkerHalt` checks the same exact last 24 moves for **arbitrary** old tails: A0 with left `P A P L` and right `P M 0 R` reaches D1 with left `A L` and right `P M K 0 R`. The two left markers are the missing interaction in the single-marker protection: the right turn exposes the first P, the first P is peeled, and the remaining A over the second P triggers the five-move halt. Lean checks the entire 24-move reduction directly with no axioms.

The independent literal audit identifies this exact gate in three longer prepared executions, with empty inherited left or any of six tested left tails:

| Input right, after initial P | D1 time | Gate time | Gate right, after P M |
| --- | ---: | ---: | --- |
| `KAAKAAKAAKKAA` | 444 | 420 | K⁶ |
| `KAAKAAKKAKAAA` | 484 | 460 | K⁶ |
| `KAAKAAKKAKAKA` | 700 | 676 | K⁷ |

The three traces arrive with left `P A P A L` and do not read any original left bit on the way. The exact local terminal rule is stronger than the finite trace check. It does not show that the full nest occurs when starting from blank. This gives a specific target for origin analysis: track when a right marked turn can expose two left restart markers with exactly one A between them, rather than considering all three prepared trajectories independently.

Reproduce with `node bb6/f368-phase-nested-audit.cjs` and `LEAN_PATH=bb6 lean bb6/F368PhaseNested.lean` after compiling imports with Lean 4.36.0-rc2.
