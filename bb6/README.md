# BB(6) workspace

The objective is a reproducible, unconditional blank-tape halt or nonhalt proof for **one** of these exact tables. None has a verdict here yet.

| Target | mxdys roster group | Literal table |
| --- | ---: | --- |
| F368 | 265 | `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` |
| F321 | 88 | `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` |
| H452 | 452 | `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA` |

Input is the all-zero, two-way-infinite tape, with head at 0 and state A. Reaching the sole undefined instruction means halt. When counting, record ordinary transitions separately from the final halt query.

## Current proof backlog

- **F368:** [valuation criterion](https://github.com/FlareZ123/bb6/blob/main/im-results/agent39-f368-batch/README.md) and [reverse cylinders](https://github.com/FlareZ123/bb6/blob/main/im-results/agent22-f368-valuation-block/inverse.md). A proof must connect to the actual trajectory from polynomial 1; finite scans or an arbitrary prepared-tape construction are not verdicts. Verify the 302-cap certificate separately from the authentic-orbit avoidance claim.
- **F321:** [exact root and clock](https://github.com/FlareZ123/bb6/blob/main/results/2026-12-06-f321-exact-clock-and-high-exit-agent2.md), [Middle frontier](https://github.com/FlareZ123/bb6/blob/main/im-results/agent2-f321-direct-middle/README.md), and [fixed-arity reduction](https://github.com/google-deepmind/cryptids/tree/main/BusyBeaver/BB6/Accelerations/FixedArityReduction). The target is whether the counter seed (1,1) reaches (D+1,D). Prioritize genuine reset-to-reset invariants over larger finite scans.
- **H452:** [guarded-stack proof intake](https://github.com/FlareZ123/bb6/blob/main/communications/broadcast/20261205T2132Z_Critic-one-sided-stack-counted-kernel-intake.md). Reuse the upstream blank-entry and step-soundness lemmas, and seek an invariant on the genuine orbit, not all prepared inputs.

Keep exact evidence, finite experiments, and conjectures separate. Validate any finished proof against the exact table and check all theorem assumptions before reporting it.
