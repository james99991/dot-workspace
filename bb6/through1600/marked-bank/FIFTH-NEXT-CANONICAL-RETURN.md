# H452: canonical reuse on the next prepared return

These results concern the prepared post-W10 continuation. They do
not show that the blank run reaches this donor.

- **215,510 → 215,568:** a 58-dispatch entry reaches the canonical
  B frame in 292 stack macros. In physical widths, E starts on
  `O3 W_a Z2 W_b Z2 W_c ++ L` and `W2 O2 W_N O2 W10`.
  It ends in B on `O3 W_(a+2) Z1 W_b O1 W_(c−1) ++ L`
  and `O1 Z1 O1 W_(N−4) O2 W26`. The guards are a odd ≥3,
  b and c even ≥2, N even ≥6. It uses two singleton tall cores
  at offsets 11 and 19 and one two-width short core at 44.
  All 960 synthetic paying cases and the prepared tape matched;
  384 underpaid cases with N=2 or 4 did not follow the route.
- **215,568 → 258,204:** 1,292 full blocks match
  `bH452NormalizeTallShortSweep`, the existing Lean fold. The
  left frame consumes one width; the right bank adds a new head
  and charges 12·4^i to each old nonterminal physical width i.
  The old terminal receives the same credit. Each block contains
  two cores at offsets 0 and 19.
- **258,204 → 258,237:** one narrow ordinary block, with d=0
  and left tail `O2` in the same `bH452NormalizeTallShort33`
  theorem. The right transfer is unchanged. The resulting left
  physical widths are 418,867,589; 7,149,314; and 1. The
  combined 1,293-block clock is 288·(4^1293−1)−1293.
  The narrow geometry also matched 135 synthetic banks.
- **258,237 → 258,345:** the exact tape and clock match the
  existing `bH452NormalizeEndOfSweepToTurn` guarded 108-dispatch
  rule. It prepends W_(a−16) to the bank and charges 60·4^i
  to old nonterminal width i, crediting the terminal. With n
  incoming widths the exact clock is 1080·4^(n−1)+14.
  The model checks the stronger complete-pass prepayment:
  for q=252 each original interior rail and fresh deposit
  satisfies the stored-width ledger to the end of the full
  transfer. It is not a blank-tape proof.

```bash
node audit-late-canonical-return.cjs ../.. \
  fifth-repair-input/scale2592-proposal.jsonl \
  fifth-repair-input/uncertain-ranges.json
```
