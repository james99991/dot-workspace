# H452: the two recurring shapes after the W10 exit

This is a finite continuation of the prepared lower proposal, not
evidence that blank reaches the proposed post-W10 cut. The measured
pass endpoints below are counted dispatches, not primitive TM steps.

## Repeated maps

The seven-literal A reversal consumes one right width and writes a
left Z2 packet. In physical widths its input is `O1 W1 ++ L` on
the left and `W_x O2 W_y ++ R` on the right, with x odd and y
even and positive. Its result is `O1 W1 Z2 W_(x+1) ++ L` and
`W_(y−1) ++ R`. The two tails are arbitrary. A proof by induction
runs any finite number of these reversals in precisely seven stack
macros per block.

The later 33-call B transfer starts on a different left and right
frame from the earlier canonical normalization. Input left is
`O2 W_a O1 W_b Z2 W_e ++ L` and input right is a nonempty width
bank headed by `W_v0`. Output left is `O2 W_b O1 W_(e−1) ++ L`.
It prepends physical W_(a−2), debits each old nonterminal width at
index i by 12·4^i, credits the old terminal by the same amount, and
subtracts an extra one at old index 0. The taller B core follows
13 literal moves; the shorter one follows another 18. The two
cores are the same previously checked generic B cores. For n old
widths, the relative clock is 216·4^(n−1)−1. For a transfer
pass starting with one right width, k blocks cost 72·(4^k−1)−k.

A newly deposited width a−2 that must fund k≥1 further growing
blocks owes 1+4·(4^k−1), including its one-time literal debit. It
can fund those blocks and stay at least 2 exactly when
a≥4^(k+1)+1. This bound is for that fresh deposit; it does not
replace the guards for the other widths or the left connectors.

## Prepared independent replay

From the same proposal, the full tapes and exact relative clock
match all 3,888 reversal blocks and all 2,589 transfer blocks.

| Block | Entry calls | Block counts |
|---|---|---|
| A reversal | 102512, 154411, 206350 | 1295, 1296, 1297 |
| B transfer | 111630, 163536 | 1294, 1295 |

Together they account for 112,653 of the 128,547 counted calls
between the proposed W10 exit and the donor at 215,510. The gaps
between passes, the final donor, and the connection from blank
are separate obligations.

```bash
node audit-post-w10-normalization.cjs ../.. \
  fifth-repair-input/scale2592-proposal.jsonl \
  fifth-repair-input/uncertain-ranges.json
node emit-post-w10-transfer.cjs ../.. > /tmp/H452PostW10TransferLiteral.lean
```

## Kernel scope

Pinned Lean 4.36.0-rc2 verified `h452W10Exit`,
`h452PostW10Reverse7`, `h452PostW10ReverseFold`,
`h452PostW10Transfer33`, `h452PostW10TransferFold`, and the
ledger's geometric charge and closed clock. Their axiom lists
contain only standard Lean axioms. The finite B fold still asks
for its stated width guards on each block; the prepared-model
audit is not a blank-path proof of those hypotheses.
