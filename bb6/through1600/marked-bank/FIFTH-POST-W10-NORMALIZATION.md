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

## Whole-pass budget and the repeated junctions

`H452PostW10GrowingBudget.lean` checks a sufficient one-shot budget
for the growing fold. With one odd right width initially, there is
no initial deep bank to prepay. Each fresh deposit then only has to
cover its own remaining horizon: for k more growing blocks, the
stored parameter a of the depositing frame must satisfy
`4^(k+1) ≤ 2*a+4`, equivalent to the physical inequality above.
The theorem `h452PostW10TransferOneWidth` checks the exact tape and
clock for a whole finite pass under these local inequalities.
Independent replay checked all 2,589 deposit inequalities on the
two prepared passes; the tightest nontrivial ratios were 15 and 4.

Two shapes connect the measured passes:

- **A to B** (111577→111630, 163483→163536, and 215429→215482): starts with
  `O1 W1 Z2 W_a ++ L` and the singleton `W_b`, where a is even
  ≥2 and b odd ≥5. It returns with `O2 W_b O1 W_(a−1) ++ L`
  and `W7` after exactly 105 stack macros (53 dispatches).
- **B to A** (154332→154411 and 206271→206350): starts with
  `O2 W_a O1 W1 O2` and n≥2 old widths, with a odd ≥7, first
  old width odd ≥15, and remaining widths even. It changes the
  left side to `O1 W1 O2` and prepends `W1, W_(a−3)` to the bank
  (with O2 separators). The old head pays 13, each old interior
  width i≥1 pays 12·4^i, and the old terminal receives that amount.
  The three tall calls fall at offsets 10, 40, and 48; the clock is
  54·4^n+19. The audit checks both prepared full tapes and another
  560 synthetic banks, including widths at the payment threshold.

Still open: the prepared entry gap (86963→102512) has 365 compressed
calls, and the final A-to-B junction returns with W1 on the left, too narrow
for the ordinary growing transfer. Its following 28 dispatches
reach the prepared donor at 215510. No invariant yet carries these maps
through that exception or links the whole phase to blank.

Recheck the new kernel theorems with
`bash recheck-post-w10-normalization.sh ../..` and the pinned
`CanonicalRenewal` and `ShallowD2Core` imports on `LEAN_PATH`.
`h452PostW10TransferToReverse` and `h452PostW10TransferOneWidth`
have only standard Lean axioms. The A-to-B junction is checked by `h452PostW10ReverseToTransfer`.
`h452PostW10SmallExit` checks the final 28-dispatch exit when its
left side is `O2 W_b O1 W1 Z2 W_c ++ L` and the right side is
`W7`. The output is E, `O3 W_(c−1) ++ L` on the left and
`W2 O2 W_(b−1) O2 W10` on the right, in exactly 80 macros.
The later segment, including these local junctions, remains conditional.
See [the earlier transfers](FIFTH-EARLY-POST-W10.md) for the part of
the same prepared continuation preceding the first A reversal.
