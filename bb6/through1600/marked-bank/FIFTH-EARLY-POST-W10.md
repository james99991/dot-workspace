# H452: early transfers after the prepared W10 exit

This is a finite conditional continuation of the prepared W10 tape.
It does not establish that the blank run reaches W10.

## Two exact finite folds

**Paid B transfer, 336 copies at calls 87,216–93,600.**
From `O2 W_a Z1 W_b ++ L`, the left side becomes
`O2 W_(b−1) ++ L`. The right bank gains a new `W_(a−1)` at
its head. At original index i, each old nonterminal width pays
8·4^i, the terminal gets the same credit, and the old index 0
loses one additional unit. There are 18 literal moves and a
single short core. For n old widths the clock is 36·4^n+5.
A freshly deposited width that must fund k more transfers
passes the local scalar test a ≥ 4+8·(4^k−1)/3 for k≥1.
The initial bank prepays once per rail. The exact pass clock
starting with n old widths is 12·4^n·(4^k−1)+5k.
The measured initial n was 160.

**Literal B transfer, 778 copies at calls 93,924–102,482.**
From `O2 W_a Z1 W1 Z1 W_c ++ L`, the left side becomes
`O2 W_(c+1) ++ L`. On the right, `W_v ++ R` becomes
`W_(a+1) O2 W_(v−1) ++ R`. The guard is a even ≥2, c odd ≥1
and v odd ≥3. The next live head remains odd ≥3; the tail
is untouched. All 11 moves are literal, so no deep-bank
budget is required.

Pinned Lean verifies the two moves and arbitrary finite folds:
`h452EarlyPostW10Paid19`, `h452EarlyPostW10PaidFold` and
`h452EarlyPostW10ElevenFold`. The replay matches both full tapes
and exact clock on all 14,942 counted calls, plus 180 synthetic
paid inputs and 128 synthetic literal inputs. The following
30-literal junction is also checked by `h452EarlyPostW10ToReverse`
and independently replayed on the prepared tape and 32 synthetic
inputs. It moves to A with `O1 W1 O2` on the left and
`W1 O2 W_a O2 W_(v−1) ++ R` on the right, from
`O2 W_a Z1 W1 Z1 O1` and `W_v ++ R`.
The two remaining gaps at the prepared scale are 253 and 324
counted calls. This still does not join any part of this phase
to the authentic blank run.

## Recheck

Use Lean 4.36.0-rc2 with prebuilt `CanonicalRenewal` and
`ShallowD2Core` on `LEAN_PATH`.

```bash
node emit-early-post-w10.cjs ../.. | cmp - H452EarlyPostW10Literal.lean
for m in H452EarlyPostW10Literal H452EarlyPostW10 H452EarlyPostW10PaidFold; do
  lean -o "$m.olean" "$m.lean"
done
node audit-early-post-w10.cjs ../.. \
  fifth-repair-input/scale2592-proposal.jsonl \
  fifth-repair-input/uncertain-ranges.json
```
