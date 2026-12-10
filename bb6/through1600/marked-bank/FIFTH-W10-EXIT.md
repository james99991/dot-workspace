# H452: the physical W10 exit after the marked digit phase

The candidate endpoint of the marked digit phase has physical right
head W10 (stored width 9). It is too short to use the 19-width re-entry
guard. This is a separate branch from the W12 endpoint of the earlier
prepared examples.

In physical widths, start in B with left
`O3 W_a O2 W_b ++ L` and right
`O1 Z1 O1 W10 O2 W_v1 ... O2 W_v(n-1)`.
Assume n ≥ 3 and a,b even ≥ 4, every nonterminal old v_i ≥ 2+8·4^i
and even, and an even terminal width ≥ 2.
In the counted model, two tall cores at offsets 0 and 8 and
46 literal moves produce the B state with left
`O3 W_(v1−32) O2 W2 O2 W_(a−2) O2 W1 Z1 W_(b−2) ++ L`.
The right widths at original index i ≥ 2 remain after an
8·4^i debit (credit at the terminal rail); W10 and v1 leave that bank.
The relative stack-macro clock is 36·4^n+8.

The original lower proposal matches at its 150-rail endpoint.
The independent test below also checks both complete tapes and the
clock for 2,016 minimum-reserve cases with bank lengths 3 to 30,
two opaque-tail samples, and a,b independently in {4,6,8,10,12,100}.
It also tests 406 ways of dropping one interior width by two: the
first core pays, but the second does not.

```bash
node audit-w10-exit.cjs ../..
```

This connector is finite; even a checked conditional contract does
not establish that blank reaches the W10 frame.
