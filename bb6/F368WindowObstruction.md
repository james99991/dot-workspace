# F368: bounded coefficient windows cannot certify capped safety

This is an obstruction to a proof strategy, **not** a blank-tape halt or nonhalt result. It combines the [independently checked capped suffix graph](f368-replay.cjs) with the [exact backward-cylinder formula](f368-x-preimage.cjs). Run `node bb6/f368-window-obstruction.cjs` to reproduce the graph audit and examples. The new graph computation has not been transcribed to Lean.

## Every capped suffix leads to a fatal cylinder

For each of the 457 clean suffixes, the audit runs 303 consecutive pending queries, then tries a clean query. All pending queries succeed; for exactly one starting suffix the clean query fails. Every suffix reaches that fatal donor through capped blocks, with at most 228 queries under shortest-path weights. The exact valuation-303 cylinder at the donor is `P ≡ X^303 (mod X^304)`, where `X=1+z`.

Take a real clean-boundary polynomial `P`. Follow its own complete capped blocks until their cumulative count first reaches a chosen low-`X` precision `k≥1`, provided those blocks succeed within the cap. This count `n` is at most `k+302`. Append the shortest capped path from that suffix to the fatal donor. Pulling back the donor cylinder gives a nonempty fatal cylinder `R mod X^m` with `m≤k+834`. Every polynomial in it agrees with `P mod X^k`: a fixed block itinerary constrains one more low bit per prescribed query. In particular at the root, `P=1`, so for every such precision a prepared halt has the blank residue and the blank starting suffix. The least representative has degree at most `k+833`.

## At higher degree the aliases can also match both ends of the tape polynomial

In addition to the `k` low-`X` bits, let an abstract state record the exact degree `d`, the `b` low coefficients in the `z` basis, and the `t` leading coefficients in that basis. At any real clean boundary with `d≥k+b+t+833` and `t≥1`, this entire record is shared by a prepared halt:

1. Set `Δ=R−P (mod X^m)` and choose the unique `C(X)` of degree less than `m` with `(1+X)^b C(X)≡Δ (mod X^m)`. The divisor is a unit.
2. Take `P'=P+z^b C(1+z)`. Then `P'` lies in the fatal cylinder, and the correction preserves the `b` low `z` coefficients.
3. The correction's degree is at most `b+m−1≤d−t`, so it preserves the leading `t` coefficients and degree exactly. The prepared tape uses the same suffix.

The degree requirement does not rescue fixed windows on an infinite successful capped orbit. In a block with `P=X^r(1+XH)` and `Q=L+z^e H`, the leading degree of `L` is `e−1`; thus degree increases by exactly `e−r−1`, including when `H=0`. That increase is nonnegative because each pending query emits at least one symbol. The graph audit finds 2,121 zero-growth edges among 138,471 capped edges, and **no two zero-growth edges can be consecutive**. Every infinite successful capped run therefore reaches arbitrarily high degrees.

A proof that interprets every abstract record as all its polynomial completions cannot establish capped safety by any fixed widths of these three windows, even storing degree and suffix exactly. In fact, for those records the sum of the three window widths would eventually have to grow with degree. The obstruction does not rule out correlations that exclude the constructed middle-coefficient completions, history-sensitive invariants, or direct proofs on the authentic orbit.

## Checked examples

- At blank, low-`X` precisions 1, 8, 64, 256, 1,024 and 4,096 yielded prepared terminal itineraries. The 8-bit alias was independently replayed against the literal transition table to **D1 after 15,184,534 transitions**, head −5,738.
- At actual counted blank-run boundaries, windows of 8, 64, 256 and 1,024 coefficients each gave same-degree prepared aliases, with degrees 858, 1,027, 1,602 and 3,908. The 8-bit, degree-858 alias independently reached literal **D1 after 19,561,060 transitions**, head −7,674. The authentic degree-858 counted boundary is not the alias. At width 1,024 the alias also preserves a nonempty suffix.
