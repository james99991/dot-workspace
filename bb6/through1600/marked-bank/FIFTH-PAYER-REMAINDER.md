# The coarse H452 reserve does not predict the whole repair

At the prepared short-budget failure (counted call 42,796), add 2 to
one right width at index 1145. This keeps its normalized budget at 1
and its width even. Everything else is unchanged. The two counted
orbits then agree in shapes and elapsed macro counts for 44,160 calls.
Their first split is call 86,956: the marked rail has moved to the
left head, where its exact width is W2 on one tape and W4 on the other.
The W2 tape takes a literal transition; the W4 tape admits a tall
accelerated B core.

The two prepared tapes then both return to donor shapes, but not the
same donor: the original reaches right parameter `2^2594` with 1,296
left widths, while the perturbation reaches `2^2582` with 1,290. No
width matches at equal head-indexed position. Both donors pass the
full token-shape test. These are experiments on prepared tapes, not
claims about entry from blank, and not a halt/nonhalt verdict.

Reproduce with:
```bash
H452_COMPARE_DONORS=1 node audit-post-payer-lineage.cjs ../.. \
  fifth-repair-input/scale2592-proposal.jsonl \
  fifth-repair-input/uncertain-ranges.json
```

This rules out using only the normalized quotient vector and parity
to predict the next donor. A useful closure invariant must retain
exact data or enough low-base-four digits on rails that can become
shallow, or prove safety for both output branches. It does not rule
out a conservative quotient-based invariant that covers both.

Separately, `H452CanonPayerWindow.lean` checks the scalar arithmetic:
in the original pre-relocation coordinates each later gate asks
for at least 252 units despite different debits and thresholds.
The interval 220–251 can fund both connectors while failing both
larger guards. That is a local mathematical result, not a proof of
closure across the entire fifth repair.
