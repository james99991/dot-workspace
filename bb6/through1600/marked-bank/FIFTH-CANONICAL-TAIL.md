# The 101 calls from H452's canonical exit to the first payer

The conditional `BB6.H452.Symbolic.CanonicalTail101Sound` kernel
certificate starts from the proposed exit of the 1,141-repeat canonical
sweep. It checks the next 101 calls: 95 literal macro transitions, four
accelerated tall B cores, and two accelerated short B cores. On this
1,293-rail entry the exact elapsed time is `3384*4^1292-7` word-stack
macro transitions. The right bank grows to 1,295 rails. The entry
allows arbitrary independent even offsets on the 1,286 rails behind
seven fixed head rails. The conditional theorem does not show entry
from blank. The farthest linked blank prefix remains 5,341 calls.

Local Lean 4.36.0-rc2 accepted the theorem with
`[propext, Classical.choice, Quot.sound]`. Rebuild from this directory:

```bash
node emit-canonical-tail-101.cjs ../.. \
  fifth-repair-input/scale2592-proposal.jsonl \
  fifth-repair-input/uncertain-ranges.json > canonical-tail-101.json
python3 emit-full-symbolic-certificate.py canonical-tail-101.json \
  CanonicalTail101 > H452CanonicalTail101.lean
```

Source SHA-256: `901440de4ccbb19ee30f13c8000d5929b45c0750c48a28ec83dd0ef9df5e4584`.
Object SHA-256: `dda01c1459a77d28c64ae434e35a6b17148debad0eff49ab8dcff84c2d1d6348`.
The Node generator proposes the schedule and values. Lean checks the
replay, all guards used by acceleration, and the postcondition.

The exact-map audit shows each old deep rail moves two indices away
from the head and loses `188*4^i` units of width (the final rail gains
that amount). Per-core debits at old index `i` are normalized to
`4+8+16+32+64+64=188`. The next, separately verified, 34-call connector
subtracts another 32 original units. The initial reserve of the
limiting old rail is 251 at head-outward index 1143; it is 3 after those
101 calls and 1 after the 34-call connector, at index 1145 in both cases.
In the canonical transfer's prepared affine vector the sixteen symbolic
input offsets affect output indices 782 through 796 and 1144, not
1143. The audit is a guide to the exact root join, not that join itself.

Next: validate the formula-backed deep left bank, apply the existing
1,141-repeat theorem to the real 5,008-call checkpoint, then link that
output through these connectors.

## Variable-length certificate

`H452CanonicalTailParametric.lean` checks the same connector without
fixing the bank length. The seven shallow right rails and shallow left
entry remain fixed. For any deep right bank `R` with
`ClockBudget 3080192 R`, the result places it two rails farther from
the head as `clockSweep 3080192 R`, with exactly
`3384*4^(R.length+6)-7` macro transitions. The budget is 188 units
at the original first deep index 7, with the usual parity constraint.
This directly uses the pinned macro-step relation and the certified
B-core theorems, not a series of tests at selected bank lengths.

To regenerate, set `H452_PAYER_FRAMES=1` on the Node command above,
then use `python3 emit-canonical-tail-parametric.py canonical-tail-101.json`.
Local Lean verifies `BB6.H452.h452CanonicalTail101` with only
`propext`, `Classical.choice`, and `Quot.sound`. Object SHA-256:
`afc3a8f0c97f3503c0343f5d54b01bdd8b9328ac4d459e2081a5a89be993c6d5`.
