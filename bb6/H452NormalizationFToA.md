# H452: from the first F-four bank through the first A-long bank

`H452FourEvenNormalizeFToA.lean.inc` adds two conditional transfer theorems
checked against the actual stack-step semantics by the pinned literal bridge.

After the first paid F-four bank, the left tape starts with O1 W4 before an
arbitrary suffix. The right tape starts with Z1 O1 and has seven even W widths
(a,b,c,12,d,e,f), separated by O2. Even widths at least (2,4,8,50,190,2)
for (a,b,c,d,e,f) suffice for the exact connector. It uses 104 single
macro transitions plus five paid tall B cores at rail depths 4,4,3,3,2
for an exact total of 11,817 macro transitions. The right output is
(d−40,e−164,f+656); the left output adds the explicitly stated stencil
before the same arbitrary suffix. Widths here are physical, one greater than
the stored Lean value.

If d=6j+46 for j≥1, c≥2j+6, and e≥24j+166, another 1,728j macro
transitions end with first right width W6, right packet
(6,e−164−24j,f+656+96j), and left fuel c−4−2j. The first right width
prevents an additional A-long repeat. That is not machine halting.

The large prepared normalization fixtures for later buried events 2 and 12
both satisfy the W6 branch arithmetic. Each fixed connector was also replayed
one macro at a time in the BigInt model at those actual-size widths; the
result matches the corresponding counted-model checkpoints. This does not
prove the needed entrance ancestry or a full return to the normalized
family from blank.
