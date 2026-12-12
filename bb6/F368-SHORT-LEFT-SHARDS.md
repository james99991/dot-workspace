# F368: bounded old-left words, unbounded right tapes

BB(6) community group 265, `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
D1 is the undefined query. No blank-tape verdict is established here.

This search partitions the [exact stopping language](F368-STOP-RECOGNIZER.md)
by old-left word before taking successful predecessor cones. It does not
impose a right-size or move-count bound. The fixed 433-state model guard
excludes all stop inputs with left length at most six, except the exact
old-left words `01101` and `011001` at A0. The left bound concerns the
encoded old-left list; the intended physical canonical split omits
exterior zero cells. At A1 there is no exception. The two A0 words
have identical permitted projections onto the right tape in the prior
domain. This comparison is by two-way automata inclusion, not sampling.

In the same model the exception pair is also excluded when the outward
right word is `P K* A*` or `P A* K A*`, with P=101, K=011101, A=01.
The separate 107-state incremental packet audit rules out
`P A* KKK A*`, `P A^(3i) KK A^(1+3j)`, and
`P A^(4+3i) KK` for the exception pair (nonnegative i,j).
The remaining double-K ray with exactly one leading A is not covered.
For `P A* KK A*`, seven of nine before/after residue pairs are empty in
the compact base, one closes and the `(1,0)` pair needs extra work.
The broad two-K language and a trailing unrestricted K bank did not close.

The model audit checks forward image and successful preimage, keeps the
seven-move blank cut, and confirms that the compact guard still admits
prepared A0 L=`01101`, R=`101011010101010101010101010101`, a literal
19-move stop. This is a regression against inferring nonhalting from
the guard. The incremental packet guard also keeps that witness.

## Checking the compact result

The candidate Lean check explicitly computes the acceptance exclusion
for the short-left DFA (two exact holes), starts the stable physical
language at the literal seven-move blank cut, and checks its positive-time
returns. Its 5,905 agreement rows, 19,995 successful transition rows and
7,024 stopping-language rows are emitted by the generator and checked in
shards to bound compiler memory. The standalone `encodedLeftShort` shape
lemma passed Lean; full numerical verification is pending in CI.
The packet subfamilies above are **model-only** in this checkpoint.

~~~sh
node bb6/f368-left-shards-candidate.cjs compact json
node bb6/f368-left-shards-candidate.cjs packet json
node bb6/f368-generate-stop-left.cjs audit
bash bb6/recheck-f368-stop-left.sh
~~~
