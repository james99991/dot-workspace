# F368: seven actual stop guards and their exact predecessor cut

The earlier closed graph proved safety provided every authentic
clean-boundary polynomial has X-valuation <=302, where X=1+z.
That bound was only a sufficient cap, not the machine's stopping
condition. Extending the **guarded closure** while keeping failures
as terminal edges gives a sharper conditional problem, rather than a
longer blank replay.

For every block with valuation r <=309, starting from the exact clean
seed suffix, the independently transcribed grammar has:

- 464 clean suffixes, including the original 457. Every successful
  allowed return ends in the same 464-suffix set.
- 143,833 defined complete blocks and precisely seven failing
  final-D guards: one at r=303 and six at r=307. All six r=307
  guards lead to the same buried suffix when they fail. None of the
  pending queries inside the allowed blocks fail.
- New suffixes outside this 464-suffix set first appear at r=310.
  This finite closure does not certify anything above 309.

Thus at this resolution nonhalting follows if the actual blank-rooted
orbit stays within 309 and avoids those seven exact pairs of suffix
and valuation. The earlier published Lean result is for the original
cap <=302, not this new closure; the new table has been independently
computed and audited in Node.js against the same normalized rules.

## Backward cut: 98 exact cylinders

Write an incoming safe block as P=X^p(1+XH), Q=L+z^e H.
Scan every incoming edge to the seven bad suffixes of the extended
closed graph, remembering the prescribed *next* valuation t=303
or t=307. There are exactly 98 such edge/target pairs. Every one
has L=1+z+...+z^(e-1). This gives a simpler exact identity:

    XQ + 1 = z^e (P / X^p).

It follows that the predecessor polynomial is in the indicated
dangerous cylinder precisely when

    P = X^p z^(-e) (1 + X^(t+1))  mod X^(p+t+2),

with that edge's source suffix. The unit z^(-e) can be replaced
by z^((-e) mod 512), since z^512=1+X^512. This automatically
includes exact valuation p of P and exact valuation t of Q. The
root itself is not a bad suffix; any first bad pair with all earlier
valuations bounded by 309 must therefore have a predecessor in
these 98 cylinders. This is a finite **target set for a future
authentic-orbit exclusion proof**, not yet such a proof.

The original 303 basin has only 11 incoming edges, each with
p between 215 and 223. That almost suggests looking only for an
earlier high valuation. **It would miss the 307 basin.** One of
its six suffixes has a unique incoming block of valuation **1**.
Its least-degree input is degree 309. The independent literal
simulator for the exact F368 table reaches undefined D1 after
**5,281,027** defined transitions from that prepared tape.
The actual blank machine has not been shown to reach that tape.

## Reproduce

From the repository root:

```bash
node bb6/f368-adaptive-suffix.cjs bb6 309
node bb6/f368-extended-guard.cjs bb6
```

The second command regenerates the 98 cylinders. Their compact
closed form is checked against the separate general pullback
routine, and the forward word-stack rules replay two representatives
of each cylinder to the indicated failure. The literal witness
is checked separately without relying on the normalized replay.
