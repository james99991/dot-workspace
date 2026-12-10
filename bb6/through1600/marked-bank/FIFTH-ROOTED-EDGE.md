# H452: from blank through counted call 42,911

The theorem `blankH452ReachPostpay42911` reaches the exact symbolic
configuration `rootedAfterPostpay115` from the true blank tape.
It extends the prior rooted cut at 42,796 by 108 original stack
macros and seven verified accelerated B cores. The proof uses all
507,904 units of the previously verified lower bound on the right
bank. It does not choose prepared values for the unknown surpluses.

Pinned Lean 4.36.0-rc2 verified the 115-call relay and its blank
join. Both depend only on `propext`, `Classical.choice`, and
`Quot.sound`. The reachability theorem hides the macro clock
existentially; the relay gives the exact sum of its local macro
increments. The counted call index is not a primitive TM step count.

Regenerate the relay from the independent pinned proposal using
the same emitter as the 363-call conditional route, with the
prepared focus matching its 115 local stencils:

```bash
node audit-postpay-near.cjs ../.. fifth-repair-input/scale2592-proposal.jsonl \
    fifth-repair-input/uncertain-ranges.json > /tmp/h452-postpay-near.json
H452_GL_COMPARE=/tmp/h452-postpay-near.json \
  node emit-rooted-postpay.cjs ../.. 115 > H452RootedPostpayEdge.lean
```

With the same pinned compiled prerequisites as the rooted transfer,
Lean-check `H452RootedPostpayEdge.lean`, then
`H452CanonPostpayEdgeReach.lean`. The next taller schedule still needs
the finer authentic reserve. This result is finite, not a halt or
nonhalt verdict.
