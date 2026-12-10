# H452: small exposed prefixes for the two early post-W10 gaps

The input tapes here are prepared. The audit checks exact full tapes,
all accelerated branch choices, and exact macro clock on each call.
These findings do not establish that blank reaches the proposed W10
exit or these gaps.

In each gap, retain a small prefix of each tape side. The entire
remaining left tape is unchanged and unread in the model test.
The remaining right bank receives a uniform geometric sweep with
base fee f: each nonterminal physical width i pays f·4^i, and the
last width receives f·4^i. The audit checks that all original deep
widths can pay their share and independently repeats the same
local route with two entirely different large trailing widths.

| Prepared gap | Exposed left tokens | Exposed right tokens | Actual deep widths r | Final deep fee f | Exact stack macro clock |
| --- | ---: | ---: | ---: | ---: | --- |
| 86,963 → 87,216 | 40 | 4 | 147 | 315,529,120 | 1,419,881,040·4^r − 31 |
| 93,600 → 93,924 | 74 | 1 | 495 | 26,650,273,304,640 | 119,926,229,870,880·4^r + 94 |

The first right prefix is `O1 Z1 O1 W_v`, the second is `W_v`.
After each prefix the deep bank begins with an O2 separator. At an
accelerated call whose explicit prefix has k old widths beyond
the head, the deep fee increases by q·4^(k+1), with q=4 for a tall
core and q=2 for a short core. This is the same split as the checked
generic Lean pullback theorem `dTwoFloorCoreBudgetPullback`.
The last fee therefore covers every earlier deep obligation, but
the exposed widths must still pass their individual guards.

```bash
node audit-early-w10-gap-envelope.cjs ../.. \
  fifth-repair-input/scale2592-proposal.jsonl \
  fifth-repair-input/uncertain-ranges.json
```

Setting `H452_GAP_LEAN=/tmp/gap-shards` emits experimental Lean
shards with the exposed numerical prefixes and arbitrary tails.
The emitter is a proposal generator. The audit itself does not
verify the shards in the kernel.
