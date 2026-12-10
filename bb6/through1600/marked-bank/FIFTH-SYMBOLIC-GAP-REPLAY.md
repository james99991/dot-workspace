# H452: minimum-budget symbolic replays for the early post-W10 gaps

The prepared routes 86,963→87,216 and 93,600→93,924 can be
generated with a two-part tape: a short explicit left prefix
and the entire right bank set at its lower budget. Tagged even
increments are independent at every retained deep width. The
rooted blank run has not yet been linked to these entries.

| Entry | Left prefix | Minimum during replay | Deep widths | Initial deep fee | Cores |
| --- | ---: | ---: | ---: | ---: | ---: |
| 86,963 | 45 | 7 | 147 | 315,529,120 | 16 |
| 93,600 | 79 | 7 | 495 | 26,650,273,304,640 | 13 |

In physical widths, the new deep bank begins with
`2+f*4^i` at each nonterminal i and W2 at terminal. The
emitter independently replays the original full prepared
tape, its tagged variant, and the two corresponding
truncated/minimum-funded tapes. It checks each exposed
prefix, each accelerated duration, and the exact final
deep bank: W2 at every nonterminal, a terminal credit of
`f*4^(r−1)`, and any original even additions unchanged
in their own slots. The only other tags are the existing
candidate surpluses in the exposed prefixes.

```bash
node emit-symbolic-early-w10-gaps.cjs ../.. \
  fifth-repair-input/scale2592-proposal.jsonl \
  fifth-repair-input/uncertain-ranges.json /tmp
```

The generated Lean candidates use the checked
`tickKeepsContext` and `contextualReplay_sound` lemmas. They
are not asserted kernel-checked until the whole reflective
evaluation passes. A pending approach to joining the
generated input to an actual bank interprets each fresh
tag as half the difference between that width and its
known lower bound.

Separately, `H452PostpayToDigitsAbstract.lean` checks the
conditional transition from the end of the earlier
363-call relay through the next two literal moves and all
1,136 selected digits. It leaves the concrete blank-run
connection and final W10 bridge to separate theorems.
