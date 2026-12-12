# F368: exact blank-run reduction to a stopping-language question

Machine group 265, `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
The undefined query is D1. No blank-tape verdict is established here.

The original successful-return transducer omitted D1 paths. It
certified many unreachable prepared halt families, but successor
closure alone could not prove that the blank run never halts during
an episode. The new bridge retains the absorbing halt state.

- [F368ClassifiedEpisode.lean](F368ClassifiedEpisode.lean):
  `classifiedPhysicalPaths` identifies the buffered bank's terminal
  state in **both** literal cases, D1 and positive-time return.
- [F368StopRecognizer.lean](F368StopRecognizer.lean):
  `blankHaltIffTrailStop` proves that literal blank reaches D1
  exactly when a reachable selected blank-rooted anchor has a
  stopping bank. In one direction it constructs arbitrarily late
  positive-time returns under the negated stopping-bank condition,
  contradicting any literal D1 endpoint. The converse concatenates
  the certified blank prefix with the actual stopping episode.
- `recognizesClassifiedStop` proves that every such stopping bank
  admits an accepting path in the symbolic stop recognizer,
  including the two implicit right-padding modes. Thus
  `noBlankHaltOfGuard` makes language exclusion sufficient
  for a nonhalting proof. It makes no claim that the current
  reachable-language approximation meets that condition.
- [F368StopGraph.lean](F368StopGraph.lean) lists the reachable symbolic
  states and checks every transition among them. This is a finite
  alphabet graph whose stop-language recognition is not limited
  to short tapes or to a finite prefix of the blank run.

This narrows the remaining task to one disjointness/closure certificate
grounded in the machine rather than in a candidate stop classifier.
Proof strategy: intersect the finite stop recognizer with a blank-rooted
invariant under all successful returns. For any residual word, trace its
successful predecessors, and either connect it to the checked seed or
derive a shape exclusion that persists under returns. Prepared stops
admitted by an approximate invariant are not blank-run witnesses.

## Independent audit and residual words

The exported 54-state nondeterministic graph minimizes to 34 deterministic
states. [The independent Node audit](f368-stop-graph-audit.cjs) verifies
agreement with the prior independently coded stopping classifier on
the entire earlier allowed language. This tests the export without
assuming that agreement as a Lean axiom.

In the refined domain, the shortest stop is a prepared 21-move example
with left `1` and right `101010110101`. Retaining the seed and repeatedly
intersecting with the exact successful image gives survivors after one
through four rounds that really take 35, 77, 19, and 19 literal moves
respectively. The fifth image hits the current automaton cap. This
is a concrete obstruction to that finite image strategy, not an
authentic stopping path. The earlier 30-bit right word is separately
excluded by a 583-state backward cone in the **model**; its new
literal-boundary certificate is a separate check.

[Three shorter read frames](F368MoreStopFrames.lean) check 19, 21 and
35 literal transitions to D1, all with symbolic outer tails. The
19-move case needs only `1010110` on the right, one fewer bit than
the earlier sufficient frame. The 21-move case reads `101010110`
on the right and a single 1 on the left. The 35-move case reads
`1010101010100` on the right and `011` on the left.

The [backward audit](f368-next-recognized-frame.cjs) excludes all left
continuations of the three exact right words below, in the encoded
return model. It checks exact preimage inclusion and independent
forward-image exclusion. Broadening the 21- and 19-move frames to
arbitrary right tails hits the DFA cap, as does replacing the fixed
30-bit right word by tested unbounded alternating-length progressions.

| Left prefix | Exact canonical right | Exclusion states |
|---|---|---:|
| `1` | `101010110101` | 72 |
| `011` | `10101010101` | 131 |
| `011` | `10101011101011101` | 188 |

Replay commands:
~~~sh
node bb6/f368-stop-graph-audit.cjs classifier
node bb6/f368-stop-graph-audit.cjs
node bb6/f368-next-recognized-frame.cjs 0 1 101010110101 exact
node bb6/f368-next-recognized-frame.cjs 0 011 10101010101 exact
node bb6/f368-next-recognized-frame.cjs 0 011 10101011101011101 exact
~~~
