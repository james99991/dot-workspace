# F368: decide a whole normalized episode from one left classifier

Exact table: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
This is **not** a blank-tape verdict.

After the normalized right sweep, F368 reaches D0. The left begins
with a deposited zero-first pair; the right begins with its zero
delimiter. The first D packet is therefore only one of these:

- `00b`: return to nonthin A in 3 moves.
- `011`: stop at D1 in 3 moves.
- `010`: push P=`101` onto the right and continue with the ordinary
  thin scanner, now in P mode.

Those are exactly the decisions obtained by booting the published
thin scanner at empty **QP**. The first-pair zero is essential: it rules
out the other first packets. `wideEpisode` checks the resulting
halt-or-exit alternative against the literal zipper semantics for
arbitrary finite input, including a thin subepisode when one occurs.

## Observer and safe families

The deposited digits are read on the left in reverse order of
creation. On five states (QP, pending 01, P:0, P:1, escape), the
pair-digit functions for 0 and 1 are respectively
`[4,2,3,0,4]` and `[1,3,2,0,4]`. QP:00 is merged with escape
because neither can ever reach acceptance. Scan right from identity
and precompose by the function for each new digit. The final function
at QP gives the single old-left classifier; JS enumerates 110
reachable functions.

- **Pure pair bank:** `widePairedSafe` proves that every such left
  input, padded by zeros and with arbitrary finite normalized right,
  reaches its next nonthin A without halting.
- **One leading seam:** if a leading 1 is followed by a pure pair
  bank, only the pending-01 classifier can halt. On head 0, the
  seven-bit right prefix **1010111** alone excludes that classifier.
  The induced row is `[4,2,3,0,4]`, independently of every farther
  right bit up to or beyond the delimiter. `seamPrefixSafe` checks
  the resulting local safety theorem with an arbitrary number of
  paired right inputs and an arbitrary right tail after the delimiter.
  It does not assert that every subsequent authentic seam has that
  right prefix. Head 1 is always safe for a single seam
  (`headOneSeamSafe`), and right PQQ is safe even at head 0
  (`seamPQQSafe`). Thus F exits of thin mode on QP and QQ are safe
  if they preserve the single-seam shape. `groupThenSeam` shows why a
  direct F exit immediately after a complete group has the safe PQP
  prefix: the group pushes QP and F pushes P.

## Independent checks and the closure obstacle

The audit compared the observer with the separately written two-sweep
model on 131,072 prepared inputs: 16,996 stopped directly and 6,175
stopped after a thin handoff. On the existing 73,000-return blank
diagnostic prefix, the 310 wide entrances had 284 pure pair banks and
26 leading seams. All 26 passed the seven-bit guard; none of these
counts establishes an invariant.

Prepared failure: head 0, empty left, right `101011100101` passes the
local test. After 15 moves it gives left `10101`, right `1010101`,
head 0. The new seam has the bad classifier and reaches D1 directly in
the next wide sweep (38 defined moves total). Lean checks the literal
stop; Node independently checks the intermediate tape and final
undefined query. This disproves closure of even the class “pure bank
or guarded single seam” on arbitrary prepared tapes. The remaining
obligation is the **authentic** wide return relation, not the thin
classifier or an increased simulation horizon.

Reproduce with:
```sh
LEAN=/path/to/lean bash bb6/recheck-f368-wide-gate.sh
```

### A stronger closure attempt also fails

All 310 measured wide entrances have first deposited digit 1
(equivalently, the penultimate right pair has data bit 0).
That rules out the simplest direct seam from an empty group, where the
first two deposited digits would have to be 01. Among the 26 observed
seam births, four came from a wide return after at least one group,
and 22 from a thin F exit with right prefix PQP.

Adding that penultimate-pair condition still does **not** close the
prepared family. Head 0, left `1`, right `101011101111101` satisfies
both it and the seven-bit seam guard. After 43 defined moves it returns
at head 0 with left `101011`, right `10101110101`: the left now has more
than the permitted one seam. It reaches D1 after 85 moves total.
Lean checked the literal 85-move stop and Node checked both tapes
and the final undefined query. A useful invariant must constrain
the inherited old-left alignment or the right structure beyond the
last-pair test. Neither prepared example is blank-reachable evidence.
