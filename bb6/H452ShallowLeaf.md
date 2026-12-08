# The first unpaid core in the shallow H452 family

This is a local reduction, not a blank-tape halt or nonhalt verdict.

Take a D2 donor of scale N with h left W words. The marked word is
left index 3, with width D/2−δ, where D=N/256 and
δ=15250102·4^280+22. In the paired counted check, raising only that word
to D+2 preserves the exact count and one constant marked difference until
relative macro time 72N+5h+60. The marked word is then at right token
index 2h−9, in a tall B feed of length 2h+4 tokens. It has width
D/16−δ, short of the nonterminal budget D/16+2 by δ+2. The control
would cross that full core in 18N−19 macros. Replacing the marked feed
width by precisely its required budget also makes the virtual packet pay.

The actual route is not obtained by running the repaired packet.
The unpaid rail can be followed by the existing tall-core descent,
which proves that only already-completed siblings need to pay. For this
deficit the final child is 2 and the distinguished word becomes W2.
The new left suffix begins O2 W1 Z1, rather than the Z1 suffix from
the older buried-depletion bypass. The Lean connector
`bTallTwoWordReentry` crosses the first two right W words in fourteen
macros and exposes another tall core. The left tail is preserved and
the input left width needs no parity restriction. The counted audit
independently checks the whole descent and this connector, not merely
its terminal word. A reference +2 control still fails the first tall
budget at the authentic-size specimen, but later changes the acceleration
at a B frame with left W2 versus W4.

Reproduce with:
```sh
H452_PACKET_LEDGER=/tmp/h452-ledger.jsonl node bb6/h452-depletion-calendar.cjs 12
node bb6/h452-shallow-family.cjs /tmp/h452-ledger.jsonl
```
For deeper specimens, pass the corresponding continued ledgers alongside
the first one. Ledger rows are selected by the exact deficit identity.
The calendar can calculate ordinary intervals without checking their
machine steps; these experiments do not establish authentic reachability
of the deeper donors. The paired opening has been observed at scales
2^654, 2^2168, 2^3360, 2^4552 and 2^5744. A parametric proof of that opening and the
full shallow return after reentry remain separate obligations.
