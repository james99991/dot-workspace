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

## The later buried phase

For the distinct donor at scale 2^784 (and corresponding prepared
phases), the marked left rail is index 348. Put D=N/4^349.
Its initial width w obeys 3w=17D/2−76250530 in all five known packets
of this phase. At the first two compared split frames, the paired replay
finds the first different core at 10314N+65h+50404961, with the mark
at right token 2h−699 of a feed of length 2h+10. The raised control pays
a tall core of 1152N−19 macros. At the authentic-scale specimen the
marked width satisfies 3w=D/16−76250530 at that frame. Its stored value
again has residue 9 mod 16. The exact digit arithmetic now has a string
of 1s above a fixed 13-digit floor (as opposed to the string of 3s for
the shallow phase). The first specimen independently replays the
whole descent to the same W2 leaf and 14-macro live reentry.

Pass packet ledgers to `node bb6/h452-later-depletion-audit.cjs` to
check the fuller formulas in subsequent specimens. Neither the cut
formula nor the later rejoin after the paying B core is proved uniformly
by these replay checks.

The marked rail charges the right tail exactly one sweep with debit
four times its stored-width loss. Thus both families' right packets at
the W2 leaf can be computed without building any intermediate tape.
For the later buried phase the tail has 354 words. With j high digits
(the total descent has j+13 digits), its conditional macro duration t
satisfies
`t + 5j + 457503216·4^354 = 384N + 1`.
After the 14-macro reentry, the next whole B core has duration
`72·4^352−19` and the proof gives its exact output packet.
The four completed counted comparisons (scales 2^784, 2^2298,
2^3490, 2^4682) match the cut, the full descent, this clock, and the
paying reentry. Deriving these exact first-cut frames from all authentic
donors and analyzing the left-hand unwind are still separate obligations.

The same output feeds a second paid core after a seven-macro turn at
the O2 separator. Its exact right packet is a single sweep of debit
eight applied after the initial tail reduction and removal of the
exposed left word. The two paid cores have the same macro duration.

## The 2^1076 thin step before the next depletion

After the 2^786 proposal, exact arithmetic checks the strong f=28
guards on 145 consecutive ordinary inputs, through 2^1074. At 2^1076
only left word 146 fails that sufficient guard, while it can pay the
ordinary debit. The actual-width input and a prepared control raised
at just this word to the f=28 bound followed 369,464 identical counted
calls. The sole offset moved to left word 147 at 2^1078. The replay
agreed with the ordinary clock and all widths, and with the independently
recorded next depletion input. This does not yet replace the strong
guard in Lean; it isolates a concrete place to prove a tighter guard.

Run `node bb6/h452-thin1076-coupling.cjs <784-to-786-donor-ledger>`
to reproduce; pass an optional second path to save both candidate endpoints.

There is then an eighteen-macro turn that exposes one additional
right word. The packet has enough reserve to pay a third whole tall
core. Its macro duration is four times that of the preceding core plus
57; the proof gives the exact output right packet from the same
conserved tail data. The remainder of the repeated unwind is open.

For the thin step's marked rail, the minimum observed tall-core slack
is exactly the post-return cushion `w−7D/2−2`. The least short-core
slack exceeds it by `3D/16`. These are exact checks over the counted
paired prefix, not claims about unused paths. A proof of the thin
case can aim to derive that weakest bill and verify the finite
connectors rather than imposing the stronger bound on the whole tape.

## The long short-core unwind

At the 2^784 input, 298 counted calls after the W2 reentry bring the
machine to the entrance of the already formalized `bAgedShortChain`.
Its 27 iterations correspond to the 27 high descent digits. The audit
checks the geometric right reserve, every new deposit, and the complete
return from 367 to 394 right words. For j iterations with r original
right words, the exact elapsed time is
`12·4^(r−1)·(4^j−1)+5j`, and the old words undergo one sweep of
debit `(2·4^j−2)/3` after removing the j new deposits. The Lean
identities apply at any depth; what remains is to derive entry into
this short-chain section uniformly from the preceding paid cores.

To reproduce the base case, set `H452_REENTRY_OUT_PREFIX` to an output
prefix in the later-depletion audit. Pass the resulting `<prefix>2.json`
to `node bb6/h452-aged-short-chain-audit.cjs`. Its optional second
argument is the number of short-core iterations (27 for event 2).

The deeper prepared packet at scale 2^2298 has the same 298 counted-call
opening, the same core types and right lengths, then 784 consecutive
short-core iterations corresponding to its 784 high digits. The
separate audit checks all deposits, the initial reserve, exact macro time,
and the complete packet from 367 to 1151 right words. This tests the same
conditional section at substantially greater depth, not blank reachability.

## Exact budget and terminal connector

The short-chain budget is an equivalence on odd stored right widths
and at least two rails. Each original nonfinal rail i must retain at
least one after `A(m)·4^i`; each deposit of age j must retain at least
one after `A(j)`, where `A(j)=(2·4^j−2)/3`. The output front is the
deposits newest-first minus their age charges. See the 10,000-case
cross-check in `h452-short-chain-budget-audit.cjs`.

At the two recorded entrances, the first old-rail limit would permit
30 or 787 moves, respectively, in a hypothetically continuing frame.
The left shape leaves the short-chain family earlier (27 or 784),
at Z1 W1. Original zero-based rails 361 and 365 tie for the minimum.
The actual terminal packet has reserve 42, so its final short sweep,
29-macro W1 branch, first tall sweep, 7-macro turn and second tall sweep
all pay, with residual reserve 32. Both exact counted replays agree on
the endpoint and time. The theorem needs reserve ten and the precise W1
frame, not an assumption that the short chain continues another step.
To replay the terminal connector, use `H452_SHORT_END` with the
short-chain audit, then pass that JSON to `h452-aged-terminal-audit.cjs`.

The next section is the existing 31-macro left-head transfer, a
seven-macro redistribution per right word (including the transferred
head), and the existing 51-macro restart. The total is `7n+89` for
n original right words. The resulting left packet is the reversed
right packet, then the transferred head, with the restart reducing
the second width by one. Both full counted checks agree exactly
(2,847 and 8,146 macros). The conditional Lean connector requires
odd stored right widths and the restart shape on the reversed top
three widths. Use `H452_TERMINAL_END` with the terminal audit and
pass its JSON to `h452-aged-redistribute-audit.cjs` to reproduce.

The restart is followed by 137 more macros to the existing normal peel
frame. The full next peel's budget conditions hold in both counted
specimens, including all 392 or 1,149 individual left width checks.
Its elapsed clock is `4608·4^m+6m−110` and every returned width matches
the sealed debit formula in the counted replay. The restart connector
and the peel theorem cover variable packet lengths; applying their
guards uniformly throughout the authentic orbit is a separate task.
To reproduce, save the restart packet as the optional second argument
to the redistribution audit and pass it to
`h452-aged-restart-peel-audit.cjs`.

For any desired reserve b after m short moves, the exact entrance
reserve on the old rails is `A(m)+b·4^m`; a deposit of age j likewise
needs `A(j)+b·4^j+1` stored units. These checks are an equivalence
on the output budget. Taking b=10 pays the entire conditional short
chain through the W1 connector and its two tall cores. Both counted
specimens accept b=42 and reject b=43 directly from the entrance,
without unrolling the short chain to find the binding rail.
