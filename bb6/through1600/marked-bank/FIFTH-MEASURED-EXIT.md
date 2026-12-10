# H452: the measured suffix determines the canonical repair exit

The fifth repair transfers 1,141 words across the head. It is not
necessary to compare the entire resulting tape to the prepared replay.
Lean now checks:

* `h452CanonMeasuredExit`: the last eleven input widths fix the
  full remaining left side and the seven exposed right words. Earlier
  input widths may vary, as long as their left-budget checks hold.
* `h452CanonMeasuredThroughShort`: a nonempty right bank and the
  251-unit input ledger suffice for the canonical transfer **and** both
  following repair connectors. The deep bank may vary. The theorem
  gives the exact output expression and the macro clock.
* `h452PayerSevenLiteral`: an independently checked local connector
  in the later prepared branch (see the source for exact assumptions).

Local Lean 4.36.0-rc2 verified these modules with only standard axioms.
These are conditional theorems. Neither the authentic entry for this
long transfer nor the resulting exact blank-tape checkpoint has been
verified yet. The earlier finite 5,341-call blank-tape proof still
stands; no halt/nonhalt verdict has been obtained.

The entry check splits the 1,129 formula-backed widths into 785
protected, 15 exposed, and 329 front widths. The next step is to match
those bands in Lean and apply the new composed theorem to the known
5,008-call blank-tape input.
