# F368: exact flat scanner word and certified minimum right length

**No blank-tape verdict.** Exact table
`1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` (group 265).
Read sides head-outward. P is `101`, A is `01`, W is `1101`.
A flat boundary has no adjacent ones on its right.

## Kernel-checked result

[The exact scanner lemma](F368FlatWord.lean) gives both directions of
the `FlatLeave` relation. After boot, zero thin F/P connectors
consume `11`; for `j≥1` the exact consumed word is
`00(10)^(j−1)01`. The output is head 0, the unconsumed left tail,
and `P A^(j+1) R` over the unchanged original right residual R.
The exact time from D0 over P is `12j+10`.

[The concrete return families](F368FlatFamily.lean) verify the
forward direction, at every parameter and with symbolic tails.
Take right `P A^a W` at EOF, or `P A^a W P A^(r−1)` with
`r≥1`. Here `n=a+4` pairs are scanned. From head 0 the left
`A^ell 001 U` uses `j=n−1+ell`; from head 1 the left `1 U`
uses `j=n−2`. The output is A0, left U, right
`P A^(j+1+r)`. From the initial A entrance the time is
`2n+17+12j` at EOF or `2n+15+12j` with the separator. These
are prepared-family identities, not claims that those inputs
are reachable from blank. The full converse for these A-entrance
families is not asserted by the Lean modules.

[The tagged lower bound](F368FlatLower.lean) applies to the authentic
seed or any of the four normalized exit tags. If a positive fused
episode exits flat then it used at least five right pairs and at
least three F/P connectors. Thus the output begins with **P A⁴**,
or **P A⁵** from head-zero input. The proof does not assume a finite
maximum tape width. It uses the even zero slots in the deposited
pair bank and excludes short banks by their exact tag and left
prefix contradictions.

The same module proves the prepared shortest-rich halt in **56
defined moves**, from head 0, right `101011101`, and any left
beginning `11`. In the exact executable return model its entire
successful predecessor language is head 0, right `10101`, and
left beginning `00011`. This is a whole-language equality checked
by DFA difference, not a search over bounded tapes. The newly
certified flat cut excludes that whole predecessor language in the
tagged model, so the rich halt cylinder has no remaining predecessor
there. There is not yet a Lean equivalence theorem for the whole
executable transducer.

The [subsequent PQP origin proof](F368-PQP-ORIGIN.md) now checks the full exclusion in Lean, and covers additional left prefixes.

## Independent checks

The [literal audit](f368-flat-family-audit.cjs) matches full output
tapes and clocks on 4,320 prepared instances, with 726,480 literal
moves. It also reproduces a **112-move prepared halt** from A0 with
left `0011` and right `101011101`. At move 75 it passes through a
flat output of right `P A⁵`; therefore a minimum length alone does
not close safety. The longer tagged domain still yields prepared
false alarms in the [rich-only search](f368-rich-quotient.cjs).
Run [the scoped checker](recheck-f368-fused-boundary.sh) with pinned
Lean v4.36.0-rc2.
