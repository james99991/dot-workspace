# F368: four exact fused return shapes and an excluded halting ray

**No blank-tape verdict.** This is the exact community group 265 table
`1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`. The table's only
undefined query is D1. The proof starts after seven defined moves
from literal blank, at A0 with empty left and right `101`.

## Kernel-checked results

[The fused episode theorem](F368FusedBoundary.lean) covers every finite
A entrance in the previously certified nine-state right language.
It absorbs all immediately following thin restarts. In positive
time it reaches D1, or returns to A with finite sides, the original
right language preserved, and one of the following **four** outputs.
Right words are read head-outward. `P=101`, `Q=011`; old right
tails and unspecified left data are not restricted by this table.

| Final packet case | Head bit | Left side | Right prefix |
|---|---|---|---|
| F over QP | either | unrestricted | P Q P |
| F over QQ | either | unrestricted | P Q Q |
| B over P | 0 | unrestricted | 10101 |
| B over QP | 1 | starts with 0 | 1011101 |

The two internally fused cases (F over P and B over QQ) restore a
valid right-language base; they are not fifth and sixth outputs.
Consequently head 0 at any blank-rooted fused boundary rules out
a 1 in the fourth right cell. These statements concern the
specified episode endpoints, not arbitrary primitive visits to A.

[An entire prepared halting ray](F368FusedExcludedRay.lean) is now
excluded from those boundaries. For every positive integer `n`,
take head 0 and right `(101110)^n 1`. Every such right side
satisfies the coarse nine-state language, but has fourth bit 1.
For `n=2m>0`, an arbitrary left tail starting with `1` reaches
D1 after `56m+9` defined moves. For `n=2m+1`, an arbitrary left
tail starting with `11` reaches D1 after `56m+42`. The left
and right scan is symbolic; neither result is a bounded scan.
No member of the ray can appear as an authentic fused entrance.
This does not exclude other halting motifs or settle the packed
polynomial's order-303 question.

For the stronger two-episode return and old-left rank theorem, see
[the rich-return continuation](F368-RICH-RETURN.md).

## Search experiments and limits

The next aim is the sort of positive-time returning family used
in the [BB(6) A6 proof](https://github.com/google-deepmind/cryptids/blob/main/artifacts/a6/README.md).
`blankDefinedOfFamily` is a kernel-checked interface: supply a
family containing the authentic seed and a positive-time exact
return in the family from every member, and every literal blank
step is defined. The family has not been supplied.

Inspired by [bounded continuation-language quotients](https://www.fit.vut.cz/research/result/c45718/.en)
and the automata approach used in the [BB(5) deciders](https://arxiv.org/abs/2509.12337),
the [forward search](f368-regular-quotient.cjs) takes exact regular
post-images in the existing fused transducer, canonicalizes
zero padding, and only then widens by merging automaton states
with equal bounded continuation languages. It can intersect
forward and reverse widenings, retain the exact right/exit
predicates, and backtrack a bad word to its first invented
ancestor. Every widening is checked to include the whole prior
union. Neither orientation nor their intersection has yielded
a seed-containing closed safe language in the checked cases.

The [reverse search](f368-regular-ancestry.cjs) also takes full regular
preimages, with no bound on tape width, excluding immediate D1 inputs
from predecessor edges. It reports empty ancestor layers at depth
1 for the Q ray, 4 for one halt cylinder with arbitrary farther
left, and 6 for an invented empty-left precursor. For each of these
examples blank is absent at all earlier layers. These are exact
exclusions in the executable return model, not an independent Lean
proof of the general automata/transducer implementation. Broadening
both tails can still exceed the determinization cap. The tagged
forward search discards the Q-ray class but continues to splice
a plausible right suffix to an incompatible inherited left tail.

## Reproduce

Run `LEAN=lean bash bb6/recheck-f368-fused-boundary.sh` with Lean
`v4.36.0-rc2`. The wrapper rebuilds the proof import chain in a
temporary directory; the standalone literal audit verifies 512
prepared ray members and compares all four macro output tags against
1,920 prepared full-tape runs. The reference clock excludes the
undefined D1 query itself. These are independent checks on the
semantics, not increases to the authenticated blank prefix.
