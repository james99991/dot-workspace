# F368: exact one-step ancestry for a two-parameter seam family

**The blank-tape verdict is open.** Exact F368 transition table:
`1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`, D1 undefined.
Earlier [literal blank-rooted closure](F368-AUTHENTIC-ALLOWED.md)
supplies a checked 68-state allowed language of successful
episode boundaries. The results here narrow a seam case of the
remaining stop language, rather than extend a finite replay.

## All-scale exclusion and constructive inverse

Write `Q=011` and `A=01`, with right words listed head outward.
In state A0 with left side `1L), the two-parameter right family
`10101 Q^n A^m` (`n>=1, m>=2`) always reaches undefined D1
after **21 defined moves**, with all of `L` untouched. In fact
only the nine-bit right prefix `101010110` is read by this
literal witness; [the kernel proof](F368PumpedSeam.lean) leaves
even the farther right tail symbolic.

The exact one-step output image of the 68-state language excludes
precisely these strips within the family (among canonical allowed
words, for any finite left suffix):

- `m=2` or `m=3`, for every `n>=1`;
- `m=4`, for every `n>=2`.

The [600-row certificate](F368PumpedSeamCertificate.lean)
proves that no successful allowed input can emit those strips,
including zero padding in the serialized output. The literal
bridge and `authenticTrailAvoidsBoth` carry the exclusion to the
actual blank-rooted episode boundaries, together with the prior
19-step family. The final-P exclusion from the original anchor
language still applies. These are not exclusions at arbitrary
intermediate A configurations.

For the other strips, there is a uniform literal **prepared**
predecessor. Set `j=m-4`. Its head is A0, left
`(100)^n 0011 L`, and right `10101 A^j 1101`. It returns
in exactly `14j+75+3n` moves to the specified target. This
predecessor satisfies the allowed language whenever `n=1,j=0`
or `j>=1`, for every finite suffix `L`. The construction is
not a uniqueness claim; other predecessors exist. The explicit
case `n=1,m=4` is allowed, reaches the broad nine-bit halt
guard after 78 moves, and reaches D1 after 99. Thus replacing
the certified strips with the broad nine-bit guard is false.

## Method and remaining question

[F368RibbonTransfer](F368RibbonTransfer.lean) extracts the
linear transfer from symbolic mechanics: the initial right
sweep supplies an alternating left bank; `j+3` F/P thin
cycles consume that bank; `n` literal three-move left packet
transfers consume the old `100` blocks; a final F/P and B/P
return leaves the original left suffix. The right identity
`A·P^n = Q^n·A` accounts for the complete output ribbon.

The independently generated whole-language image is checked
in both directions against the three-strip classification.
The [literal audit](f368-ribbon-ancestry-audit.cjs) additionally
checks arbitrary varied suffixes across prepared transfers and
stops, not as the proof. Its exact preimage construction finds a
51-state language of all allowed parents for this ribbon; **all
have an old-left `11`** in that model. A separate diagnostic
found the same necessary old-left `11` in the previous anchor
for the entire first-old-left-bit stopping class, not only the
ribbon. The latter conclusion is currently a compiled-model
fact, not yet a literal Lean theorem. The next frontier is
authentic provenance of those old-left pairs: a prepared allowed
parent need not be reachable from blank.
