# F321: use the actual preceding reset

Exact machine `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`.
No blank-tape halt or nonhalt verdict.

## An exact test for the direct reset interval

Write A=a+2 and X=d+3. Consider a phase-two reset with
A=4^(j+1)U, U odd, entered from an odd origin with shifted first
counter U. The known even-counter proof forces j Far moves between
that origin and the final Middle. Its exact admissible band is

```
2*(4^j*U)+2 <= X+U+6*j <= 4*(4^j*U)-3.
```

If the preceding genuine reset at physical counters (p,c) reaches
that odd origin by g consecutive High moves, then

```
X = (c+3)*2^g
p+c+g+5 = U+X
g odd if c=1; g even if c=2.
```

Lean proves these necessary conditions and the converse for the
prepared High/Far/Middle segment. It proves at most one candidate
per phase because the band spans less than a factor of four.
An authentic previous reset still has to be proved reachable.

## Two terminal families

- **H^h F³ H^9, h=20892+32256j:** the direct predecessor is forced
  to phase one with g=h−1. Its first counter is 48 mod 64. It would
  have to come from Equal, whose even predecessor would have
  shifted first counter of valuation 3, impossible. Lean rules
  out this direct history for the entire family.
- **H^h F H^7, h=174+384j:** for histories ending in an actual
  Middle reset, the direct predecessor is forced to phase two with
  g=h. Its first shifted counter obeys
  `769*(p+2)+139778+299910*j = 3925*2^h`. Lean excludes every
  parameter where `69889+149955j` has even valuation, using the
  full power of four, not just a residue cap. This includes all
  even j and j=1 mod 8. This does not exclude other direct
  parameters, or a connector that ends in Far instead of Middle.

## Allowing one earlier Far in the longer family

Write the older interval before the odd origin as H^i F H^g,
and let Y be the shifted second counter immediately after that Far.
Exact counter conservation gives

```
X=2^g*Y
3*U+3*X+Y = 4*(c+3)*2^i + 3*g + 24.
```

Lean pins i=h−1 over the entire longer family. It checks the
modulo-seven restriction when g=1 mod 3 and rules out the
shortest final High blocks: g must be at least 12 for a phase-one
older reset, or at least 11 for phase two. On the phase-two route
Lean also cuts the low bits to `g=7 mod 8`, `g=27 mod 32`, or
`g=43 mod 64`; combined with the bound this leaves g at least 15.

The one-Far route is not closed. For instance j=4456 and phase-one
g=12 produce a prepared predecessor with p=6 mod 24 and the
correct guarded interval and reset shape. It is not known to be
reached from blank. The script's optional `--wide` checks this
case using exact high-block endpoints rather than billions of
individual counter operations.

The default independent audit replays 88 family parameters,
checks the two and three High one-Far exclusions on their prepared
solutions, and validates the direct predecessor equation on 679
of the first 945 phase-two intervals in a finite 2,048-reset
diagnostic. The proportions are not a reachability proof.

Reproduce with:
```sh
LEAN=/path/to/lean bash bb6/recheck-f321-direct-reset.sh
node bb6/f321-direct-reset.cjs --wide
```
