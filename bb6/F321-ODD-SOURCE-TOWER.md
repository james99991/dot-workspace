# F321: exact reverse Far towers and three excluded stopping families

Exact six-state machine: `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`,
group 88. This applies to the counter map in [F321.md](F321.md) and its
exact seed `(1,1)`. The blank machine's verdict is still open.

## A joint invariant on parity and residue modulo three

After the first move (Equal to `(6,1)`), every reached state `(a,d)`
satisfies exactly one of these two classes:

- `d = 1 mod 3`, with even `a` and odd `d`.
- `d = 2 mod 3`, with `a` and `d` of the same parity.

High switches the classes and makes the output second counter odd.
Far keeps `d mod 3` and its output parity is `d-a mod 2`.
Equal and Middle reset into one of the classes directly. A stopping
pair `(d+1,d)` is therefore possible only for `d = 1 mod 6`. This
is a necessary condition, not a periodic abstraction that proves
nonhalting.

## Reverse an unbounded even tower exactly

A reached odd first counter `a` forces `d = 1 mod 4`. Except at
the seed, only High can output an odd first counter. If its input
second counter were even, its input first counter would also be
even, making an odd first output impossible. Thus High is acting on
an odd second counter and gives `d = 2*d_in+3 = 1 mod 4`.

At a reached `(a,d)` with even `d > 2`, let `a+2=4^k U` with
`U` odd. The earlier valuation result forces `k >= 1`. Every
backward step until the exponent is exhausted is Far, dividing
`a+2` by four, and subtracting six from `a+d`. The unique odd
source has coordinates `(U-2, d+(a+2)-U-6k)`. Its second counter
must be one modulo four, which gives the exact necessary congruence

```text
(a+d)%4 = (U-1+6*k)%4 .
```

This checks the odd part at arbitrary depth, not just a fixed low
window. It applies at the stopping gate itself: for gate index
`d=2e+3` with `e>2` even, the only parent is High from
`(3e+6,e)`. If `3e+8=4^k U`, an authentic gate requires
`(U+2k)%4=3`. In particular all `d=27 mod 32` are impossible,
including d=91, which passes both the modulo-six gate test and the
old even-valuation test. It really has a prepared path
`(33,143) --F--> (138,44) --H--> (92,91)`; the odd source 143 is
three modulo four and cannot be reached from blank.

For a phase-one Equal-only reset `(a,1)` with `a % 4=0`, its
unique candidate parent is the even diagonal `(n,n)` where
`n=(a-4)/2`. For `n>2` and `n+2=4^k U`, the necessary
condition is instead `(U+2k)%4=1`. This excludes every legal
pure-High stopping path from a phase-one reset with
`h=18 mod 32` Highs. No analogous claim is made for all High
paths or for all stopping indices.

## Three previously exhibited mixed families are excluded

The [earlier exact three-block study](F321-HF-THREE-BLOCK.md)
listed eight prepared halting progressions for bounded Far and
trailing-High lengths. None was asserted to be authentic. Three
entire progressions, not only their smallest tapes, now have proofs
of unreachability:

| Initial High count h | Word from phase one | Why its reset is not authentic |
|---|---|---|
| `33 + 60j` | `H^h F^2 H` | Unique Equal parent has `d = 0 mod 3`. |
| `12 + 48j` | `H^h F H^4` | Unique Equal parent has `d = 0 mod 3`. |
| `313 + 384j` | `H^h F H^7` | Equal parent has even second counter but shifted first counter of valuation exactly one. |

For the first line the Lean result covers **any** guarded
`H^h F^2 H` phase-one stop with no presupposed progression:
the counter equations give `61 U=12·2^h+35` and
`a+h+6=U+4·2^h`. Modulo 61 forces `h=33 mod 60`, so
`a=4 mod 12`. The only possible Equal parent therefore has
`n=0 mod 3`. For the other lines the argument uses the indices
of the published progressions and their exact equations,
respectively `97 U=124·2^h+182` and
`769 U=1020·2^h+1523`. In the first of those the same Equal
obstruction applies; in the second `a=4 mod 16`, so the Equal
parent has `n+2=a/2=2 mod 8`. The valid prepared run from
`(36,049,561,528,1)`, which ends at
`(18,024,780,788, 18,024,780,787)`, is independently verified
in Lean, as is its unreachability.

## Recheck

`bash bb6/recheck-f321-odd-source.sh` with Lean 4.36.0-rc2 and Node.
It compiles a fresh dependency chain and rejects nonstandard proof
axioms, then checks the math against the independent replay. The
audit checks 200,001 authentic counter steps, 473 individual reverse
Far moves, all 32,766 terminal coordinates with an even High parent
in its test interval, and 24 prepared halts in the three excluded
families. The new tower criterion rejects 5,461 more indices of
that even-parent class beyond the old test; 1,820 of those also
survive the new modulo-six test. These counts are illustrations;
the Lean exclusions are not bounded by the audit interval.
The remaining work is unpruned authentic ancestry, including
the other prepared families and longer High/Far words.
