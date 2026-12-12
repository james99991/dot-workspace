# F368: two-parameter double-K stop family

Exact group 265 machine: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`; the
undefined transition is D1. Let `P=101`, `A=01`, `K=011101`. Side words are
read outward from the head, not in their wire-encoding order.

For every pair of nonnegative integers `m,t`, the prepared A0 input

```
left  = 011 L
right = P A^(1+3m) K K A^(3t)
```

has exactly `77+14m+14t` defined moves before D1. At D1, the left
side is `L` and the right side is `P K^(m+2) A^3 K^t`. The literal clock
`LateDoubleKTrailing.trailingStop` allows arbitrary inherited `L`.
The accompanying independent tape interpreter checks 2,268 prepared
samples, exact stopped tapes and clocks, and 714,420 defined moves.

The new reachability certificate is **for the two exact left words**
`01101` and `011001`, with zeros outside. It excludes both from the
certified, blank-rooted selected return trail for **all** `m,t`, with no
bound on either exponent. This replaces separate bounded-`t` column
searches. The trail is rooted at the configuration after seven literal
blank-tape moves. Its extension theorem still allows a true D1 before
another return, so this is not a blank-tape halt or nonhalt proof.

## Certificate discovery and checking

Start with the exact stop language and the selected-return domain after
the previous framed and terminal guards. Compute exact successful
predecessors, then over-approximate the union by intersecting the two
depth-three DFA quotients read from opposite ends. During discovery,
keep 30 known blank-rooted words out of the approximations, testing
that each exact pre-widening union misses them. The 731-state candidate
closes on round seven. None of the discovery heuristics or the
30-word sample are premises of the checker.

The terminal certificate is independently checked in both directions:
no successful image of the new allowed language enters the padded
guard, and the exact successful predecessor of the candidate is a
subset of that padded guard. Lean rechecks the input/output product
using 5,677 rows, language agreement on 1,617 rows, and the root
membership. The padded guard has 741 states and the remaining domain has
825 states. Four states suffice for the repeating far-right block
and four for the repeating near-right block. Exterior zero aliases
are handled by the language closure and canonical right tape, not
assumed absent.

Reproduce with Node, Python 3 and Lean 4.36.0-rc2:

```sh
bash bb6/recheck-f368-trailing-parametric.sh
```

The test regenerates its compact Lean data from checked-in algorithms;
the generated product is split into build modules. The main statements
are `parametricStopButNotAnchored` and `authenticStableTrail` in
`F368TrailingParametric.lean`. The independent GitHub Action verifies
those statements and checks for unexpected proof axioms.

## Open directions

Replacing the two exact left words by all words starting in `011` is
not justified by the same certificate. A depth-three unconstrained
widening of that target invented an ancestry path into a known
blank-rooted empty-left word in its fourth round; this is a conflict
with an approximation, not a literal route to D1. A four-round exact
delay produced 3,992 language states before widening hit the
60,000-state determinization cap. The full short-left residual can be
handled in the model after combining the right-border, right-marginal
and packet refinements; full stop-language disjointness and the
machine verdict remain open.
