# F368 pure-pair stopping ray

For the machine `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`,
Lean checks a second all-scale exact prepared stop:

```
A0, left 011 L, right 101 (01)^(1+3m)
        -> after 21+14m defined moves:
D1, left L, right 101 (011101)^(m+1)
```

Here `m` ranges over the nonnegative integers and `L` is an arbitrary
left tail. `F368PurePairStop.halt` factors the run into 6-move loads,
a 16-move central pass, 8-move unloads, and a 5-move cap. Lean reports
only the standard axioms `propext` and `Quot.sound`.

The smallest model residual after combining the new double-K guard,
the earlier right-border and short-left guards, packet refinements, and
the right marginal was A0 with left `0110101` and right
`10101010101010101` (`m=2`, a 49-move prepared stop). This residual
is not an authentic blank-tape witness. In the exact return model,
the entire pure-pair ray for this **one exact left word** has a closed
62-state backward language: the ray itself plus one nonempty layer of
successful predecessors. Both the exact predecessor and independent
forward image checks pass on the 825-state parametric double-K domain.
The oldest predecessor layer is already contained in the padded
language. The induced guard leaves the blank-rooted anchor untouched;
this ancestry certificate is not yet a Lean theorem.

The arbitrary `011` left-prefix variant does not share this small
closure: it has at least eight nonempty predecessor layers, with 6,349
states in the eighth frontier. For that larger family, both the ancestry
and the blank-tape verdict remain open. The exact literal stopping clock
is proved for both scopes.


Independent literal replay: `node bb6/f368-pure-pair-replay.cjs`
checks 560 prepared tapes and 321,440 defined transitions, including
the exact final tape and the undefined query.

Reproduce the exact-word model check with
`node bb6/f368-pure-pair-ancestry-audit.cjs`.
