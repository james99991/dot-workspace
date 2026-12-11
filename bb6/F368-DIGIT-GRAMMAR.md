# F368: weighted transfers for mixed left banks

Machine: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
No blank-tape halt or nonhalt verdict.

At D0 after the wide right sweep, write each deposited left digit b as
the physical pair `0b`. Both sides are read outward from the head.
Write A = `01`, P = `101`, Q = `011`, K = QP = `011101`.

| Deposited word consumed | Defined moves | Prepended to right |
|---|---:|---|
| `111` | 8 | K |
| `110` | 10 | K |
| `101 1^a 01` for any a ≥ 0 | 32 + 12a | K A^(a+2) |

All three return to D0 with the rest of the left tape unchanged. For any digit word without `00`
or a final 0, Lean also proves the grammar reaches one of five explicit
cuts: empty, 1, 11, an early 01 prefix, or a terminal `101 1^a`.
Lean composes arbitrary sequences of these transfers, including their
clocks and right outputs. The mixed block factors through A1 and A0
in thin mode. An unfinished `101 1^a` has a separate exact cut at
thin A1 after 6 + 12a moves.

## Where the old tape starts to matter

After any sequence of complete blocks, with old left `1L`:

- Residual digits **11**: 13 more moves restore wide A0 with exactly L
  and prepend `10101` to the accumulated right tape. This holds for
  any L and any right delimiter suffix beginning 0, including blank.
- Residual digit **1**: three more moves reach the undefined D1
  transition. This is a genuine obstruction, not an abstraction artifact.
- At a residual **01** prefix, the machine can exit early, still
  leaving a leading 1 on the left. The finite prefix of the verified
  blank run does not justify ruling out this cut forever.

There is even an exact family of *prepared halts*: with left `1L` and
right `P A^(3j+2)` at A0, the machine makes exactly 14j + 23 defined
moves and then queries D1, for arbitrary j ≥ 0 and arbitrary L.
The right words obey the proved token language. This rules out
using that language plus an unconstrained old left leader as a
nonhalting invariant. It says nothing about reachability from blank.

## Next entrance

For residual 11, the physical wide return is P, then A, then the
grammar stamps in reverse consumption order, then the original
suffix. In token form one triple applies the three-digit observer
map for K. A mixed block first applies digit 1 a+2 times, then the
map for K. The leading A on the return applies digit 1 once more
after all these maps. Lean checks the token words and their
observer composition separately. The formula is not a closure
theorem. In particular, outer wide entries without a seam can
have an unsafe suffix-only phase.

The independent literal replay confirms full tapes and clocks
through all 26 seams in the known blank-derived sample, totalling
78,555 defined moves and 597 mixed blocks. Seventeen closures used
the universal residual-11 ending. For the other nine, the older
left tape supplied one of the checked local endings (or the longer
literal 46-move ending). Three of those nine kept a **leading 1**
on the next wide left side, at indices 821, 14921, and 38939.
All 26 next wide left sides lacked adjacent `11` in this sample.
The two tests are different. The next step is to prove that
authentic seam sources exclude the lone-1 and early hazardous
cuts, including possible seam regeneration at later wide entries.

Reproduce:
```sh
LEAN=/path/to/lean bash bb6/recheck-f368-digit-grammar.sh
```

One sharper obstruction: prepared wide A0 with **empty** left and
right `101011101010110101` passes the right-language test. It reaches
a leading 1 over a left pair bank at move 27. At the very next wide return,
move 56, the left is `1010110101`, with adjacent `11` still present.
The right-language invariant and an empty left therefore do not
suffice to establish safe seam creation even over two wide returns.
This tape is not blank-rooted, and the example is not a halt claim.
