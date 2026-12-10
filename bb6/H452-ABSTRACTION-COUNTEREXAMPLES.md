# H452: refuting candidate all-time tape abstractions

This is a closed-language search on the exact primitive transition table
`1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`, not a longer forward replay.
It found no nonhalt certificate or concrete halt.

`bb6-run-parity-closure.py` retains a prefix of alternating bit runs on
each side of the head, keeping small widths exact and large widths by
residue. Optional summaries retain the total 1-count, each half's
support span, an exact short word at the far end, and
H = ∑(tape[i]·2^(i−head)) mod p for odd p.
A write changes the unshifted H by written minus read; moving the head
rescales by 2 or its modular inverse. With small exact support, the tool
can require the weight and 1-count to be jointly attainable by the
*same* completion of the unknown tape. Each abstract transition is an
overapproximation. For a claimed abstract halt, exact last writes on
the candidate path are checked against the symbols it tries to read.

## Concrete obstruction

With three visible runs, right tape `1001101111` and an invented
alternative `1001011111` have the same span, number of 1s, and far
suffix `11`. The latter lets the third visible run be too short.
The positioned weight differs by 16, so it separates these two tapes
modulo 7, 17 or 31, although merely checking weighted and count
bounds separately can admit different hidden completions. For
example `1001011011` supplies the old weight modulo 7 but has too
few 1s. Treating the first omitted bit as known, and requiring both
constraints on the same hidden completion, removes this witness.

The remaining false paths show why bounded primitive tape summaries
are not enough for this line: hidden run debt can be redistributed
without changing the retained observations. The useful next lift is
to carry correlated residues across checked block transitions and
work backward from H452's one-sided B/E halt guard, not to grow
the raw finite tape prefix.

## Reproduce

```bash
T=1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA
python3 bb6-run-parity-closure.py "$T" --matrix '3:2:2,4:2:3'
python3 bb6-run-parity-closure.py "$T" --matrix '3:2:2,4:2:3' \
  --ones-cap 16 --span-cap 16 --end-bits 2 --hash-mod 17 --joint
python3 bb6-run-parity-closure.py "$T" --matrix '3:2:2,4:2:3,4:4:3,8:2:4' \
  --ones-cap 16 --span-cap 16 --end-bits 4 --hash-mod 17 --joint --validate 20000
```

The last command checks sampled inclusion of concrete successors in
the abstract successor relation, not induction over every tape.
An abstract path contradicted by a previous write is not a halt.
Neither does exhausting memory or a search budget prove nonhalting.
