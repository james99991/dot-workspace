# F368: exclude literal stop frames at the short tape border

Machine group 265, `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
Both tapes are read outward from the head; lengths refer to a physical
half up to its last 1. D1 is the undefined query.

[F368ThirdResidualFrame.lean](F368ThirdResidualFrame.lean) checks a
new exact prepared stop: A0 with left prefix `00011` and right prefix
`10101010110` takes 33 defined moves to D1, for arbitrary tapes beyond
those prefixes. Primitive replay visits only cells −5 through +11.
The [19- and 63-move frames](F368ResidualFramedStop.lean) have separate
literal proofs.

## Short-border candidate

The fixed backward automaton starts from the older extended, framed
and j=6 certificates. The 19- and 33-move frame languages are restricted
by at least one of these four conditions:

- Right length at most 14.
- Right at most 16 and left at most 18.
- Right at most 19 and left at most 10.
- Left at most 4 (impossible for the 33-move frame, whose fifth left bit is 1).

The combined guard excludes the whole 63-move frame without length
bounds. It explicitly covers canonical right words that omit one or two
known final zero cells. These are literal frame languages, not a model
classifier for all possible D1 hits.
It does not depend on the newer left-word/seam certificate.

The generator establishes closure under exact successful predecessors
and independently rejects the entire forbidden union under the forward
image of the allowed domain. The only fresh predecessor layer has 193
states. The fixed fresh guard has 737 states before padding, 798 after.
The combined product explicitly checks all older guards as well.
The blank cut is still included.

To regenerate:
```sh
node bb6/f368-short-halt-candidate.cjs literal json
bash bb6/recheck-f368-short-frames.sh
```

The second command regenerates the data and kernel-checks the candidate
and its canonical-to-physical bridge. This is separate from verifying
the 33-move prepared trace alone.

These are shape exclusions, not bounds on how fast the machine can stop.
A prepared A0 with left `01101` and right
`101011010101010101010101011101` still takes 19 defined moves to D1,
even after five exact image layers in the separate model. It is not
known to be reachable from blank.
