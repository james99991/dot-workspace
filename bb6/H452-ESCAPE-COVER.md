# H452: smaller, subsumption-checked escape certificates

This concerns H452 group 452,
`1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`.
It is **not** a blank-tape halt or nonhalt verdict.

The [previous reduction](H452-ENTRANCE-PEEL.md) follows the C escape back
to two explicit source configurations with parameter m ≥ 1 and right
suffix D. Both right phases force the first bit of D to be zero. No other
bit of D is needed in the new certificates.

The original literal checker required each immediate predecessor to be
an exact row in its certificate. The compressed checker permits a listed
row that is *weaker*: it specifies a subset of the predecessor's bits,
in the same machine state. Every tape in the predecessor then matches
the listed row too. Lean checks that the row rejects blank and that every
literal predecessor is covered. Backward induction proves unreachability
at every primitive time. The heuristic which shortens rows is not trusted.

For m=1, the four exact predecessor cones had sizes 1,488, 934, 1,513, and
951. One combined certificate has 954 rows. For m=2, individual exact
cones had 6,310, 4,420, 6,417, and 4,495 rows, while one combined
certificate has 1,596 rows. In both sets the farther right tape and the
farther left tape beyond the given gate prefix are arbitrary.

`BB6.H452.EntrancePeel.forcedLongFour` combines these exclusions with the
unbounded entrance peel. At a three-leading-one W gate, if tracing up to
four consecutive right blocks W=`1011001`, the full long ancestry is
forced. This does not cover short branches requiring m≥3, nor the
two-leading-one gate. Verify with `bash bb6/recheck-h452-escape-cover.sh`
(Lean 4.36.0-rc2).
