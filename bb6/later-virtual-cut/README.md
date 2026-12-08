# H452: from later D2 to the marked second cut

Target: `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`.

`bH452LaterD2ThroughVirtualSecondCutOfHalfCounts` connects this
machine's guarded later D2 frame to its marked second cut. Its
premises are on the D2 input itself: the exact marked residue,
two geometrically bounded packets of old half-counts, the calibrated
head, and the final two anchor bounds. No separate readiness or
reserve assumptions are made at the first peel or at the second cut.

The proof goes through reset seven, the complete first peel, the
regular tall/short shifts, and the top connector. It gives the actual
machine configuration at the cut and a budget on a *virtual* copy of
the right packet. That copy raises only the marked rail. The proof
does not execute the machine on the raised copy.

`build.py` checks the proof using Lean 4.36.0-rc2 and the
[checked macro base from the blank-648 certificate](https://github.com/james99991/dot-workspace/actions/runs/48035494535).
It checks the reported axioms. The few copied private helper proofs
make the existing D2-low and normalization modules importable
without changing their mathematical definitions. To reproduce, unzip
the `h452-checked-blank648` artifact into a directory, then run
`python3 bb6/later-virtual-cut/build.py <directory>` with the stated
Lean release on PATH.

This is conditional. The separate [counted half-count audit](../h452-d2-half-count-guards.cjs)
checks five observed later depletion packets. It does not prove that
every reachable D2 frame satisfies these premises, or that all the
other exceptional families are safe. There is no blank-tape verdict.
