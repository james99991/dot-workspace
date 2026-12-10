# Synchronize the shared transfer, keep the branch-specific tape

[Skelet #10](https://www.sligocki.com/2023/03/14/skelet-10.html) is
proved safe by synchronizing two counters on opposite sides of its
tape. For H452 the application is narrower: compare two reset paths
using the right bank as the shared state and leave the old left
suffix as a parameter. Do not equate complete tapes because a
short front segment matches.

The two prepared H452 paths at the first literal F fork have
**exactly equal right half-tapes**, despite different W widths
on the left. They start with right `Z1 W_odd O2 W_even O2 W_even`.
Taking one literal step on both sides preserves identical right
tapes and modes for 577 steps. At 31 steps both are in A with an
empty right bank and seven numerically identical left tokens.
The leftover private suffixes differ. At step 578 both are still
in E, but the left difference appears on the right, where one
top word has width 2 and the other has a 2,597-bit width. That
wide word is **exactly the original wide fork word plus one**;
the rest of the right suffix is still identical.

There is a compact candidate local rule: 17 literal moves put
both arms into the same A carrier with the original odd head,
then each remaining even rail needs seven moves. One relay cycle
deposits the previous odd head, shortened to an even rail, and
replaces it with the next even width incremented to odd. No part
of the old private left suffix is needed in this transfer.
For the two observed remaining rails, 17+7·2=31 literal moves.
The stated model identity passed 96 synthetic cases across
both first-word parities. The prepared paths use the odd case.

Lean checks the first 17-move odd-word alignment and the shared
seven-move fold on an arbitrary even bank (`H452ResetShared17Odd.lean`
and `H452ResetOddRelayFold.lean`, standard axioms only). The later
prepared replay is model evidence, not a proved donor return or
a new authentic blank-tape prefix. In particular it
rules out using synchronization here as though it persisted
automatically: the next invariant must account for the private
word when it resurfaces at E.

```bash
H452_COMMON=1 H452_FORK_OUT=/tmp/h452-reset-fork.json \
  node audit-h452-reset-invariant.cjs <bb6-root> \
  fifth-repair-input/scale2592-proposal.jsonl \
  fifth-repair-input/uncertain-ranges.json 2
node audit-reset-synchronized-relay.cjs <bb6-root> /tmp/h452-reset-fork.json
```

## The leftover word is a parameter, not a second run

The 578-move model calculation has a candidate exact output map.
Let the input right tape be `Z1 W_x O2 W_y O2 W_z`, with x odd
at least 5, y even at least 10, and z even at least 2. At the F
fork place `O3 W_b O2 W1 Z1` before an arbitrary old left suffix.
Use b=1 for the narrow arm, or b=U odd at least 3 for the wide arm.

The predicted E output left is `O2 W1 Z1` followed by the same
old left suffix. The right is

- narrow: `W2 O2 W_(x−3) O2 W_(y−8) O2 W_(z+32)`;
- wide: `W_(U+1) O2 W_(x−3) O2 W_(y−8) O2 W_(z+32)`.

A direct audit matches **the full output tapes** on 4,032 paying
parameter combinations and 48 alternate old-tail contexts.
Underfunded controls (for example y=8) do not follow the same
route. This is a proof target, not a universally checked transition.
`emit-reset-relational578.cjs` generates 19 small Lean proof
candidates from affine probes; the probes alone are not evidence
that the remaining statement is universal.

```bash
node audit-reset-parametric-synchronization.cjs <bb6-root> /tmp/h452-reset-fork.json
node emit-reset-relational578.cjs <bb6-root> <existing-output-directory>
```
