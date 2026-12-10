# Applying individual Busy Beaver solves to H452

Do not try to solve the whole BB(6) challenge or count a longer run
as a decision on H452. The relevant comparison is with individual
holdouts whose proof explains their exceptional transitions.

## What to copy

- [Skelet #26/#15, authors' Coq proof walkthrough](https://discuss.bbchallenge.org/t/skelet-26-and-15-do-not-halt-coq-proof/183).
  They encode overflow headroom as a number. The awkward reset needs a
  weaker bound and a condition on the trailing binary factors, rather
  than the ordinary inequality. A reset step decreases a pending
  counter, allowing a return to the ordinary state by induction.
- [Skelet #33, authors' Coq proof walkthrough](https://discuss.bbchallenge.org/t/skelet-33-doesnt-halt-coq-proof/180).
  A leading-digit condition together with a reserve comparison keeps a
  reset away from its bad boundary. That is stronger than asserting
  a single fixed residue class, but more useful than recording a tape.
- [Skelet #17, Xu's paper](https://arxiv.org/html/2407.02426).
  Decode the tape into a list, identify the exact bad patterns, then
  choose coordinates in which the large return is a digit/carry process.
  The proof counts operations on the entire guarded family. It does
  not continue the original tape simulator indefinitely.
- [BB(6) A6, Lean proof artifact](https://github.com/google-deepmind/cryptids/blob/main/artifacts/a6/README.md).
  The large finite prefix has one job: enter the stated family. A
  universally quantified positive-time return inside that family
  gives nonhalting. A6 is a six-state example, not a proof of every
  remaining BB(6) holdout.

## Apply it at one H452 boundary

H452 already has an exact left-only halt test and a checked macro
model. The first target for an invariant is a recurring E donor
boundary, not the Turing machine's entire raw tape. Measure both the
head width and the reserve at the exceptional deep width, normalized
by its own power of four. An increase at the head must not be used
as a substitute for an inequality at a different width.

Partition a proposed donor family into ordinary funded cases and
underpaid ones. The ordinary cases need a positive guarded return
to the family or a reset. The reset cases need a separate invariant
and a decreasing rank, until they return to a funded case. Use the
verified base-four dispatches to state the missing inequality on the
*particular* width that chooses the next branch, not on total reserve.

`audit-h452-reset-invariant.cjs` measures these coordinates at the
prepared E donor and its later returns. This diagnoses the shape of
a candidate invariant; it does not prove that the prepared state is
reachable from blank or that the proposed reset family is closed.

```bash
node audit-h452-reset-invariant.cjs <bb6-root> \
  fifth-repair-input/scale2592-proposal.jsonl \
  fifth-repair-input/uncertain-ranges.json 3
```

## First application: a borrowed reserve and a false fork

The two prepared E donors at counted dispatches 215,510 and 497,016
have the same scale 2^2594 and the same 1,296-width layout. Their
normalized head grows from 1 to 85; the ordinary head requirement
is approximately 696 in those units. Meanwhile, the exceptional
deep reserve at right-aligned depth 1,294 goes from 10 to 6, below
its ordinary 14-unit guard both times. On 1,293 other deep rails
the debit is exactly four units at that rail's own scale.

At the exceptional rail the physical debit is *less* than four
whole units: it is three units plus a remainder large enough to
borrow one more. Lean verifies the general borrow identity in
`H452ResetDebitRank.lean`. It also verifies that a four-unit
decrease of the normalized reserve strictly lowers its quotient by four,
used as a countdown rank. The prepared ranks are 2 and 1.
A reset with unchanged scale and continued debit must leave that
case. Neither the borrow identity nor the two examples prove
that every real reset completes.

The optimizer schedules agree for 94,774 counted dispatches from
the two donor entrances. Then an optional tall shortcut is funded
on one tape but not the other: the lone unpaid rail is right-bank
index 1,293, where the guard requires 2 + 4^1294. This is **not**
a verified machine branch. It falls inside the literal portion of
`h452LateTripleAlignment15`, whose guarded theorem does not require
that optional shortcut. Integer tags also show that the exceptional
donor rail (depth 1,294) lands at bank index 1,292 here, not at
the unpaid index 1,293. So that tempting identification cannot
justify the reset invariant. Keep the two ledgers separate and
continue the paired comparison along common exact literal moves.

Lean's `h452NoMacroHaltOfDonorAndReset` in
`H452DonorResetInduction.lean` checks the combined A6/Skelet proof
rule for H452's indexed macro execution. Its unproved premises
remain authentic entry into the donor family, a positive-time
normal return, and ranked continuation for every admitted reset.
It is not a blank-tape verdict.

To reproduce the optimizer disagreement and distinguish the ledgers:
```bash
H452_COMPARE=1 H452_TRACE=1 node audit-h452-reset-invariant.cjs <bb6-root> \
  fifth-repair-input/scale2592-proposal.jsonl \
  fifth-repair-input/uncertain-ranges.json 2
```

## Aligning the real fork

With `H452_COMMON=1`, replay forces literal moves for both donors
where the available accelerations disagree. The first structural
fork is then at aligned dispatch **151,424**, not 94,774. Both are
in F with an O3 prefix followed by an O2 after a W word. The first
has W1, which F consumes and merges the resulting adjacent O
tokens. The other has a wide W, which F shortens and retains. They
both reach B on the next step. This change in tape shape, not the
optional tall acceleration, is the entry for the two reset cases.

`H452ResetFFork.lean` checks both literal outcomes for arbitrary
unread suffixes. The open proof obligation is to carry the closed
family's reserve/remainder constraints forward through each F
outcome to an admissible donor or a strictly ranked reset.
