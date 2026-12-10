# H452: from blank through the fifth repair's main transfer

Exact table: `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`.
The original all-zero tape is the start. These are **finite prefix** theorems,
not a halt or nonhalt verdict.

- `blankH452ThroughCanonical42661` joins the rooted 5,008-call checkpoint
  to all 1,141 repetitions of the 33-call sweep. It transfers the left
  bank to the right, taking the right bank from 152 to 1,293 widths.
- `blankH452ThroughCanonical42796` joins the next 135 counted calls as
  well. The authentic left stack and the exposed right prefix are fixed
  there; the theorem records the remaining right bank by an exact formula
  in the original even surplus variables. Their unboundedness is not a
  reachability claim about every assignment.

The scale-2592 donor is reached after some original stack-macro count
`n >= 10^784`. Starting at that donor, write
`A = 586666361184331992845312358261900910382822897375789640183208449414061814331840971380818444142`.
The clock at the second endpoint is
`n + A + (72*4^1292 - 72*4^151 - 1141) + (3960*4^1292 - 13)`.
Thus the new endpoint adds approximately 2.9311×10^781 stack macros
to the donor prefix. Counted calls are accelerated chunks, not individual
Turing-machine transitions.

The exact symbolic entry is established by checking the finite left and
right lists separately, then evaluating their symbolic tails using generic
list lemmas. The original seed supplies the even offsets and all bank
floors. The uniform 251-unit prepayment and 135-call exit lemmas apply
to the authentic entry without picking a prepared offset.

Local Lean 4.36.0-rc2 verified both final declarations. The axiom prints
are `[propext, Classical.choice, Quot.sound]` for both. These declarations
have not been claimed as results of the generic GitHub Actions workflow.
The Node transfer audit was rerun independently (prepared numeric input):
it agreed on both complete tapes and the exact clock through call 42,661.

## Recheck

Regenerate the contextual source via `recheck-fifth-5341.sh` and
`recheck-fifth-5008.sh` in this directory. The regenerated source hashes
for the 5,008-call modules are in `fifth-rooted-source.SHA256SUMS`.
The root and transfer modules depend on the previously built H452
through-2592 Lean stack and the marked-bank modules; set `LEAN_PATH`
to those compiled imports. Then use `recheck-fifth-rooted-transfer.sh`,
with the regenerated output directory as its first argument. This is
a compositional recheck, not a standalone clean CI bootstrap.

The next goal is to authenticate the dispatch out of call 42,796 and
prove the later repair can recur safely without assuming a fixed finite
reserve. Prepared continuations and the exact halt-pattern lemma do not
settle that.
