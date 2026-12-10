# H452: authentic prefix and first two budget failures

## What the blank run has done

In pinned Lean 4.36.0-rc2, `BB6.H452.Symbolic.blankH452ThroughContext5341`
joins eleven checked certificates to the exact scale-2592 blank checkpoint
of `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`. It validates the first
5,341 fifth-repair calls. The root is at least `10^784` word-stack macro
transitions from blank and the extension adds exactly
`1230328532690444207459532502753662018011157804877431995489495966105598562049648956813226162075467603`
macro transitions. It uses 331 exposed left tokens plus a 2,260-token
context at the start; the uninspected suffix is not reconstructed by
the proposed execution. The root theorem has only the standard axioms
`[propext, Classical.choice, Quot.sound]` (local object SHA-256
`1e1c1a7ae9e08360431bbd7bcf32c9ffd2bc06e030bd3d290e052a021e63f4e5`).

Rebuild the eleven generated Lean source files and the root/join with
`bash recheck-fifth-5341.sh ../.. OUT` from this directory. The script
compares source hashes to the checked versions. Set `VERIFY_LEAN=1`,
`LEAN_BIN` to pinned Lean, and `LEAN_PATH` to the same compiled ancestor
imports used for `H452Rooted2592SymbolicSeed` to check the sources again.
The counted-model input is an untrusted proposal, not the proof's
initial condition. The root equality is kernel checked.

## What happens much farther into the fifth repair (conditional)

Paired prepared replay identifies the same original depth-1147 width on
both failures: at zero-based calls 42,762 and 42,796 it sits in the right
bank at index 1145. Its reserve changes from 3 to 1. In between, it moves
one place toward the head and pays two tall fees of 4 at index 1144:
its finer quotient becomes 15 → 11 → 7. Restoring its original index
therefore subtracts exactly 2 from the coarse quotient without changing
the remainder. The paired replay tracks thirteen neighboring inputs and
guides the conjecture; it does not prove that the blank run reached
call 42,762.

`H452ReserveTransport.lean` proves that two such shallower tall payments
are affordable iff the original coarse quotient is at least 2. Hence a
rail that blocks the first tall guard (coarse reserve below 4) and pays
both shallower tall fees must also block the later short guard (reserve
below 2), if it returns to the original index. A single shallower guard
in general needs one finer base-four digit; the two fees here total 8
and alignment eliminates that requirement.

`H452FirstPayerMinimal.lean` independently checks the 34-call symbolic
connector for the concrete shallow entry with 1,295 right rails and
arbitrary independent even offsets on rails 7 through 1294. Every
nonfinal deep rail needs physical width only `2+2·4^i` and exits with
width reduced by `2·4^i`; the final rail starts at width at least 2 and
receives that credit instead. The theorem covers the connectors and
both accelerated cores, not just ledger arithmetic. Its object uses
only standard axioms (SHA-256
`6350003cb1d06f58f7f2f34934af7f66218ffe218f7fb604e2fe0580b3d44f1d`).
It is a family of prepared inputs, not a proof of entry from blank.
The stronger `H452FirstPayerParametric.lean` checks the same 34 calls
with **any nonempty right bank** behind the seven fixed head rails.
The bank entry requires `ClockBudget 32768 R`, exactly the two coarse
units plus the stored oddness constraints. The returned bank is
`clockSweep 32768 R`. The two tall cores inspect one fewer rail, and
the macro clock is exactly `144·4^(railCount-2)-6`. The output short
guard on the deep bank is equivalent to its original tall guard:
`ClockBudget 32768 (clockSweep 32768 R) ↔ ClockBudget 65536 R`.
Thus the first deep-bank failure forces the second on this connector
whenever the weaker budget for the two shifted payments holds. This is
universal over the bank's length and widths, **not** over the seven
head widths or the left shape. The local object SHA-256 is
`b1abbde865fa43e504198bd3e6f060a2d9097c582cb66637ac12d4b18f3bace5`.
Regenerate the source with the eight-rail probe:
`H452_PAYER_FRAMES=1 node emit-first-payer-connector.cjs ../.. fifth-repair-input/scale2592-proposal.jsonl fifth-repair-input/uncertain-ranges.json 8 > payer-frames.json`,
then `python3 emit-first-payer-parametric.py payer-frames.json`.
Lean checks the resulting equations on the original macro relation
with no dependence on the Node proposal.

Next: compress the pre-failure transfer into parametric sweep blocks,
link the connector's required shallow entry and deep floors to the
actual run, and determine whether larger repair packets return to a
common safe family. Neither the finite prefix nor the local connector
decides halting.
