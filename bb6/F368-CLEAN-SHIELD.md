# F368: halt requires the first dirty allowed anchor

**No blank-tape verdict.** The exact machine is
`1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`; its only
undefined query is D1. The underlying [allowed-anchor proof](F368-AUTHENTIC-ALLOWED.md)
supplies the literal seven-move blank root and the exact clocks
of successful fused episodes.

Here a left side is *clean* if it contains no adjacent `11`.
A first-old seam stop means that the virtual deposited bank
leaves the left scanner waiting after `01`, and the first old
left bit is a 1. This differs from a stop strictly inside the
old left. The two cases were previously separated in the
compiled model; this checkpoint gives a literal reduction.

## Direct kernel proof

- The buffered B/P exit cannot be formed while reading the
  paired bank. At the first bit of each bank pair the raw bit
  is zero; immediately after that zero, every paired-safe
  control state is different from the one-bit B/P state.
- Once reading the old left, a B/P exit that leaves a new
  first 1 must have read a raw 1 immediately before it. This
  would be an adjacent pair in the old left; so the exit leaves
  first bit zero when the old left was clean.
- The other exits are independently safe against a first-old
  seam: B/QP returns head 1, and F/QP and F/QQ have fixed right
  prefixes whose bank cannot end in the dormant `01` state.

[F368CleanBP](F368CleanBP.lean) checks these local facts over
lists of any length, including their literal right shapes.
[F368CleanSeamShield](F368CleanSeamShield.lean) joins the proof
to the exact buffered episode and to the allowed-word closure.
`nextCleanAnchorNoFirstOldSeam` proves that every successful
certified episode from a clean allowed anchor returns to an
anchor that is safe against the first-old seam. Its new left
can still contain an interior pair.

If the starting anchor is both clean and already protected
against the first-old seam, `cleanShieldPositiveReturn`
guarantees a positive-time literal successful return. The
target has the same seam protection. Thus **the only open
condition in this proof is the first actual birth of a dirty
left at an allowed anchor**. The clean, protected seed is the
exact seven-move cut of the blank run. `haltRequiresFirstDirty`
proves that any literal D1 from blank needs a first dirty
return on a positive-time trail of clean protected anchors.
This is a necessary condition, not a proof of nonhalting or
a claim that the first birth is reachable.

## Limits and next step

The earlier [repair examples](F368-BIRTH-REPAIR.md) show that
a prepared clean input can return to a dirty old left. Do not
try to prove that all *prepared* allowed clean anchors stay
clean. The currently useful target is exact reverse
saturation from the first dirty-return guard, restricted to
clean, seam-protected allowed anchors. Positive-return
certificates can also skip a verified dirty repair excursion.

In a local compiled-model test, the clean protected language
has 94 states. Its immediate dirty-birth guard has 35 states;
after one, two, and three inverse steps, the predecessor
DFAs had 291, 1135, and 4706 states, but the next construction
hit a determinization cap. No checked closure was found.
These automata counts are not used in the literal proof.

## Exact bank guard and independent cross-check

[F368CleanBirthGuard](F368CleanBirthGuard.lean) gives an exact
iff for the next return from a clean protected entrance: it is
dirty precisely if its input is A0, the old left starts in a
one, and the scanner on the paired bank from the current right
has exited **before reading the final deposited bit**. This
retains that bit (one) next to the first old left bit (one).
The proof uses the first raw cut, not only an absorbing exit
state at a later point. `haltRequiresReachableEarlyExit`
reduces literal blank halting to the existence of this explicit
guard on the authentic run.

An [independent raw bank-language implementation](f368-clean-first-birth-audit.cjs)
builds a 21-state guard by parsing the reverse right pairs,
then checking the control at the first bit of the final bank
pair. Its intersection with the 94-state protected language
equals the 35-state dirty-birth guard from exact successful
output preimages, in both inclusion directions. The audit
also cross-checks the guard against real local tape effects
from the primitive simulator.

[F368CleanCounterexample](F368CleanCounterexample.lean)
verifies why ignoring the guard fails: the prepared A0
input with left `1L` and right `101010111010101` enters a
dirty return after 31 moves and reaches D1 after 95, for an
arbitrary inherited suffix `L`. With empty `L` this input is
allowed, clean, and already seam-protected. The model check
finds no clean protected predecessor for this particular
cylinder; it does not exclude other first-birth guards.

## Packet-turn grammar experiment

The [mod-three audit](f368-packet-turns-audit.cjs) uses right
packet tokens P=101, K=011101 and A=01 when the old-left
head is 1. Its one-exception grammar requires every A run to
have length divisible by three, except for at most one run of
length 1 modulo three. Intersected with the protected language,
this 107-state candidate excludes the entire early-exit guard
and includes the first 320 modeled blank cuts. It **is not
closed**: a prepared allowed A1 parent with left `000001`
and right `1011101` returns to the A0 counterexample with
left `1` and right `1010111010101`. The script checks the
literal transfer independently. Allowing two such exceptional
runs instead admits a real birth input. The [full table](f368-packet-turns-audit.log)
records all three tests. This points to exceptional-run
provenance rather than a larger raw replay bound.
