import H452CanonLeft732
import H452CanonExactGate
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def payerReplacement : Nat := fifthExactPayerAt5008+481*4^1143

def payerPatch (X : H452Normalize33Tape) : H452Normalize33Tape :=
  {X with R := X.R.set 1 payerReplacement}

theorem payerPatchPreparedInput :
    ClockBudget (h452Normalize33Reserve fifthCanonicalLeft.length+732*4^fifthCanonicalLeft.length)
      ((2*(payerPatch fifthCanonicalBase).p+13)::(payerPatch fifthCanonicalBase).R) := by
  apply checkClockBudgetAgedSound
  decide +kernel

theorem h452RailEvenOffsetSetBoth (i n : Nat) {U V : List Nat}
    (H : H452RailEvenOffset U V) :
    H452RailEvenOffset (U.set i n) (V.set i n) := by
  induction H generalizing i with
  | nil => exact .nil
  | cons H ih =>
    cases i with
    | zero => exact .cons (k:=0) H
    | succ i => exact .cons (ih i)

#print axioms payerPatchPreparedInput
#print axioms h452RailEvenOffsetSetBoth
end BB6.H452
