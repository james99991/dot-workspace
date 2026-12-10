import H452CanonOtherFloorBase
import H452CanonRootedResidual
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
theorem paid732Weak (a b c d : Nat) (W : List Nat)
    (P : h452Normalize33LeftPaidTo 732 a b c d W) :
    h452Normalize33LeftPaid a b c d W := by
  induction W generalizing a b c d with
  | nil => exact True.intro
  | cons h W ih =>
    obtain ⟨A,B,C,D,E⟩ := P
    exact ⟨A,B,C,by omega,ih _ _ _ _ E⟩

theorem actualLeftPaid732 (e : Nat → Nat) :
    h452Normalize33LeftPaidTo 732 (RX e).a (RX e).b (RX e).c (RX e).d (WX e) := by
  have E := canonicalLower e deepR
  rw [deepHalf] at E
  have K := railLowerAppend (railLowerAppend (railLowerRefl first11) E) (railLowerRefl [0])
  rw [leftBase] at K
  exact h452Normalize33LeftPaidToMono 732
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) K
    h452FifthPreparedCanonicalLeft732

theorem actualPatchedInput (e : Nat → Nat) :
    ClockBudget (h452Normalize33Reserve (WX e).length+732*4^(WX e).length)
      ((2*(payerPatch (RX e)).p+13)::(payerPatch (RX e)).R) := by
  have E := canonicalRightOffset e rightValues
  rw [rightBase] at E
  have Q : H452RailEvenOffset ((2*(payerPatch fifthCanonicalBase).p+13)::(payerPatch fifthCanonicalBase).R)
      ((2*(payerPatch (RX e)).p+13)::(payerPatch (RX e)).R) :=
    .cons (k:=0) (h452RailEvenOffsetSetBoth 1 payerReplacement E)
  rw [WXL,←show fifthCanonicalLeft.length=1141 by decide +kernel]
  exact h452ClockBudgetEvenOffset _ Q payerPatchPreparedInput


#print axioms actualLeftPaid732
#print axioms actualPatchedInput

end BB6.H452.Symbolic.CanonJoin
