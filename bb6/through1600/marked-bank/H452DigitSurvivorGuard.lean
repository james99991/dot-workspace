import H452DigitPrefixEndpoint
import H452PointwiseClock
import H452CanonMeasuredFrame
namespace BB6.H452
set_option maxHeartbeats 1500000

/-- Drop the promoted mark and preserve all geometric floors on the
strictly deeper original widths. The bounds on the consumed prefix are irrelevant. -/
theorem h452DigitOffmarkDrop
    (R : List Nat) (k lo hi : Nat) (I : k<R.length) (B : ClockBudget lo R)
    (F : ∀ j (J : j+1<R.length), k≤j → hi*4^j+1≤R[j]'(by omega)) :
    ClockBudget (hi*4^k) (R.drop k) := by
  apply h452ClockBudgetRaisePointwise (lo*4^k) (hi*4^k) (R.drop k)
    (h452CanonicalBudgetDrop lo R B k I)
  intro j J
  have E := List.length_drop (i:=k) (l:=R)
  have D : k+j+1<R.length := by omega
  have H := F (k+j) D (by omega)
  rw [List.getElem_drop]
  simpa only [Nat.pow_add,Nat.mul_assoc] using H

/-- The suffix after dropping an additional width can be settled
directly against the old bank, without reconstructing the exact left side. -/
theorem h452DigitOffmarkSweep
    (ms R : List Nat) (b : Nat) :
    (digitBankRun ms (clockSweep b R)).drop 1 =
      clockSweep (b*4^(ms.length+1)+64*digitPrefixValue ms) (R.drop (ms.length+1)) := by
  rw [h452DigitPrefixEndpoint,h452DigitSweepDrop ms.length b,clockSweep_add,h452DigitSweepDrop 1]
  have E : (b*4^ms.length+16*digitPrefixValue ms)*4 =
      b*4^(ms.length+1)+64*digitPrefixValue ms := by
    rw [Nat.pow_succ,Nat.add_mul,Nat.mul_assoc]
    omega
  rw [Nat.pow_one,E]
  simp only [List.drop_drop,Nat.add_comm 1 ms.length]

theorem h452DigitW10TailShape (R : List Nat) (N : 1<(R.drop 1).length)
    (H : R[0]?=some 9) (B : ClockBudget 32 (R.drop 1)) :
    ∃ c S, R=9::(2*c+33)::S ∧ ClockBudget 128 S := by
  cases R with
  | nil => simp at H
  | cons h R =>
    have E : h=9 := by simpa using H
    subst h
    cases R with
    | nil => simp at N
    | cons h R =>
      cases R with
      | nil => simp at N
      | cons g R =>
        have A : h%2=1 ∧ 33≤h ∧ ClockBudget 128 (g::R) := B
        have Q : 2*((h-33)/2)+33=h := by have := A.1; have := A.2.1; omega
        exact ⟨(h-33)/2,g::R,by rw [Q],A.2.2⟩

#print axioms h452DigitOffmarkDrop
#print axioms h452DigitOffmarkSweep
#print axioms h452DigitW10TailShape
end BB6.H452
