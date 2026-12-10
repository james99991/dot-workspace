import H452SymbolicCore
namespace BB6.H452

/-- B's clock is indexed head outward, unlike the stored donor
bank. Stored W counts are one less than their physical widths. -/
def bClockReserves (d : Nat) : List Nat → List Nat
  | [] => []
  | b::R => (b-1)/4^d :: bClockReserves (d+1) R

def bClockQuotientGuard (fee d : Nat) : List Nat → Prop
  | [] => False
  | [b] => b%2=1
  | b::c::R => b%2=1 ∧ fee≤(b-1)/4^d ∧ bClockQuotientGuard fee (d+1) (c::R)

theorem h452BClockGuardQuotients (fee d : Nat) (R : List Nat) :
    ClockBudget (fee*4^d) R ↔ bClockQuotientGuard fee d R := by
  induction R generalizing d with
  | nil => rfl
  | cons b R ih =>
    cases R with
    | nil => rfl
    | cons c R =>
      simp only [ClockBudget,bClockQuotientGuard]
      have E : 4*(fee*4^d)=fee*4^(d+1) := by rw [Nat.pow_succ]; ac_rfl
      rw [E,ih,Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<(4:Nat)))]
      constructor
      · rintro ⟨O,P,T⟩
        exact ⟨O,by omega,T⟩
      · rintro ⟨O,P,T⟩
        exact ⟨O,by omega,T⟩

def bClockQuotientSweep (fee : Nat) : List Nat → List Nat
  | [] => []
  | [b] => [b+fee]
  | b::c::R => (b-fee)::bClockQuotientSweep fee (c::R)

theorem h452BClockSweepQuotients (fee d : Nat) (R : List Nat)
    (H : ClockBudget (fee*4^d) R) :
    bClockReserves d (clockSweep (fee*4^d) R) =
      bClockQuotientSweep fee (bClockReserves d R) := by
  induction R generalizing d with
  | nil => rfl
  | cons b R ih =>
    have P : 0 < (4:Nat)^d := Nat.pow_pos (by decide)
    cases R with
    | nil =>
      have O : b%2=1 := H
      simp only [clockSweep,bClockReserves,bClockQuotientSweep]
      rw [show b+fee*4^d-1=(b-1)+fee*4^d by omega,Nat.add_mul_div_right _ _ P]
    | cons c R =>
      obtain ⟨_,G,T⟩ := H
      have E : 4*(fee*4^d)=fee*4^(d+1) := by rw [Nat.pow_succ]; ac_rfl
      rw [E] at T
      have K : (b-1)/4^d=(b-fee*4^d-1)/4^d+fee := by
        rw [show b-1=(b-fee*4^d-1)+fee*4^d by omega,Nat.add_mul_div_right _ _ P]
      simp only [clockSweep,bClockReserves,bClockQuotientSweep]
      rw [E,ih (d+1) T]
      exact congrArg (· :: bClockQuotientSweep fee (bClockReserves (d+1) (c::R)))
        (by rw [K,Nat.add_sub_cancel])

private theorem checkBClockBudgetIff (k : Nat) (R : List Nat) :
    checkClockBudgetAged k R=true ↔ ClockBudget k R := by
  induction R generalizing k with
  | nil => simp [checkClockBudgetAged,ClockBudget]
  | cons b R ih =>
    cases R with
    | nil => simp [checkClockBudgetAged,ClockBudget]
    | cons c R =>
      simp only [checkClockBudgetAged,Bool.and_eq_true,decide_eq_true_eq,ClockBudget,ih]

theorem h452BClockCheckQuotients (fee d : Nat) (R : List Nat) :
    checkClockBudgetAged (fee*4^d) R=true ↔ bClockQuotientGuard fee d R :=
  (checkBClockBudgetIff _ _).trans (h452BClockGuardQuotients _ _ _)

#print axioms h452BClockCheckQuotients
#print axioms h452BClockGuardQuotients
#print axioms h452BClockSweepQuotients
end BB6.H452
