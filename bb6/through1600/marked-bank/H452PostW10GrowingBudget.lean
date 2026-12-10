import H452PostW10TransferFold
namespace BB6.H452
set_option maxHeartbeats 1500000

/-- Prepay the whole original bank for k future growing transfers.
A singleton old bank is terminal and receives credit, so it has no
debit constraint. The fresh deposits will be checked separately. -/
def postW10GrowingBudget (k p : Nat) (R : List Nat) : Prop :=
  R≠[] → 4^(k+1)≤2*p+4 ∧ ClockBudget (16*(4^k-1)) R

theorem h452PostW10GrowingBudgetCurrent (k p : Nat) (R : List Nat)
    (B : postW10GrowingBudget (k+1) p R) :
    R≠[] → 6≤p ∧ ClockBudget 48 R := by
  intro N
  obtain ⟨A,C⟩ := B N
  have E : 16 ≤ (4:Nat)^(k+1+1) := Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) (by omega : 2≤k+1+1)
  have F : 4 ≤ (4:Nat)^(k+1) := Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) (by omega : 1≤k+1)
  exact ⟨by omega,clockBudgetMono (by omega) R C⟩

theorem h452PostW10GrowingBudgetNext (k a p : Nat) (R : List Nat)
    (B : postW10GrowingBudget (k+1) p R)
    (D : 4^(k+1)≤2*a+4) :
    postW10GrowingBudget k a (postW10TransferOld p R) := by
  intro _
  refine ⟨D,?_⟩
  cases R with
  | nil =>
    change (2*p+13)%2=1
    omega
  | cons w R =>
    obtain ⟨A,C⟩ := B (by simp)
    let K := 16*((4:Nat)^k-1)
    have G : 0<(4:Nat)^k := Nat.pow_pos (by decide)
    have P : 16 ≤ (4:Nat)^(k+1+1) := Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) (by omega : 2≤k+1+1)
    have M : 6≤p := by omega
    have I : 48+4*K=16*(4^(k+1)-1) := by
      unfold K
      rw [Nat.pow_succ]
      omega
    have Q : ClockBudget (4*K) (clockSweep 48 (w::R)) :=
      (dTwoClockBudgetSweepIff 48 (4*K) (w::R) (by decide)).2 (I.symm ▸ C)
    change ClockBudget K ((2*p-11)::clockSweep 48 (w::R))
    cases E : clockSweep 48 (w::R) with
    | nil =>
      rw [E] at Q
      exact False.elim Q
    | cons x S =>
      rw [E] at Q
      have A' : 16*4^k≤2*p+4 := by
        rw [Nat.pow_succ (4:Nat) (k+1),Nat.pow_succ (4:Nat) k] at A
        omega
      refine ⟨by omega,?_,Q⟩
      unfold K
      omega

/-- The nonterminal horizons shrink by one at every deposit. This
prepaid certificate implies every ordinary 33-block guard in the fold. -/
def postW10DepositPlan (a b : Nat) : List Nat → Prop
  | [] => True
  | e::W => 1≤b ∧ 1≤e ∧ 4^(W.length+1)≤2*a+4 ∧ postW10DepositPlan (b-1) (e-1) W

theorem h452PostW10GrowingPlan (X : PostW10TransferFrame) (W : List Nat)
    (B : postW10GrowingBudget W.length X.p X.R)
    (D : postW10DepositPlan X.a X.b W) :
    postW10GrowingReady X W := by
  induction W generalizing X with
  | nil => exact True.intro
  | cons e W ih =>
    obtain ⟨A,E,F,T⟩ := D
    refine ⟨A,E,h452PostW10GrowingBudgetCurrent W.length X.p X.R B,?_⟩
    exact ih (X.advance e) (h452PostW10GrowingBudgetNext W.length X.a X.p X.R B F) T

/-- Execute all k growing blocks with one budget check on the old
bank and a linear list of fresh-deposit obligations. -/
theorem h452PostW10TransferPrepaid {n : Nat} (X : PostW10TransferFrame)
    (W : List Nat) (L : List (TokL × Nat))
    (B : postW10GrowingBudget W.length X.p X.R)
    (D : postW10DepositPlan X.a X.b W)
    (H : MacroAt n (X.config W L)) :
    MacroAt (n+postW10TransferElapsed X.R.length W.length)
      ((postW10GrowingFinish X W).config [] L) :=
  h452PostW10TransferFold X W L (h452PostW10GrowingPlan X W B D) H

/-- For the measured passes the old bank is a single odd width:
the deep list is empty, so no upfront reserve check is required. -/
theorem h452PostW10TransferOneWidth {n : Nat} (a b p : Nat)
    (W : List Nat) (L : List (TokL × Nat))
    (D : postW10DepositPlan a b W)
    (H : MacroAt n ((⟨a,b,p,[]⟩ : PostW10TransferFrame).config W L)) :
    MacroAt (n+(72*(4^W.length-1)-W.length))
      ((postW10GrowingFinish ⟨a,b,p,[]⟩ W).config [] L) := by
  let X : PostW10TransferFrame := ⟨a,b,p,[]⟩
  have B : postW10GrowingBudget W.length X.p X.R := by
    intro I
    exact (I rfl).elim
  have K := h452PostW10TransferPrepaid X W L B D H
  have C := h452PostW10TransferClockClosed 0 W.length
  simp only [Nat.pow_zero,Nat.zero_add,Nat.mul_one] at C
  have P : 0<(4:Nat)^W.length := Nat.pow_pos (by decide)
  have E : postW10TransferElapsed 0 W.length=72*(4^W.length-1)-W.length := by omega
  simpa only [X,List.length_nil,E] using K

#print axioms h452PostW10GrowingBudgetNext
#print axioms h452PostW10GrowingPlan
#print axioms h452PostW10TransferPrepaid
#print axioms h452PostW10TransferOneWidth
end BB6.H452
