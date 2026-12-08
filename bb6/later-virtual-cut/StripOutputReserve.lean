import MixedD2ThroughStrip
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452StripRightIsO2 (a b : Nat) (W R : List Nat) :
    (h452NormalizeStripResult a b W R).2.2.1 =
      (postPeelO2Result a ((b::W).take W.length) R).1 := by
  induction W generalizing a b R with
  | nil => rfl
  | cons c W ih =>
    let V := (2*a+3)::clockSweep 6 R
    have H := ih b c V
    cases E : h452NormalizeStripResult b c W V with
    | mk x P =>
      rcases P with ⟨y,Z,t⟩
      rw [E] at H
      change (let (u,v,L,k) := h452NormalizeStripResult b c W V;
        (u,v,L,shortCount (R.length-1)+13+coreCount (R.length-1)+18+k)).2.2.1=_
      rw [E]
      exact H

theorem h452O2SpareDepositsOfPowers (r a : Nat) (ps : List Nat)
    (H : ∀ i (I : i<ps.length),
      (r+2)*4^(ps.length-1-i)≤2*((a::ps)[i]'(by simp only [List.length_cons]; omega))+4) :
    postPeelO2SpareDeposits r a ps := by
  induction ps generalizing a with
  | nil => trivial
  | cons p ps ih =>
    have H0 := H 0 (by simp)
    change (r+2)*4^ps.length≤2*a+4 at H0
    rw [Nat.add_mul] at H0
    have B := postPeelO2ReserveClosed ps.length
    refine ⟨by omega,ih p ?_⟩
    intro i I
    have K := H (i+1) (by simp only [List.length_cons]; omega)
    have E : (p::ps).length-1-(i+1)=ps.length-1-i := by
      simp only [List.length_cons]
      omega
    simpa only [E,List.getElem_cons_succ] using K

theorem h452StripOutputReserveOfPowers (r a b p : Nat) (W : List Nat)
    (H : ∀ i (I : i<W.length),
      (r+2)*4^(W.length-1-i)≤2*((a::b::W)[i]'(by simp only [List.length_cons]; omega))+4)
    (B : ClockBudget (postPeelO2Reserve W.length+r*4^W.length) [2*p+1,9]) :
    ClockBudget r (h452NormalizeStripResult a b W [2*p+1,9]).2.2.1 := by
  rw [h452StripRightIsO2]
  let ps := (b::W).take W.length
  have L : ps.length=W.length := by simp [ps]
  have D : postPeelO2SpareDeposits r a ps := by
    apply h452O2SpareDepositsOfPowers
    intro i I
    have J : i<W.length := by rwa [L] at I
    have Y := H i J
    rw [show ps.length-1-i=W.length-1-i by rw [L]]
    cases i with
    | zero => exact Y
    | succ i =>
      simp only [ps,List.getElem_cons_succ,List.getElem_take] at Y ⊢
      exact Y
  exact (dTwoPostPeelO2BudgetAndSpare r a ps [2*p+1,9] (by simp) (by rwa [L]) D).2

theorem h452PreDonorPays366PlusTwo (j p : Nat)
    (P : 2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6) :
    ClockBudget (postPeelO2Reserve 366+2*4^366) [2*p+1,9] := by
  have B : 4^366≤(4:Nat)^(j+367) :=
    Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega)
  have E := postPeelO2ReserveClosed 366
  change (2*p+1)%2=1 ∧ postPeelO2Reserve 366+2*4^366+1≤2*p+1 ∧ 9%2=1
  exact ⟨by omega,by omega,by decide⟩

#print axioms h452StripOutputReserveOfPowers
#print axioms h452PreDonorPays366PlusTwo
end BB6.H452
