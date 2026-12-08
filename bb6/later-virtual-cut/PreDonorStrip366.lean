import PreDonorFixedControls
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452PostPeelDepositsOfPowers (a : Nat) (ps : List Nat)
    (H : ∀ i (I : i<ps.length), 4^(ps.length-1-i)≤(a::ps)[i]'(by simp only [List.length_cons]; omega)+2) :
    postPeelO2Deposits a ps := by
  induction ps generalizing a with
  | nil => trivial
  | cons p ps ih =>
    have H0 := H 0 (by simp)
    change 4^ps.length≤a+2 at H0
    have B := postPeelO2ReserveClosed ps.length
    refine ⟨by omega,ih p ?_⟩
    intro i I
    have K := H (i+1) (by simp only [List.length_cons]; omega)
    have E : (p::ps).length-1-(i+1)=ps.length-1-i := by
      simp only [List.length_cons]
      omega
    simpa only [E,List.getElem_cons_succ] using K

theorem h452NormalizeStripPowers (a b p : Nat) (W : List Nat)
    (H : ∀ i (I : i<W.length), 4^(W.length-1-i)≤(a::b::W)[i]'(by simp only [List.length_cons]; omega)+2)
    (B : ClockBudget (postPeelO2Reserve W.length) [2*p+1,9]) :
    h452NormalizeStripBudget a b W [2*p+1,9] := by
  rw [h452NormalizeStripBudgetIff]
  have L : ((b::W).take W.length).length=W.length := by simp
  apply dTwoPostPeelO2BudgetOfReserve _ _ _ (by simp)
  · rwa [L]
  · apply h452PostPeelDepositsOfPowers
    intro i I
    have J : i<W.length := by rwa [L] at I
    have Y := H i J
    rw [show ((b::W).take W.length).length-1-i=W.length-1-i by omega]
    cases i with
    | zero => exact Y
    | succ i =>
      simp only [List.getElem_cons_succ,List.getElem_take] at Y ⊢
      exact Y

theorem bH452PreDonorThrough366 {n : Nat}
    (j b p : Nat) (W U : List Nat) (T : List (TokL × Nat)) (L : W.length=366)
    (Scale : 2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6)
    (Pay : ∀ i (I : i<W.length), 4^(W.length-1-i)≤(h452StripControl0::b::W)[i]'(by simp only [List.length_cons]; omega)+2)
    (H : MacroAt n ⟨.mEL,(.O,1)::(.W,228751602*4^353-3)::(.O,0)::(.W,2*b+4)::
          (W++U).foldr (fun q U => (.Z,1)::(.W,2*q+5)::U) T,
        [(.W,1),(.O,1),(.W,2*p+1),(.O,1),(.W,9)]⟩) :
    let (a',b',R,t) := h452NormalizeStripResult h452StripControl0 b W [2*p+1,9]
    MacroAt (n+4+t) ⟨.mBR,h452NormalizeStripLeft a' b' []
      (U.foldr (fun q U => (.Z,1)::(.W,2*q+5)::U) T),oddRelayFeed R⟩ := by
  have B := h452PreDonorPays366 j p Scale
  rw [←L] at B
  exact bH452NormalizeOpeningThroughStrip h452StripControl0 b p W _
    (h452NormalizeStripPowers _ _ _ _ Pay B)
    (by simpa only [List.foldr_append,h452StripFixedControlBills.2.2.2] using H)

#print axioms h452NormalizeStripPowers
#print axioms bH452PreDonorThrough366
end BB6.H452
