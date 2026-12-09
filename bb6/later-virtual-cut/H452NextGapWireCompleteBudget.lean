import H452NextGapWirePay
import H452NextGapBudget
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452GapCombinedDominatesGap (j i : Nat) :
    3074958752*4^i+1≤h452CombinedGapBill j i := by
  unfold h452CombinedGapBill
  rw [Nat.add_mul]
  omega

/-- The extra donor and two bank widths are the only nonterminal
conditions left once the actual inherited wire is paid. -/
theorem h452ClockBudgetFromPaidWire (j d K M F : Nat) (W : List Nat)
    (Wire : H452GapWirePaid j W)
    (Dodd : d%2=1) (Dpaid : h452CombinedGapBill j 344≤d)
    (KO : K%2=0) (MO : M%2=0) (FO : F%2=1)
    (KK : h452CombinedGapBill j 345≤K-5)
    (MM : h452CombinedGapBill j 346≤M-41) :
    ClockBudget 3074958752 (W++[d,K-5,M-41,F]) := by
  rw [show W++[d,K-5,M-41,F]=(W++[d])++[K-5,M-41,F] by simp]
  apply h452GapPaidPacket _ _ _ _ (by simp [Wire.1]) _ _ KO MO FO
    (Nat.le_trans (h452GapCombinedDominatesGap j 345) KK)
    (Nat.le_trans (h452GapCombinedDominatesGap j 346) MM)
  · intro i I
    by_cases H : i<W.length
    · have P := (Wire.2 i (by rw [←Wire.1]; exact H)).2
      simpa only [List.getElem_append_left H,List.getElem?_eq_getElem H,Option.getD_some] using P
    · have E : i=W.length := by simp at I; omega
      simp only [E,List.getElem_append_right (Nat.le_refl W.length),Nat.sub_self,List.getElem_cons_zero]
      exact Dodd
  · intro i I
    by_cases H : i<W.length
    · have P := (Wire.2 i (by rw [←Wire.1]; exact H)).1
      rw [List.getElem?_eq_getElem H,Option.getD_some] at P
      rw [List.getElem_append_left H]
      exact Nat.le_trans (h452GapCombinedDominatesGap j i) P
    · have E : i=344 := by have LW := Wire.1; simp only [List.length_append,List.length_cons,List.length_nil] at I; omega
      subst i
      have LW : W.length=344 := Wire.1
      have I0 : W.length≤344 := Nat.le_of_eq LW
      simp only [List.getElem_append_right I0,LW,Nat.sub_self,List.getElem_cons_zero]
      exact Nat.le_trans (h452GapCombinedDominatesGap j 344) Dpaid

#print axioms h452GapCombinedDominatesGap
#print axioms h452ClockBudgetFromPaidWire
end BB6.H452
