import MixedZeroDoubleShape
import PreDonorStrip366
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452StripPlanDoublePowers (U R : List Nat) (L : 366≤U.length) (LR : R.length=351)
    (B : dTwoFloorDepositBudget 1073741824 R)
    (Shape : U.take 350=(R.reverse.drop 1).map (fun v => (v-3)/2))
    (H0 : 2*4^13≤U[350]'(by omega)+1)
    (H1 : ∀ i (I : i<U.length), 351≤i → i≤363 → 2*4^12≤U[i]+1)
    (H2 : ∀ i (I : i<U.length), 364≤i → i<366 → 1≤U[i]) :
    let W := (U.take 366).map (fun v => v-1)
    W.length=366 ∧
    (∀ i (I : i<U.length), i<366 → 1≤U[i]) ∧
    ∀ i (I : i<W.length), 2*4^(W.length-1-i)≤
      (h452StripControl0::h452StripControl1::W)[i]'(by simp only [List.length_cons]; omega)+2 := by
  let W := (U.take 366).map (fun v => v-1)
  have LW : W.length=366 := by simp only [W,List.length_map,List.length_take,Nat.min_eq_left L]
  have Old := h452OldStripShapePaysDouble R U LR B Shape
  have P (i : Nat) (I : i<U.length) (F : i<366) : 1≤U[i] := by
    by_cases J : i<350
    · have V := Old i I J
      have E : 4≤(4:Nat)^(363-i) := by
        exact Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (show 1≤363-i by omega)
      omega
    by_cases J0 : i=350
    · subst i
      have V : (4:Nat)^13≥2 := by decide
      omega
    by_cases J1 : i≤363
    · have V := H1 i I (by omega) J1
      have E : (4:Nat)^12≥2 := by decide
      omega
    · exact H2 i I (by omega) F
  refine ⟨LW,P,?_⟩
  intro i I
  have F : i<366 := by rwa [LW] at I
  rw [show ((U.take 366).map (fun v => v-1)).length-1-i=366-1-i by change W.length-1-i=_; rw [LW]]
  cases i with
  | zero => exact (by decide +kernel : 2*4^365≤h452StripControl0+2)
  | succ i =>
    cases i with
    | zero => exact (by decide +kernel : 2*4^364≤h452StripControl1+2)
    | succ i =>
      have G : i<U.length := by omega
      have Th : i<(U.take 366).length := by simp only [List.length_take,Nat.min_eq_left L]; omega
      have T : W[i]'(by omega)=U[i]-1 := by
        simp only [W,List.getElem_map,List.getElem_take]
      change 2*4^(366-1-(i+1+1))≤W[i]'(by omega)+2
      rw [T]
      have E : 366-1-(i+1+1)=363-i := by omega
      have U1 := P i G (by omega)
      rw [E,show U[i]-1+2=U[i]+1 by omega]
      by_cases J : i<350
      · exact Old i G J
      by_cases J0 : i=350
      · subst i
        exact H0
      · have J1 := H1 i G (by omega) (by omega)
        exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (show 363-i≤12 by omega))) J1

#print axioms h452StripPlanDoublePowers
end BB6.H452
