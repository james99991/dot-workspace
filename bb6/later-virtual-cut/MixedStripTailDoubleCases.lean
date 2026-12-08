import MixedStripJoin
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452StripTailDoubleCases (U R T W : List Nat) (r h : Nat)
    (LR : R.length=351) (LT : T.length=14) (L : 366≤U.length)
    (R0 : 2*4^13≤r+1) (T0 : ∀ a∈T,2*4^12≤a+1) (H : 1≤h)
    (E : U=(R.reverse.drop 1).map (fun v => (v-3)/2)++r::(T++h::W)) :
    U.take 350=(R.reverse.drop 1).map (fun v => (v-3)/2) ∧
    2*4^13≤U[350]'(by omega)+1 ∧
    (∀ i (I : i<U.length), 351≤i → i≤363 → 2*4^12≤U[i]+1) ∧
    (∀ i (I : i<U.length), 364≤i → i<366 → 1≤U[i]) := by
  let V := (R.reverse.drop 1).map (fun v => (v-3)/2)
  have LV : V.length=350 := by
    simp only [V,List.length_map,List.length_drop,List.length_reverse,LR]
  change U=V++r::(T++h::W) at E
  subst U
  have K : (V++r::(T++h::W)).take 350=V := by
    rw [←LV,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  refine ⟨K,?_,?_,?_⟩
  · rw [List.getElem_append_right (by rw [LV]; exact Nat.le_refl _)]
    simp only [LV,Nat.sub_self,List.getElem_cons_zero]
    exact R0
  · intro i I C D
    rw [List.getElem_append_right (by rw [LV]; omega)]
    have V0 : i-V.length=(i-351)+1 := by rw [LV]; omega
    simp only [V0,List.getElem_cons_succ,List.getElem_append_left (show i-351<T.length by omega)]
    exact T0 _ (List.getElem_mem _)
  · intro i I C D
    rw [List.getElem_append_right (by rw [LV]; omega)]
    have V0 : i-V.length=(i-351)+1 := by rw [LV]; omega
    simp only [V0,List.getElem_cons_succ]
    have K4 : i=364 ∨ i=365 := by omega
    rcases K4 with rfl|rfl
    · simp only [Nat.reduceSub,List.getElem_append_left (show 13<T.length by omega)]
      have E := T0 (T[13]'(by omega)) (List.getElem_mem _)
      have V : (4:Nat)^12≥2 := by decide
      omega
    · rw [List.getElem_append_right (by omega)]
      simp only [LT,Nat.reduceSub,List.getElem_cons_zero]
      exact H

#print axioms h452StripTailDoubleCases
end BB6.H452
