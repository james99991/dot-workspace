import MixedStripTailDoubleCases
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452StripDoubleControls (U R T W : List Nat) (r h : Nat)
    (LR : R.length=351) (LT : T.length=14) (L : 367≤U.length)
    (T0 : ∀ a∈T,2*4^12≤a+1) (H : 3≤h) (WH : ∀ a∈W,3≤a)
    (E : U=(R.reverse.drop 1).map (fun v => (v-3)/2)++r::(T++h::W)) :
    (∀ (i : Nat) (I : i<U.length), 360≤i → i≤363 → 501≤U[i]) ∧
    (∀ (i : Nat) (I : i<U.length), 364≤i → i≤366 → 3≤U[i]) := by
  let V := (R.reverse.drop 1).map (fun v => (v-3)/2)
  have LV : V.length=350 := by
    simp only [V,List.length_map,List.length_drop,List.length_reverse,LR]
  change U=V++r::(T++h::W) at E
  subst U
  have E0 (i : Nat) (I : i<(V++r::(T++h::W)).length) (LB : 351≤i) (UB : i≤364) :
      2*4^12≤(V++r::(T++h::W))[i]+1 := by
    rw [List.getElem_append_right (by rw [LV]; omega)]
    have V0 : i-V.length=(i-351)+1 := by rw [LV]; omega
    simp only [V0,List.getElem_cons_succ,List.getElem_append_left (show i-351<T.length by omega)]
    exact T0 _ (List.getElem_mem _)
  constructor
  · intro i I M K
    have B := E0 i I (by omega) (by omega)
    have Q : 502≤2*(4:Nat)^12 := by decide
    omega
  · intro i I M K
    have C : i=364 ∨ i=365 ∨ i=366 := by omega
    rcases C with rfl | rfl | rfl
    · have B := E0 364 I (by decide) (by decide)
      have Q : 4≤2*(4:Nat)^12 := by decide
      omega
    · rw [List.getElem_append_right (by rw [LV]; omega)]
      simp only [LV,show 365-350=14+1 by decide,List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [LT]; omega)]
      simpa only [LT,Nat.sub_self,List.getElem_cons_zero] using H
    · rw [List.getElem_append_right (by rw [LV]; omega)]
      simp only [LV,show 366-350=15+1 by decide,List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [LT]; omega)]
      simp only [LT,show 15-14=1 by decide,List.getElem_cons_succ]
      exact WH _ (List.getElem_mem _)

#print axioms h452StripDoubleControls
end BB6.H452
