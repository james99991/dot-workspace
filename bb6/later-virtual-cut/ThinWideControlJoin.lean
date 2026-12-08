import ThinWideOldControls
import ThinWideLeftControls
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452WideLeadingControlsJoin (U R T W : List Nat) (r h : Nat)
    (LR : R.length=351) (LT : T.length=14) (L : 367≤U.length)
    (T0 : ∀ a∈T,4294967296≤a) (H : 4294967296≤h) (WH : 4294967296≤W.head?.getD 0)
    (E : U=(R.reverse.drop 1).map (fun v => (v-3)/2)++r::(T++h::W))
    (Old : ∀ (i : Nat) (I : i<U.length), 348≤i → i≤350 → 4294967296≤U[i]) :
    ∀ (i : Nat) (I : i<U.length), 348≤i → i≤366 → 4294967296≤U[i] := by
  intro i I M K
  by_cases B : i≤350
  · exact Old i I M B
  let V := (R.reverse.drop 1).map (fun v => (v-3)/2)
  have LV : V.length=350 := by simp [V,LR]
  change U=V++r::(T++h::W) at E
  rw [List.getElem_of_eq E I,List.getElem_append_right (by omega : V.length≤i)]
  by_cases C : i≤364
  · have V0 : i-V.length=(i-351)+1 := by rw [LV]; omega
    simp only [V0,List.getElem_cons_succ,List.getElem_append_left (show i-351<T.length by omega)]
    exact T0 _ (List.getElem_mem _)
  have N : i=365 ∨ i=366 := by omega
  rcases N with rfl|rfl
  · simp only [LV,show 365-350=14+1 by decide,List.getElem_cons_succ]
    rw [List.getElem_append_right (by rw [LT]; omega)]
    simpa only [LT,Nat.sub_self,List.getElem_cons_zero] using H
  · simp only [LV,show 366-350=15+1 by decide,List.getElem_cons_succ]
    rw [List.getElem_append_right (by rw [LT]; omega)]
    simp only [LT,show 15-14=1 by decide,List.getElem_cons_succ]
    cases W with
    | nil => simp at WH
    | cons h W => simpa only [List.head?_cons,Option.getD_some,List.getElem_cons_zero] using WH

#print axioms h452WideLeadingControlsJoin
end BB6.H452
