import ThinStartupTailAffine
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452PostThinProtectedTail
    (j p x y z u s t : Nat) (U R : List Nat) (LU : 366≤U.length) (Len : R.length=364)
    (Scale : 2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6)
    (Full : (h452NormalizeStripResult h452StripControl0 h452StripControl1
      ((U.take 366).map (fun v => v-1)) [2*p+1,9]).2.2.1=x::y::z::u::R)
    (X : 9760068352*4^345+3≤U[2]?.getD 0)
    (Y : 9760068352*4^346+3≤U[1]?.getD 0)
    (Z : 9760068352*4^347+3≤U[0]?.getD 0) :
    let V := ((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14
    ∀ i : Nat, 345≤i → i≤350 → 2340267520*4^i+9≤V[i]?.getD 0 := by
  intro V i I J
  let W := (U.take 366).map (fun v => v-1)
  have LW : W.length=366 := by simp [W,Nat.min_eq_left LU]
  obtain ⟨Hi349,Hi350⟩ := h452PostThinFixedEnd j p x y z u s t W R LW Len Scale Full
  have K : i=345 ∨ i=346 ∨ i=347 ∨ i=348 ∨ i=349 ∨ i=350 := by omega
  rcases K with rfl | rfl | rfl | rfl | rfl | rfl
  · apply (h452PostThinStartupHealthTest _ _ p x y z u s t W R LW Len Full 345 (by decide)).2
    rw [List.getElem?_eq_getElem (by omega : 2<U.length),Option.getD_some] at X
    simp only [show (348:Nat)-345=3 by decide,List.getElem_cons_succ,W,List.getElem_map,List.getElem_take]
    omega
  · apply (h452PostThinStartupHealthTest _ _ p x y z u s t W R LW Len Full 346 (by decide)).2
    rw [List.getElem?_eq_getElem (by omega : 1<U.length),Option.getD_some] at Y
    simp only [show (348:Nat)-346=2 by decide,List.getElem_cons_succ,W,List.getElem_map,List.getElem_take]
    omega
  · apply (h452PostThinStartupHealthTest _ _ p x y z u s t W R LW Len Full 347 (by decide)).2
    rw [List.getElem?_eq_getElem (by omega : 0<U.length),Option.getD_some] at Z
    simp only [show (348:Nat)-347=1 by decide,List.getElem_cons_succ,W,List.getElem_map,List.getElem_take]
    omega
  · rw [h452PostThinStartupFixedSecond p x y z u s t W R LW Len Full]
    omega
  · exact Hi349
  · exact Hi350

#print axioms h452PostThinProtectedTail
end BB6.H452
