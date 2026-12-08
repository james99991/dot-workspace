import H452F4ExactDeposits
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452CalibratedF4LeftRail
    (j x : Nat) (Q cS T : List Nat) (LQ : Q.length=352) (LT : T≠[])
    (Anc : cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
      ((debitPrefix (16*4^(j+13)-2) Q)++T)).drop 2)
    (Q347 : Q[347]'(by omega)=512*4^(j+360)+2*x+1) :
    (cS.drop (j+360)).head?.getD 0=480*4^(j+360)+76250534*4^347+2*x+3 := by
  have E := h452CalibratedRailFromDeposit j Q cS T LQ LT Anc 347 (by decide) (by decide)
  have J : j+13+347=j+360 := by omega
  rw [J,Q347,Nat.sub_mul,Nat.mul_assoc,←Nat.pow_add,J] at E
  have M : (76250534:Nat)*4^347+2≤32*4^(j+360) := by
    have H : 76250534*4^347+2≤32*(4:Nat)^360 := by decide +kernel
    exact Nat.le_trans H (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by decide) (by omega)))
  omega

theorem h452CutF4LeftRail (j x y a b c d u : Nat) (C W : List Nat)
    (CL : C.length=j+366) (WL : C.length=W.length+1)
    (Read : C[j+360]'(by omega)=480*4^(j+360)+76250534*4^347+2*x+3)
    (Odd : C[j+360]'(by omega)%2=1)
    (Def : W=((dTwoFloorDepositSweep 16 C).reverse.drop 3).map (fun n => (n-1)/2)++[u-2,0]) :
    let A := h452NormalizeCutOld y a b c d W
    A[j+360]'(by rw [h452NormalizeCutOldLength,←WL]; omega)=452*4^(j+360)+76250534*4^347+2*x+3 := by
  intro A
  have Pay : 32*4^(j+360)+1≤C[j+360]'(by omega) := by rw [Read]; omega
  have E := h452InheritedCutAt y a b c d u C W (j+360) WL (by omega) (by omega) Def Odd Pay
  change A[j+360]'_=C[j+360]'_-28*4^(j+360) at E
  rw [E,Read]
  omega

theorem h452MixedF4LeftRail
    (j x u v c r : Nat) (A Z S R U T : List Nat)
    (L : R.length=351) (LS : S.length=350) (LA : A.length=j+366)
    (E : Z=sweepOlderPrefix (4*4^(j+14)-305002136) (A.drop (j+14)))
    (Rev : Z.reverse=u::v::S)
    (F : h452O2Prefix ((v-5)/2) (dTwoPostPeelSlots (S++[c])) [u]=r::R)
    (D : ∀ (I : 5<Z.reverse.length), Z.reverse[5]%2=1 ∧ 5≤Z.reverse[5])
    (UE : U=((sweepOlderPrefix 1220008536 R).reverse.drop 1).map (fun v => (v-3)/2)++T)
    (X : A[j+360]'(by omega)=452*4^(j+360)+76250534*4^347+2*x+3) :
    U[4]?.getD 0=9760068352*4^343+224*4^(j+360)+x := by
  let V := (sweepOlderPrefix 1220008536 R).reverse
  let P := (V.drop 1).map (fun v => (v-3)/2)
  have LV : V.length=351 := by simp only [V,List.length_reverse,h452SweepOlderPrefixLength,L]
  have LP : P.length=350 := by simp [P,LV]
  change U=P++T at UE
  have B := D (by simp only [Rev,List.length_cons,LS]; decide)
  have H := h452MixedRightAffineFromSecondCutInclFirst j u v c r A Z S R L LS LA E Rev F
      5 (by decide) (by decide) B.1 B.2
  simp only [show j+365-5=j+360 by omega,X] at H
  rw [UE,List.getElem?_append_left (by omega : 4<P.length),
    List.getElem?_eq_getElem (by omega : 4<P.length),Option.getD_some]
  simp only [P,List.getElem_map,List.getElem_drop,V,H]
  have Q : (76250534:Nat)*4^347=2*(9760068352*4^343) := by decide +kernel
  rw [Q]
  omega

#print axioms h452CalibratedF4LeftRail
#print axioms h452CutF4LeftRail
#print axioms h452MixedF4LeftRail
end BB6.H452
