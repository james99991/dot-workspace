import ThinStartupEndPayments
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452CalibratedFixedStartupFour
    (j : Nat) (Q cS T : List Nat) (LQ : Q.length=352) (LT : T≠[])
    (Anc : cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
      ((debitPrefix (16*4^(j+13)-2) Q)++T)).drop 2)
    (Q349 : Q[349]'(by omega)=9216*4^(j+360)-319) :
    (cS.drop (j+362)).head?.getD 0=8704*4^(j+360)+76250534*4^349-317 := by
  let N := (4:Nat)^(j+360)
  have E := h452CalibratedRailFromDeposit j Q cS T LQ LT Anc 349 (by decide) (by decide)
  have J : j+13+349=j+362 := by omega
  rw [J,Q349] at E
  have P : (32:Nat)*4^(j+13)*4^349=512*N := by
    rw [Nat.mul_assoc,←Nat.pow_add,J]
    dsimp only [N]
    rw [show j+362=(j+360)+2 by omega,Nat.pow_add,Nat.mul_comm (4^(j+360)),←Nat.mul_assoc]
  rw [Nat.sub_mul,P] at E
  have M : (76250534:Nat)*4^349+2≤512*N := by
    have H : 76250534*4^349+2≤512*(4:Nat)^360 := by decide +kernel
    exact Nat.le_trans H (Nat.mul_le_mul_left 512 (Nat.pow_le_pow_right (by decide) (by omega)))
  have P0 : 1≤N := Nat.one_le_pow _ _ (by decide)
  change (cS.drop (j+362)).head?.getD 0=8704*N+76250534*4^349-317
  omega

theorem h452CutFixedStartupFour (j y a b c d u : Nat) (C W : List Nat)
    (CL : C.length=j+366) (WL : C.length=W.length+1)
    (Read : C[j+362]'(by omega)=8704*4^(j+360)+76250534*4^349-317)
    (Odd : C[j+362]'(by omega)%2=1)
    (Def : W=((dTwoFloorDepositSweep 16 C).reverse.drop 3).map (fun n => (n-1)/2)++[u-2,0]) :
    let A := h452NormalizeCutOld y a b c d W
    A[j+362]'(by rw [h452NormalizeCutOldLength,←WL]; omega)=8256*4^(j+360)+76250534*4^349-317 := by
  intro A
  have F : 4^(j+362)=16*(4:Nat)^(j+360) := by
    rw [show j+362=(j+360)+2 by omega,Nat.pow_add,Nat.mul_comm,show (4:Nat)^2=16 by decide]
  have Pay : 32*4^(j+362)+1≤C[j+362]'(by omega) := by
    rw [Read,F,←Nat.mul_assoc]
    have N : 1≤(4:Nat)^(j+360) := Nat.one_le_pow _ _ (by decide)
    omega
  have G := h452InheritedCutAt y a b c d u C W (j+362) WL (by omega) (by omega) Def Odd Pay
  change A[j+362]'_=C[j+362]'_-28*4^(j+362) at G
  rw [G,Read,F,←Nat.mul_assoc]
  have N : 1≤(4:Nat)^(j+360) := Nat.one_le_pow _ _ (by decide)
  omega

theorem h452MixedFixedThreeStartupWords
    (j u v c r : Nat) (A Z S R U T : List Nat)
    (L : R.length=351) (LS : S.length=350) (LA : A.length=j+366)
    (E : Z=sweepOlderPrefix (4*4^(j+14)-305002136) (A.drop (j+14)))
    (Rev : Z.reverse=u::v::S)
    (F : h452O2Prefix ((v-5)/2) (dTwoPostPeelSlots (S++[c])) [u]=r::R)
    (D : ∀ (i : Nat) (I : i<Z.reverse.length), 1≤i → i≤3 →
      Z.reverse[i]%2=1 ∧ 5≤Z.reverse[i])
    (UE : U=((sweepOlderPrefix 1220008536 R).reverse.drop 1).map (fun v => (v-3)/2)++T)
    (X : A[j+362]'(by omega)=8256*4^(j+360)+76250534*4^349-317)
    (Y : A[j+363]'(by omega)=24832*4^(j+360)+16*(76250534*4^348)-34801)
    (Z0 : A[j+364]'(by omega)=230400*4^(j+360)+64*(76250534*4^348)-881249) :
    9760068352*4^345+3≤U[2]?.getD 0 ∧
    9760068352*4^346+3≤U[1]?.getD 0 ∧
    9760068352*4^347+3≤U[0]?.getD 0 := by
  let V := (sweepOlderPrefix 1220008536 R).reverse
  let P := (V.drop 1).map (fun v => (v-3)/2)
  have LV : V.length=351 := by simp only [V,List.length_reverse,h452SweepOlderPrefixLength,L]
  have LP : P.length=350 := by simp [P,LV]
  change U=P++T at UE
  have R0 (i : Nat) (I : i<3) :
      U[i]?.getD 0=(A[j+365-(i+1)]'(by omega)-4*4^(j+365-(i+1))-3)/2 := by
    have J : i+1<Z.reverse.length := by simp only [Rev,List.length_cons,LS]; omega
    have B := D (i+1) J (by omega) (by omega)
    have H := h452MixedRightAffineFromSecondCutInclFirst j u v c r A Z S R L LS LA E Rev F
      (i+1) (by omega) (by omega) B.1 B.2
    rw [UE,List.getElem?_append_left (by omega : i<P.length),
      List.getElem?_eq_getElem (by omega : i<P.length),Option.getD_some]
    simp only [P,List.getElem_map,List.getElem_drop,Nat.add_comm 1 i,V,H]
  have NN : 881249≤(4:Nat)^(j+360) :=
    Nat.le_trans (by decide +kernel : 881249≤4^360)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have C := h452FixedThreeStartupDeposits j
  have P2 : (4:Nat)*4^(j+362)=64*4^(j+360) := by
    rw [show j+362=(j+360)+2 by omega,Nat.pow_add,Nat.mul_comm (4^(j+360)),←Nat.mul_assoc]
  have P3 : (4:Nat)*4^(j+363)=256*4^(j+360) := by
    rw [show j+363=(j+360)+3 by omega,Nat.pow_add,Nat.mul_comm (4^(j+360)),←Nat.mul_assoc]
  have P4 : (4:Nat)*4^(j+364)=1024*4^(j+360) := by
    rw [show j+364=(j+360)+4 by omega,Nat.pow_add,Nat.mul_comm (4^(j+360)),←Nat.mul_assoc]
  constructor
  · have R2 := R0 2 (by decide)
    simp only [show j+365-(2+1)=j+362 by omega,X,P2] at R2
    have B := C.1
    omega
  constructor
  · have R1 := R0 1 (by decide)
    simp only [show j+365-(1+1)=j+363 by omega,Y,P3] at R1
    have B := C.2.1
    omega
  · have R0 := R0 0 (by decide)
    simp only [show j+365-(0+1)=j+364 by omega,Z0,P4] at R0
    have B := C.2.2
    omega

#print axioms h452CalibratedFixedStartupFour
#print axioms h452CutFixedStartupFour
#print axioms h452MixedFixedThreeStartupWords
end BB6.H452
