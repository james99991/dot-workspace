import ThinStartupTailAffine
import H452F4RightDebit
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem h452MixedFixedThreeStartupWordsExact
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
    U[2]?.getD 0=4096*4^(j+360)+38125267*4^349-160 ∧
    U[1]?.getD 0=12288*4^(j+360)+8*(76250534*4^348)-17402 ∧
    U[0]?.getD 0=114688*4^(j+360)+32*(76250534*4^348)-440626 := by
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


#print axioms h452MixedFixedThreeStartupWordsExact
end BB6.H452
