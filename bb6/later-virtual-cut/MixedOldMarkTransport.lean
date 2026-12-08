import MixedZeroWritten
import MixedExactFifthRail
import MixedInheritedCutAt
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452CalibratedCutRailRead (j y a b c d u : Nat) (V W : List Nat)
    (L : V.length=j+366) (WL : V.length=W.length+1)
    (E : V[j+361]'(by omega)=128*4^(j+360)+76250534*4^348-25)
    (Odd : V[j+361]'(by omega)%2=1)
    (Def : W=((dTwoFloorDepositSweep 16 V).reverse.drop 3).map (fun n => (n-1)/2)++[u-2,0]) :
    ∃ (I : j+361<(h452NormalizeCutOld y a b c d W).length),
      (h452NormalizeCutOld y a b c d W)[j+361]'I=16*4^(j+360)+76250534*4^348-25 := by
  have P : 4^(j+361)=4*(4:Nat)^(j+360) := (Nat.pow_succ 4 (j+360)).trans (Nat.mul_comm _ _)
  have Pay : 32*4^(j+361)+1≤V[j+361]'(by omega) := by
    have H : 26≤76250534*4^348 := by decide +kernel
    rw [E,P,←Nat.mul_assoc]
    omega
  have H := h452InheritedCutAt y a b c d u V W (j+361) WL (by omega) (by omega) Def Odd Pay
  refine ⟨by rw [h452NormalizeCutOldLength,←WL]; omega,?_⟩
  rw [H,E,P,←Nat.mul_assoc]
  have N : 1≤(4:Nat)^(j+360) := Nat.one_le_pow _ _ (by decide)
  omega

theorem h452CutRailToZeroReverse (j : Nat) (A Z : List Nat)
    (L : A.length=j+366) (LZ : Z.length=352)
    (E : A[j+361]'(by omega)=16*4^(j+360)+76250534*4^348-25)
    (Q : Z=sweepOlderPrefix (4*4^(j+14)-305002136) (A.drop (j+14))) :
    Z.reverse[4]'(by rw [List.length_reverse,LZ]; decide)=610004272*4^347-25 := by
  rw [List.getElem_reverse]
  simp only [LZ,show (352:Nat)-1-4=347 by decide]
  have I : 347<(A.drop (j+14)).length := by rw [List.length_drop,L]; omega
  have F : Z[347]'(by omega)=(A.drop (j+14))[347]'I-(4*4^(j+14)-305002136)*4^347 := by
    simpa only [Q] using h452SweepOlderPrefixAt (4*4^(j+14)-305002136) (A.drop (j+14)) 347 I
  simp only [F,List.getElem_drop,show j+14+347=j+361 by omega,E,Nat.sub_mul]
  have P : (4:Nat)*4^(j+14)*4^347=16*4^(j+360) := by
    rw [Nat.mul_assoc,←Nat.pow_add,show j+14+347=j+360+1 by omega,Nat.pow_succ]
    rw [show ∀ x : Nat, 4*(x*4)=16*x by intro x; omega]
  rw [P]
  have B : (305002136:Nat)*4^347+76250534*4^348=610004272*4^347 := by decide +kernel
  have C : (305002136:Nat)*4^347≤76250534*4^348 := by decide +kernel
  have D : (76250534:Nat)*4^348≤16*4^(j+360) :=
    Nat.le_trans (by decide +kernel : 76250534*4^348≤16*4^360)
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) (by omega)))
  omega

theorem h452ZeroToMixedRail (u v c r : Nat) (S R : List Nat)
    (L : R.length=351) (LS : S.length=350)
    (Z : S[2]'(by omega)=610004272*4^347-25)
    (F : h452O2Prefix ((v-5)/2) (dTwoPostPeelSlots (S++[c])) [u]=r::R) :
    (sweepOlderPrefix 1220008536 R).reverse[4]'(by
      rw [List.length_reverse,h452SweepOlderPrefixLength,L]; decide)=305002136*4^347-25 := by
  let ps := dTwoPostPeelSlots (S++[c])
  let a := (v-5)/2
  have LP : ps.length=351 := by simp [ps,LS]
  have P2 : ps[2]'(by omega)=(S[2]'(by omega)-5)/2 := by
    simp only [ps,dTwoPostPeelSlots,List.getElem_map,List.getElem_append_left (by omega : 2<S.length)]
  have I : 347<R.length := by omega
  have WI : 348<(h452O2Writes a ps).reverse.length := by
    rw [List.length_reverse,h452O2WritesLength,LP]
    decide
  have Ai : 348<(h452O2Age 0 (h452O2Writes a ps).reverse).length := by
    rwa [h452O2AgeLength]
  have J : R[346]'(by omega)=(h452O2Age 0 (h452O2Writes a ps).reverse)[347]'(by omega) := by
    have K : 347<(h452O2Age 0 (h452O2Writes a ps).reverse).length := by omega
    have Y := congrArg (fun A : List Nat => A[347]?) F
    rw [h452O2PrefixVector,List.getElem?_append_left K] at Y
    simp only [List.getElem?_eq_getElem (by simp only [List.length_cons]; omega : 347<(r::R).length),
      List.getElem?_eq_getElem K, Option.some.injEq] at Y
    exact Y.symm
  rw [List.getElem_reverse]
  simp only [h452SweepOlderPrefixLength,L,show (351:Nat)-1-4=346 by decide]
  rw [h452SweepOlderPrefixAt _ _ _ (by omega),J,h452O2AgeAt _ _ _ (by omega),
    Nat.zero_add,List.getElem_reverse]
  have C : (h452O2Writes a ps).length-1-347=3 := by rw [h452O2WritesLength,LP] <;> decide
  simp only [C,h452O2WriteAtThree a ps (by omega),P2,Z]
  have G := postPeelO2ReserveClosed 347
  have H : (1220008536:Nat)*4^346=305002134*4^347 := by decide +kernel
  have POS : 1≤(4:Nat)^347 := Nat.one_le_pow _ _ (by decide)
  omega

theorem h452ReadCarriedMark (AF U T : List Nat) (L : AF.length=351)
    (E : U=(AF.reverse.drop 1).map (fun v => (v-3)/2)++T)
    (Rail : AF.reverse[4]'(by rw [List.length_reverse,L]; decide)=305002136*4^347-25) :
    U[3]?.getD 0=152501068*4^347-14 := by
  let V := (AF.reverse.drop 1).map (fun v => (v-3)/2)
  have I : 3<V.length := by simp [V,L]
  rw [E,List.getElem?_append_left I,List.getElem?_eq_getElem I,Option.getD_some]
  simp only [V,List.getElem_map,List.getElem_drop,show 1+3=4 by decide,Rail]

#print axioms h452CalibratedCutRailRead
#print axioms h452CutRailToZeroReverse
#print axioms h452ZeroToMixedRail
#print axioms h452ReadCarriedMark
end BB6.H452
