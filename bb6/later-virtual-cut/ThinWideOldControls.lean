import ThinOldRailAffineFirst
import ThinWideLedgerSuffix
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452WideZeroBandNewest (u v c r : Nat) (Z S R : List Nat)
    (LS : S.length=350) (Rev : Z.reverse=u::v::S)
    (F : h452O2Prefix ((v-5)/2) (dTwoPostPeelSlots (S++[c])) [u]=r::R)
    (LZ : Z.length=352)
    (Odd : Z[0]'(by omega)%2=1) (Pos : 5≤Z[0]'(by omega)) :
    r=Z[0]'(by omega)-2 := by
  let ps := dTwoPostPeelSlots (S++[c])
  let a := (v-5)/2
  have LP : ps.length=351 := by simp [ps,LS]
  let W := (h452O2Writes a ps).reverse
  have LW : W.length=351 := by simp only [W,List.length_reverse,h452O2WritesLength,LP]
  let A := h452O2Age 0 W
  have AL : A.length=351 := by rw [h452O2AgeLength,LW]
  change h452O2Prefix a ps [u]=r::R at F
  rw [h452O2PrefixVector] at F
  change A++_ = r::R at F
  have H := congrArg (fun q : List Nat => q[0]?) F
  rw [List.getElem?_append_left (by omega : 0<A.length),
    List.getElem?_eq_getElem (by omega : 0<A.length),List.getElem?_cons_zero,Option.some.injEq] at H
  unfold A at H
  rw [h452O2AgeAt 0 W 0 (by omega),Nat.zero_add] at H
  unfold W at H
  rw [List.getElem_reverse] at H
  simp only [h452O2WritesLength,LP,show 351-1-0=349+1 by decide,
    h452O2WritesAtSucc a ps 349 (by omega)] at H
  have V : ps[349]'(by omega)=(S[349]'(by omega)-5)/2 := by
    simp only [ps,dTwoPostPeelSlots,List.getElem_map,List.getElem_append_left (by omega : 349<S.length)]
  have U : S[349]'(by omega)=Z[0]'(by omega) := by
    have H : 351<Z.reverse.length := by simp only [List.length_reverse,LZ]; decide
    have Y := List.getElem_of_eq Rev H
    simpa only [List.getElem_reverse,LZ,show (352:Nat)-1-351=0 by decide,
      List.getElem_cons_succ] using Y.symm
  have K : postPeelO2Reserve 0=0 := rfl
  rw [V,U,K] at H
  omega

theorem h452WideOldControlBounds
    (j u v c r : Nat) (A Z S R U T : List Nat) (D : List Nat)
    (L : R.length=351) (LS : S.length=350) (LA : A.length=j+366)
    (E : Z=sweepOlderPrefix (4*4^(j+14)-305002136) (A.drop (j+14)))
    (Rev : Z.reverse=u::v::S)
    (F : h452O2Prefix ((v-5)/2) (dTwoPostPeelSlots (S++[c])) [u]=r::R)
    (Odd : ∀ (i : Nat) (I : i<Z.length), Z[i]%2=1 ∧ 5≤Z[i])
    (W : ∀ (i : Nat) (I : i<A.length), j+14≤i → i≤j+16 →
      4*4^i+8589934595≤A[i])
    (UE : U=((sweepOlderPrefix 1220008536 R).reverse.drop 1).map (fun v => (v-3)/2)
      ++((r-305002135)/2-1)::(D++T)) :
    ∀ (i : Nat) (I : i<U.length), 348≤i → i≤350 → 4294967296≤U[i] := by
  let V := (sweepOlderPrefix 1220008536 R).reverse
  let P := (V.drop 1).map (fun v => (v-3)/2)
  have LP : P.length=350 := by simp [P,V,h452SweepOlderPrefixLength,L]
  have LZ := congrArg List.length E
  simp only [h452SweepOlderPrefixLength,List.length_drop,LA] at LZ
  change U=P++((r-305002135)/2-1)::(D++T) at UE
  intro i I M K
  by_cases J : i<350
  · have HZ : i+1<Z.reverse.length := by rw [List.length_reverse]; omega
    have OZ := Odd (Z.length-1-(i+1)) (by omega)
    have OZR : Z.reverse[i+1]'HZ%2=1 ∧ 5≤Z.reverse[i+1]'HZ := by
      simpa only [List.getElem_reverse] using OZ
    have F0 := h452MixedRightAffineFromSecondCutInclFirst j u v c r A Z S R L LS LA E Rev F
      (i+1) (by omega) (by omega) OZR.1 OZR.2
    have D0 := W (j+365-(i+1)) (by omega) (by omega) (by omega)
    rw [List.getElem_of_eq UE I]
    simp only [List.getElem_append_left (by omega : i<P.length),P,List.getElem_map,List.getElem_drop,
      Nat.add_comm 1 i,V,F0]
    omega
  · have Idx : i=350 := by omega
    subst i
    have B : Z[0]'(by omega)=A[j+14]'(by omega)-(4*4^(j+14)-305002136) := by
      have K0 : 0<(A.drop (j+14)).length := by simp only [List.length_drop,LA]; omega
      have P := h452SweepOlderPrefixAt (4*4^(j+14)-305002136) (A.drop (j+14)) 0 K0
      simpa only [E,List.getElem_drop,Nat.add_zero,Nat.pow_zero,Nat.mul_one] using P
    have Q := h452WideZeroBandNewest u v c r Z S R LS Rev F (by omega)
      (Odd 0 (by omega)).1 (Odd 0 (by omega)).2
    have M := W (j+14) (by omega) (by omega) (by omega)
    rw [List.getElem_of_eq UE I,List.getElem_append_right (by omega : P.length≤350)]
    simp only [LP,Nat.sub_self,List.getElem_cons_zero]
    have N0 : (305002136:Nat)≤4*4^(j+14) :=
      Nat.le_trans (by decide : 305002136≤4*4^14)
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (by omega)))
    omega

#print axioms h452WideZeroBandNewest
#print axioms h452WideOldControlBounds
end BB6.H452
