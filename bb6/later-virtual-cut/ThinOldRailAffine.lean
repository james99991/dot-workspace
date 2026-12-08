import ThinStartupHealthArithmetic
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem h452AffineEqRead (A : List Nat) (i j : Nat) (I : i<A.length) (J : j<A.length)
    (E : i=j) : A[i]'I=A[j]'J := by subst j; rfl

theorem h452ZeroToMixedRailAffine (u v c r : Nat) (Z S R : List Nat)
    (L : R.length=351) (LS : S.length=350)
    (Rev : Z.reverse=u::v::S)
    (F : h452O2Prefix ((v-5)/2) (dTwoPostPeelSlots (S++[c])) [u]=r::R)
    (i : Nat) (I : 2≤i) (I' : i<351)
    (Odd : Z.reverse[i]'(by simp only [Rev,List.length_cons,LS]; omega)%2=1)
    (Pay : 5≤Z.reverse[i]'(by simp only [Rev,List.length_cons,LS]; omega)) :
    (sweepOlderPrefix 1220008536 R).reverse[i]'(by
      rw [List.length_reverse,h452SweepOlderPrefixLength,L]; omega)
      =Z.reverse[i]'(by simp only [Rev,List.length_cons,LS]; omega)-1220008544*4^(350-i) := by
  let ps := dTwoPostPeelSlots (S++[c])
  let a := (v-5)/2
  have LP : ps.length=351 := by simp [ps,LS]
  let k := 350-i
  have K : k<351 := by dsimp [k]; omega
  have K1 : k+1<351 := by dsimp [k]; omega
  let A := h452O2Age 0 (h452O2Writes a ps).reverse
  have LA : A.length=351 := by simp only [A,h452O2AgeLength,List.length_reverse,h452O2WritesLength,LP]
  have J : R[k]'(by omega)=A[k+1]'(by omega) := by
    change h452O2Prefix a ps [u]=r::R at F
    rw [h452O2PrefixVector] at F
    change A++sweepOlderPrefix (postPeelO2Reserve ps.length) [u]=r::R at F
    have H := congrArg (fun V : List Nat => V[k+1]?) F
    rw [List.getElem?_append_left (by omega : k+1<A.length)] at H
    simp only [List.getElem?_eq_getElem (by omega : k+1<A.length),List.getElem?_cons_succ,
      List.getElem?_eq_getElem (by omega : k<R.length),Option.some.injEq] at H
    exact H.symm
  have G : ps[i-2]'(by omega)=(Z.reverse[i]'(by simp only [Rev,List.length_cons,LS]; omega)-5)/2 := by
    have J0 : i-2<S.length := by omega
    simp only [ps,dTwoPostPeelSlots,List.getElem_map,List.getElem_append_left J0]
    have C : Z.reverse[i]'(by simp only [Rev,List.length_cons,LS]; omega)=S[i-2]'J0 := by
      have H := List.getElem_of_eq Rev (by simp only [Rev,List.length_cons,LS]; omega :
        i<Z.reverse.length)
      calc
        _ = (u::v::S)[i]'(by simp only [List.length_cons]; omega) := H
        _ = (u::v::S)[i-2+1+1]'(by simp only [List.length_cons]; omega) :=
          h452AffineEqRead _ _ _ _ _ (by omega)
        _ = _ := rfl
    rw [C]
  have Can : 2*ps[i-2]'(by omega)+3=Z.reverse[i]'(by simp only [Rev,List.length_cons,LS]; omega)-2 := by
    rw [G]; omega
  rw [List.getElem_reverse]
  simp only [h452SweepOlderPrefixLength,L,show 351-1-i=k by rfl]
  rw [h452SweepOlderPrefixAt _ _ k (by omega),J]
  unfold A
  have AI : k+1<(h452O2Writes a ps).reverse.length := by
    simpa only [List.length_reverse,h452O2WritesLength,LP] using K1
  rw [h452O2AgeAt _ _ _ AI,Nat.zero_add,List.getElem_reverse]
  have Index : (h452O2Writes a ps).length-1-(k+1)=i-2+1 := by
    rw [h452O2WritesLength,LP]; dsimp [k]; omega
  simp only [Index,h452O2WritesAtSucc a ps (i-2) (by omega),Can]
  have EC := postPeelO2ReserveClosed (k+1)
  have D : (4:Nat)^(k+1)=4^k*4 := Nat.pow_succ _ _
  rw [D] at EC
  change _ = _ - 1220008544*4^k
  omega

theorem h452MixedRightAffineFromSecondCut (j u v c r : Nat) (A Z S R : List Nat)
    (L : R.length=351) (LS : S.length=350) (LA : A.length=j+366)
    (E : Z=sweepOlderPrefix (4*4^(j+14)-305002136) (A.drop (j+14)))
    (Rev : Z.reverse=u::v::S)
    (F : h452O2Prefix ((v-5)/2) (dTwoPostPeelSlots (S++[c])) [u]=r::R)
    (i : Nat) (I : 2≤i) (I' : i<351)
    (Odd : Z.reverse[i]'(by simp only [Rev,List.length_cons,LS]; omega)%2=1)
    (Pay : 5≤Z.reverse[i]'(by simp only [Rev,List.length_cons,LS]; omega)) :
    (sweepOlderPrefix 1220008536 R).reverse[i]'(by
      rw [List.length_reverse,h452SweepOlderPrefixLength,L]; omega) =
      A[j+365-i]'(by omega)-4*4^(j+365-i) := by
  rw [h452ZeroToMixedRailAffine u v c r Z S R L LS Rev F i I I' Odd Pay]
  have LZ := congrArg List.length E
  simp only [h452SweepOlderPrefixLength,List.length_drop,LA] at LZ
  rw [List.getElem_reverse]
  simp only [show Z.length-1-i=351-i by omega]
  have N : 351-i<(A.drop (j+14)).length := by simp only [List.length_drop,LA]; omega
  have H := h452SweepOlderPrefixAt (4*4^(j+14)-305002136) (A.drop (j+14)) (351-i) N
  have H' : Z[351-i]'(by omega)=
      (A.drop (j+14))[351-i]'N-(4*4^(j+14)-305002136)*4^(351-i) := by
    simpa only [E] using H
  simp only [H',List.getElem_drop,show j+14+(351-i)=j+365-i by omega,Nat.sub_sub,Nat.sub_mul]
  have P : 305002136≤(4:Nat)*4^(j+14) := by
    exact Nat.le_trans (by decide : 305002136≤4*4^14)
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (by omega)))
  have P0 : (305002136:Nat)*4^(351-i)=1220008544*4^(350-i) := by
    rw [show 351-i=(350-i)+1 by omega,Nat.pow_succ]
    rw [show ∀ x : Nat, 305002136*(x*4)=1220008544*x by intro x; omega]
  have P1 : (4:Nat)*4^(j+14)*4^(351-i)=4*4^(j+365-i) := by
    rw [Nat.mul_assoc,←Nat.pow_add,show j+14+(351-i)=j+365-i by omega]
  have P2 : (305002136:Nat)*4^(351-i)≤4*4^(j+14)*4^(351-i) := Nat.mul_le_mul_right _ P
  rw [P0,P1] at P2
  rw [P0,P1]
  omega

#print axioms h452ZeroToMixedRailAffine
#print axioms h452MixedRightAffineFromSecondCut
end BB6.H452
