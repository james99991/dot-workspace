import ThinCalibratedAffine
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452CalibratedOlderStartupMargins (j : Nat) (Q cS T : List Nat)
    (LQ : Q.length=352) (LT : T≠[])
    (Anc : cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
      ((debitPrefix (16*4^(j+13)-2) Q)++T)).drop 2)
    (Strong : ∀ (r : Nat) (I : r<Q.length), 4≤r → r≤347 → 64*4^(j+13+r)+7≤Q[r]) :
    ∀ r : Nat, 4≤r → r≤347 →
      32*4^(j+13+r)+76250534*4^r+9≤(cS.drop (j+13+r)).head?.getD 0 := by
  intro r R0 R1
  rw [h452CalibratedRailFromDeposit j Q cS T LQ LT Anc r (by omega) (by omega)]
  have G := Strong r (by omega) R0 R1
  have E : (32*4^(j+13)-76250534)*4^r=32*4^(j+13+r)-76250534*4^r := by
    rw [Nat.sub_mul,Nat.mul_assoc,←Nat.pow_add]
  rw [E]
  have C : (76250534:Nat)+2≤32*4^(j+13) :=
    Nat.le_trans (by decide : 76250536≤32*4^13)
      (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by decide) (by omega)))
  have P := Nat.mul_le_mul_right ((4:Nat)^r) C
  rw [Nat.add_mul,Nat.mul_assoc,←Nat.pow_add] at P
  have POS : 1≤(4:Nat)^r := Nat.one_le_pow _ _ (by decide)
  omega

theorem h452SecondCutOlderStartupMargins
    (j y a b c d u : Nat) (C W : List Nat) (CL : C.length=j+366) (WL : C.length=W.length+1)
    (Old : ∀ (r : Nat) (I : j+13+r<C.length), 4≤r → r≤347 →
        C[j+13+r]'I%2=1 ∧ 32*4^(j+13+r)+76250534*4^r+9≤C[j+13+r]'I)
    (Def : W=((dTwoFloorDepositSweep 16 C).reverse.drop 3).map (fun n => (n-1)/2)++[u-2,0]) :
    let A := h452NormalizeCutOld y a b c d W
    ∀ (r : Nat) (I : j+13+r<A.length), 4≤r → r≤347 →
        4*4^(j+13+r)+76250534*4^r+9≤A[j+13+r]'I := by
  intro A r I R0 R1
  have H := Old r (by omega) R0 R1
  have Q := h452InheritedCutAt y a b c d u C W (j+13+r) WL (by omega) (by omega) Def
    H.1 (by have J := H.2; omega)
  change A[j+13+r]'I=C[j+13+r]'(by omega)-28*4^(j+13+r) at Q
  rw [Q]
  have M := H.2
  omega

theorem h452MixedOlderStartupMargins
    (j u v c r : Nat) (A Z S R U T : List Nat)
    (L : R.length=351) (LS : S.length=350) (LA : A.length=j+366)
    (E : Z=sweepOlderPrefix (4*4^(j+14)-305002136) (A.drop (j+14)))
    (Rev : Z.reverse=u::v::S)
    (F : h452O2Prefix ((v-5)/2) (dTwoPostPeelSlots (S++[c])) [u]=r::R)
    (EvenDomain : ∀ (i : Nat) (I : i<Z.reverse.length), 2≤i → i<351 →
      Z.reverse[i]%2=1 ∧ 5≤Z.reverse[i])
    (D : ∀ (k : Nat) (I : j+13+k<A.length), 4≤k → k≤347 →
      4*4^(j+13+k)+76250534*4^k+9≤A[j+13+k])
    (UE : U=((sweepOlderPrefix 1220008536 R).reverse.drop 1).map (fun v => (v-3)/2)++T) :
    ∀ (i : Nat) (I : i<U.length) (M : 4≤i) (N : i≤347), 38125267*4^i+3≤U[351-i]'(by
      have LL : 350≤U.length := by simp [UE,h452SweepOlderPrefixLength,L]
      omega) := by
  intro i I M N
  let k := 352-i
  have KI : k<Z.reverse.length := by simp only [Rev,List.length_cons,LS,k]; omega
  have B := EvenDomain k KI (by dsimp [k]; omega) (by dsimp [k]; omega)
  have FX := h452MixedRightAffineFromSecondCut j u v c r A Z S R L LS LA E Rev F
      k (by dsimp [k]; omega) (by dsimp [k]; omega) B.1 B.2
  let V := (sweepOlderPrefix 1220008536 R).reverse
  have VL : V.length=351 := by simp only [V,List.length_reverse,h452SweepOlderPrefixLength,L]
  have VL0 : 351-i<((V.drop 1).map (fun v => (v-3)/2)).length := by
    simp only [List.length_map,List.length_drop,VL]
    omega
  have H := List.getElem_of_eq UE (by
    simp only [UE,List.length_append,List.length_map,List.length_drop,List.length_reverse,
      h452SweepOlderPrefixLength,L]
    omega : 351-i<U.length)
  change U[351-i]'_=(((V.drop 1).map (fun v => (v-3)/2))++T)[351-i]'_ at H
  simp only [List.getElem_append_left VL0,List.getElem_map,List.getElem_drop,
    show 1+(351-i)=k by dsimp [k]; omega] at H
  change V[k]'_=A[j+365-k]'_-4*4^(j+365-k) at FX
  have K : j+365-k=j+13+i := by dsimp [k]; omega
  simp only [K] at FX
  have DA := D i (by omega) M N
  rw [H,FX]
  omega

theorem h452MixedProtectedPrefixFullyPaid
    (a b p x y z u s t : Nat) (U R : List Nat) (LU : 366≤U.length) (Len : R.length=364)
    (Full : (h452NormalizeStripResult a b ((U.take 366).map (fun v => v-1)) [2*p+1,9]).2.2.1=x::y::z::u::R)
    (Guard : ∀ (r : Nat) (I : r<U.length) (B : 4≤r) (A : r≤347),
      38125267*4^r+3≤U[351-r]'(by omega)) :
    ∀ i : Nat, i<344 →
      2340267520*4^i+9≤((((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14)[i]?).getD 0 := by
  intro i I
  let W := (U.take 366).map (fun v => v-1)
  have LW : W.length=366 := by simp [W,Nat.min_eq_left LU]
  apply (h452PostThinStartupHealthTest a b p x y z u s t W R LW Len Full i (by omega)).2
  have E : 348-i=(347-i)+1 := by omega
  have V := Guard (i+4) (by omega) (by omega) (by omega)
  simp only [show 351-(i+4)=347-i by omega] at V
  simp only [E,List.getElem_cons_succ,W,List.getElem_map,List.getElem_take]
  have P : (38125267:Nat)*4^(i+4)=9760068352*4^i := by
    rw [Nat.pow_add,Nat.mul_comm (4^i),←Nat.mul_assoc]
  rw [P] at V
  omega

theorem h452D2RawOlderStartupBounds
    (j x y : Nat) (L S : List Nat) (LL : L.length=346)
    (Y : 8*4^(j+360)+4≤y)
    (Older : ∀ (r : Nat) (I : r<L.reverse.length), 4≤r → 32*4^(j+13+r)+4≤L.reverse[r]) :
    let Q := (((256*4^(j+360)+x+1)::y::L).reverse.map (fun v => 2*v-1))++S
    ∀ (r : Nat) (I : r<Q.length), 4≤r → r≤347 → 64*4^(j+13+r)+7≤Q[r] := by
  intro Q r I R0 R1
  let V := L.reverse.map (fun v => 2*v-1)
  have LV : V.length=346 := by simp [V,LL]
  have Eq : Q=V++(2*y-1)::(2*(256*4^(j+360)+x+1)-1)::S := by
    simp only [Q,V,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append]
  rcases Nat.lt_or_ge r 346 with P | P
  · have H := Older r (by simpa only [List.length_reverse,LL] using P) R0
    simp only [Eq,List.getElem_append_left (by omega : r<V.length),V,List.getElem_map]
    omega
  · have K : r=346 ∨ r=347 := by omega
    rcases K with rfl | rfl
    · simp only [Eq,List.getElem_append_right (by omega : V.length≤346),
        LV,Nat.sub_self,List.getElem_cons_zero]
      have E : 4^(j+360)=(4:Nat)^(j+13+346)*4 := by
        rw [show j+360=(j+13+346)+1 by omega,Nat.pow_succ]
      rw [E] at Y
      omega
    · simp only [Eq,List.getElem_append_right (by omega : V.length≤347),
        LV,show (347:Nat)-346=1 by decide,List.getElem_cons_succ,List.getElem_cons_zero]
      rw [show j+13+347=j+360 by omega]
      have N : 1≤(4:Nat)^(j+360) := Nat.one_le_pow _ _ (by decide)
      omega

#print axioms h452MixedProtectedPrefixFullyPaid
#print axioms h452D2RawOlderStartupBounds
#print axioms h452CalibratedOlderStartupMargins
#print axioms h452SecondCutOlderStartupMargins
#print axioms h452MixedOlderStartupMargins
end BB6.H452
