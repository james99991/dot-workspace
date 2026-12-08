import H452NextGapRawAffine
import H452F4PhysicalBank
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452GapProtectedRead (a b p x y z u s t : Nat) (U R : List Nat)
    (LU : 366≤U.length) (Len : R.length=364)
    (Full : (h452NormalizeStripResult a b ((U.take 366).map (fun v => v-1)) [2*p+1,9]).2.2.1=x::y::z::u::R)
    (i : Nat) (I : i<344) :
    ((((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14)[i]?).getD 0 =
      2*(U[347-i]'(by omega)-1)+5-17179869184*4^i := by
  let W := (U.take 366).map (fun v => v-1)
  have LW : W.length=366 := by simp [W]; omega
  have P := h452PostThinStartupWord a b p x y z u s t W R LW Len Full i (by omega)
  simp only [show 348-i=(347-i)+1 by omega,List.getElem_cons_succ,W,List.getElem_map,List.getElem_take] at P
  exact P

theorem h452GapPredonorRead
    (j u v c r : Nat) (A Z S R U T : List Nat)
    (L : R.length=351) (LS : S.length=350) (LA : A.length=j+366)
    (E : Z=sweepOlderPrefix (4*4^(j+14)-305002136) (A.drop (j+14)))
    (Rev : Z.reverse=u::v::S)
    (F : h452O2Prefix ((v-5)/2) (dTwoPostPeelSlots (S++[c])) [u]=r::R)
    (Odd : ∀ (i : Nat) (I : i<Z.reverse.length), 1≤i → i<351 → Z.reverse[i]%2=1 ∧ 5≤Z.reverse[i])
    (UE : U=((sweepOlderPrefix 1220008536 R).reverse.drop 1).map (fun v => (v-3)/2)++T)
    (i : Nat) (I : i<350) :
    U[i]?.getD 0=(A[j+365-(i+1)]'(by omega)-4*4^(j+365-(i+1))-3)/2 := by
  let V := (sweepOlderPrefix 1220008536 R).reverse
  let P := (V.drop 1).map (fun v => (v-3)/2)
  have LV : V.length=351 := by simp only [V,List.length_reverse,h452SweepOlderPrefixLength,L]
  have LP : P.length=350 := by simp [P,LV]
  change U=P++T at UE
  have B := Odd (i+1) (by simp only [Rev,List.length_cons,LS]; omega) (by omega) (by omega)
  have H := h452MixedRightAffineFromSecondCutInclFirst j u v c r A Z S R L LS LA E Rev F
      (i+1) (by omega) (by omega) B.1 B.2
  rw [UE,List.getElem?_append_left (by omega : i<P.length),List.getElem?_eq_getElem (by omega : i<P.length),Option.getD_some]
  simp only [P,List.getElem_map,List.getElem_drop,Nat.add_comm 1 i,V,H]

#print axioms h452GapProtectedRead
#print axioms h452GapPredonorRead
end BB6.H452
