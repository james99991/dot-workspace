import H452F4AfterStrip
import H452NextLateExposed
import H452NextLateLeadReads
import MixedStripThinControls
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

/-- All the post-gap coordinates that originate at one actual strip
input. Both the left and right interface names are from one witness. -/
def H452GapStripPayload (U : List Nat) (L : List (TokL × Nat)) (head : Nat) : Prop :=
  ∃ (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 : Nat)
    (T : List (TokL × Nat)),
    L=h452GapLeftStencil v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 T ∧
    head=2*v17+768739690 ∧
    T=(.Z,1)::h452PostBandTurnStack (U.drop 368) [(.W,1),(.O,1)] ∧
    v14=U[365]?.getD 0 ∧ v15=U[366]?.getD 0+1 ∧ v16=U[367]?.getD 0+1 ∧
    let V := [2*v13+1,2*v12+1,2*v11+1,2*v10+1,2*v9+1,2*v8+1,2*v7+1,2*v6+1,
      2*v5+1,2*v4+1,2*v3+1,2*v2+1,2*v1+1,2*v0+1,2*v17+1]
    ∀ i : Nat, i<15 → V[i]?.getD 0+1=2*U[364-i]?.getD 0+4-4*4^i

theorem h452LateStripTerminalAt (U : List Nat) (p : Nat) (LU : 366≤U.length) :
    let W := (U.take 366).map (fun v => v-1)
    let X := h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]
    X.1=U[364]?.getD 0-1 ∧ X.2.1=U[365]?.getD 0-1 := by
  intro W X
  have E : U.take 366=(U.take 364)++[U[364]'(by omega),U[365]'(by omega)] := by
    have H := List.take_succ_eq_append_getElem (i:=365) (l:=U) (by omega)
    rw [H,List.take_succ_eq_append_getElem (i:=364) (l:=U) (by omega),List.append_assoc]
    rfl
  change (h452NormalizeStripResult _ _ W _).1=U[364]?.getD 0-1 ∧
    (h452NormalizeStripResult _ _ W _).2.1=U[365]?.getD 0-1
  simp only [W,E,List.map_append,List.map_cons,List.map_nil,
    List.getElem?_eq_getElem (by omega : 364<U.length),List.getElem?_eq_getElem (by omega : 365<U.length),
    Option.getD_some]
  exact h452StripFinalControls _ _ _ _ _ _

private theorem h452LateDecodeStartup (w : Nat) (H : w%2=1 ∧ 4294967295≤w) :
    2*((w-4294967295)/2)+4294967295=w := by omega

private theorem h452LateThreeStripHeads (s62 s63 s64 q r x : Nat)
    (Q : 2*q+9=2*s63+3-2) (R : 2*r+15=2*s62+3-8)
    (X : x=s64-1) (A : 4294967296≤s62) (B : 4294967296≤s63)
    (C : 4294967296≤s64) :
    2*((x-2-2147483644)+2147483646)+2=2*s64 ∧
    2*((q-2147483644)+2147483641)+2=2*s63-12 ∧
    2*((r-2147483644)+2147483623)+2=2*s62-60 := by omega

private theorem h452LateStripRawFirst (p q r s u : Nat) (U R : List Nat)
    (LU : 368≤U.length) (LR : R.length=364)
    (Wide : ∀ i : Nat, 348≤i → i≤366 → 4294967296≤U[i]?.getD 0)
    (E : (h452NormalizeStripResult h452StripControl0 h452StripControl1
        ((U.take 366).map (fun v => v-1)) [2*p+1,9]).2.2.1=
      (2*q+9)::(2*r+15)::(2*s+39)::(2*u+135)::R) :
    2*q+9=2*U[363]?.getD 0+3-2 ∧ 2*r+15=2*U[362]?.getD 0+3-8 := by
  have LV : ((2*q+9)::(2*r+15)::(2*s+39)::(2*u+135)::R).length=368 := by simp [LR]
  have Q := h452StripLeadRightAffine h452StripControl0 h452StripControl1 p U
    ((2*q+9)::(2*r+15)::(2*s+39)::(2*u+135)::R) (by omega) LV E 0 (by decide)
    (by have P := Wide 363 (by decide) (by decide)
        rw [List.getElem?_eq_getElem (by omega : 363<U.length),Option.getD_some] at P
        exact Nat.le_trans (Nat.one_le_pow 32 2 (by decide)) P)
  have R0 := h452StripLeadRightAffine h452StripControl0 h452StripControl1 p U
    ((2*q+9)::(2*r+15)::(2*s+39)::(2*u+135)::R) (by omega) LV E 1 (by decide)
    (by have P := Wide 362 (by decide) (by decide)
        rw [List.getElem?_eq_getElem (by omega : 362<U.length),Option.getD_some] at P
        exact Nat.le_trans (Nat.one_le_pow 32 2 (by decide)) P)
  have T0 : 2*q+9=2*U[363]?.getD 0+3-2 := by
    simpa only [List.getElem?_eq_getElem (by omega : 363<U.length),Option.getD_some,
      Nat.sub_zero,List.getElem_cons_zero,Nat.pow_zero,Nat.mul_one] using Q
  have T1 : 2*r+15=2*U[362]?.getD 0+3-8 := by
    simpa only [List.getElem?_eq_getElem (by omega : 362<U.length),Option.getD_some,
      Nat.reduceSub,List.getElem_cons_succ,List.getElem_cons_zero,Nat.pow_one,Nat.reduceMul] using R0
  exact ⟨T0,T1⟩

private theorem h452LateStripRawMoved (p q r s u : Nat) (U R : List Nat)
    (LU : 368≤U.length) (LR : R.length=364)
    (Wide : ∀ i : Nat, 348≤i → i≤366 → 4294967296≤U[i]?.getD 0)
    (E : (h452NormalizeStripResult h452StripControl0 h452StripControl1
        ((U.take 366).map (fun v => v-1)) [2*p+1,9]).2.2.1=
      (2*q+9)::(2*r+15)::(2*s+39)::(2*u+135)::R)
    (Lead : ∀ i : Nat, i<14 →
      (((2*s+7)::(2*u+7)::clockSweep 512 R)[i]?.getD 0)%2=1 ∧
      4294967295≤((2*s+7)::(2*u+7)::clockSweep 512 R)[i]?.getD 0) :
    let S := (2*s+7)::(2*u+7)::clockSweep 512 R
    let Rr := fun i : Nat => (S[i]?.getD 0-4294967295)/2
    ∀ (i : Nat) (I : i<12),
          ([2*Rr 0+4294967295,2*Rr 1+4294967295,2*Rr 2+4294967295,2*Rr 3+4294967295,
            2*Rr 4+4294967295,2*Rr 5+4294967295,2*Rr 6+4294967295,2*Rr 7+4294967295,
            2*Rr 8+4294967295,2*Rr 9+4294967295,2*Rr 10+4294967295,2*Rr 11+4294967295] : List Nat)[i]?.getD 0
              =2*U[361-i]'(by omega)+3-64*4^i := by
  intro S Rr
  have Exact (i : Nat) (I : i<12) :
      S[i]?.getD 0=2*U[361-i]'(by omega)+3-64*4^i := by
    have W := Wide (361-i) (by omega) (by omega)
    rw [List.getElem?_eq_getElem (by omega : 361-i<U.length),Option.getD_some] at W
    exact h452LateStartupLeadRead h452StripControl0 h452StripControl1 p q r s u U R
      (by omega) LR E i I (Nat.le_trans (Nat.one_le_pow 32 2 (by decide)) W)
  intro i I
  rw [←Exact i I]
  let f := fun j : Nat => 2*Rr j+4294967295
  have E : ([2*Rr 0+4294967295,2*Rr 1+4294967295,2*Rr 2+4294967295,2*Rr 3+4294967295,
    2*Rr 4+4294967295,2*Rr 5+4294967295,2*Rr 6+4294967295,2*Rr 7+4294967295,
    2*Rr 8+4294967295,2*Rr 9+4294967295,2*Rr 10+4294967295,2*Rr 11+4294967295] : List Nat)
      =(List.range 12).map f := rfl
  rw [E,List.getElem?_map,List.getElem?_range I,Option.map_some,Option.getD_some]
  exact h452LateDecodeStartup _ (Lead i (by omega))


theorem h452LateStripProducesPayload (p q r s u : Nat) (U R : List Nat)
    (LU : 368≤U.length) (LR : R.length=364)
    (Wide : ∀ i : Nat, 348≤i → i≤366 → 4294967296≤U[i]?.getD 0)
    (E : (h452NormalizeStripResult h452StripControl0 h452StripControl1
        ((U.take 366).map (fun v => v-1)) [2*p+1,9]).2.2.1=
      (2*q+9)::(2*r+15)::(2*s+39)::(2*u+135)::R)
    (Lead : ∀ i : Nat, i<14 →
      (((2*s+7)::(2*u+7)::clockSweep 512 R)[i]?.getD 0)%2=1 ∧
      4294967295≤((2*s+7)::(2*u+7)::clockSweep 512 R)[i]?.getD 0) :
    let X := h452NormalizeStripResult h452StripControl0 h452StripControl1
      ((U.take 366).map (fun v => v-1)) [2*p+1,9]
    let S := (2*s+7)::(2*u+7)::clockSweep 512 R
    h452RefinedGapCarry (H452GapStripPayload U) r q (X.1-2) (X.2.1-2)
      (U[366]?.getD 0-2) S ((.Z,1)::h452PostBandTurnStack (U.drop 367) [(.W,1),(.O,1)]) := by
  intro X S
  let Rr := fun i : Nat => (S[i]?.getD 0-4294967295)/2
  let l1 := r-2147483644
  let l3 := q-2147483644
  let l5 := (X.1-2)-2147483644
  let l7 := (X.2.1-2)-2147483643
  let l9 := (U[366]?.getD 0-2)-2147483645
  let T := (.Z,1)::h452PostBandTurnStack (U.drop 368) [(.W,1),(.O,1)]
  let g := U[367]?.getD 0+1
  have TT : (.Z,1)::h452PostBandTurnStack (U.drop 367) [(.W,1),(.O,1)] =
      (.Z,1)::(.W,2*g+1)::T := by
    rw [List.drop_eq_getElem_cons (by omega : 367<U.length)]
    simp only [g,T,List.getElem?_eq_getElem (by omega : 367<U.length),Option.getD_some,
      h452PostBandTurnStack,List.foldr_cons,Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]
  unfold h452RefinedGapCarry h452StartupGapCarry
  rw [TT]
  change H452GapStripPayload U
    ((.O,0)::(.W,2*Rr 10+4285825624)::(h452NormalizeStartupTail l1 l3 l5 l7 l9
      (Rr 0) (Rr 1) (Rr 2) (Rr 3) (Rr 4) (Rr 5) (Rr 6) (Rr 7) (Rr 8) (Rr 9)
      (Rr 10) (Rr 11) (Rr 12) (Rr 13) ((.Z,1)::(.W,2*g+1)::T)).drop 2)
    (2*(Rr 11+1744830463)+768739690)
  have L := h452GapLeftFromStartup l1 l3 l5 l7 l9 (Rr 0) (Rr 1) (Rr 2) (Rr 3) (Rr 4) (Rr 5)
    (Rr 6) (Rr 7) (Rr 8) (Rr 9) (Rr 10) (Rr 11) (Rr 12) (Rr 13) g T
  have G := h452LateStripTerminalAt U p (by omega)
  change X.1=U[364]?.getD 0-1 ∧ X.2.1=U[365]?.getD 0-1 at G
  have V364 := Wide 364 (by decide) (by decide)
  have V365 := Wide 365 (by decide) (by decide)
  have V366 := Wide 366 (by decide) (by decide)
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,Rr 11+1744830463,T,L,rfl,rfl,?_,?_,rfl,?_⟩
  · dsimp only [l7]; omega
  · dsimp only [l9]; omega
  · as_aux_lemma =>
      obtain ⟨T0,T1⟩ := h452LateStripRawFirst p q r s u U R LU LR Wide E
      have V362 := Wide 362 (by decide) (by decide)
      have V363 := Wide 363 (by decide) (by decide)
      obtain ⟨ER0,ER1,ER2⟩ := h452LateThreeStripHeads (U[362]?.getD 0) (U[363]?.getD 0) (U[364]?.getD 0)
        q r X.1 T0 T1 G.1 V362 V363 V364
      have E0 : 2*(l5+2147483646)+2=2*U[364]'(by omega) := by
        simpa only [l5,List.getElem?_eq_getElem (by omega : 364<U.length),Option.getD_some] using ER0
      have E1 : 2*(l3+2147483641)+2=2*U[363]'(by omega)-12 := by
        simpa only [l3,List.getElem?_eq_getElem (by omega : 363<U.length),Option.getD_some] using ER1
      have E2 : 2*(l1+2147483623)+2=2*U[362]'(by omega)-60 := by
        simpa only [l1,List.getElem?_eq_getElem (by omega : 362<U.length),Option.getD_some] using ER2
      have Re := h452LateStripRawMoved p q r s u U R LU LR Wide E Lead
      have J := h452LateStartupExposesAll U (l1+2147483623) (l3+2147483641) (l5+2147483646)
        (Rr 0) (Rr 1) (Rr 2) (Rr 3) (Rr 4) (Rr 5) (Rr 6) (Rr 7) (Rr 8) (Rr 9) (Rr 10) (Rr 11)
        (by omega) E0 E1 E2 Re
      intro VV i I
      simpa only [List.getElem?_eq_getElem (by omega : 364-i<U.length),Option.getD_some] using J i I

#print axioms h452LateStripRawFirst
#print axioms h452LateStripRawMoved
#print axioms h452LateStripProducesPayload
end BB6.H452
