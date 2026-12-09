import H452QuarterCutVector
import H452QuarterRawMargin
import MixedOldDoubleBudget
import MixedOlderBillDoubleReserve
import MixedCutRailDoubleMargin
import MixedExactFifthRail
import MixedCutRailMargin
import MixedResetPeelStrip
import MixedPeelUniformMerge
import MixedOldStripBudget
import MixedCutToPreDonorUniform
import MixedRawNewPrefixUniform
import MixedFirstPeelSplitUniform
import CalibratedD2Peel
import H452NextLateRawTail
import H452NextLateNearRawFunding
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
private theorem dTwoLaterDebitPrefixLength (j : Nat) (A : List Nat) :
    (debitPrefix j A).length=A.length := by
  induction A generalizing j with
  | nil => rfl
  | cons a A ih => simp only [debitPrefix,List.length_cons,ih]

section
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem bH452QuarterResetThroughPeel {n : Nat}
    (j m a p q f u ee : Nat) (U P Q : List Nat)
    (W : 3*m+76250530=136*4^(j+14)) (LU : U.length=j+365) (LP : P.length=j+12)
    (Real : (peelDonors p q U).reverse=P++(m-44*4^(j+14)-3)::Q)
    (PRaw : h452UniformDeposit 192 ee P)
    (QRaw : dTwoFloorDepositBudget (64*4^(j+13)-28) Q)
    (A0 : 2*a+3=64*4^U.length+2783241)
    (End : peelEnd p q U=(f,u+1)) (EL : ee≤67108864) (EM : 2≤ee) (F0 : 24≤f) (F : 46+ee≤2*f) (UP : 4≤u) (Ju : 17≤j)
    (PW : ∀ (i : Nat) (I : i<P.length), 11≤i → 256*4^i-1≤P[i])
    (QW : ∀ (r : Nat) (I : r<Q.length), r≤3 → 128*4^(j+13+r)-1≤Q[r])
    (H : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
         peelLeft [(.Z,1),(.W,1),(.O,1)] U,[(.O,0)]⟩) :
    let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
    ∃ (t : Nat) (cS : List Nat), n≤t ∧
      cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
        (Y++[48*4^(j+365)+2783241,64*4^(j+365)+1])).drop 2 ∧
      32*4^(j+14)+268435456+1≤(cS.drop (j+14)).head?.getD 0 ∧
      ClockBudget 32 cS ∧ h452UniformDeposit 32 ee (cS.take (j+15)) ∧ 35≤cS.head?.getD 0 ∧
      (∀ i : Nat, j-2≤i → i≤j+16 → 32*4^i+8589934595≤(cS.drop i).head?.getD 0) ∧
      (∀ w∈h452FirstPeelLayout u cS, w%2=1) ∧
      (∀ q : Nat, 1≤q → q<j → cS[q]?.getD 0=P[q-1]?.getD 0-(16*4^q-2)) ∧
      (∀ i : Nat, i<13 → P[j+i-1]?.getD 0-(16*4^(j+i)-2)≤cS[j+i]?.getD 0) ∧
      (∀ r : Nat, r<2 → Q[r]?.getD 0-32*4^(j+13+r)≤cS[j+13+r]?.getD 0) ∧
      cS.head?.getD 0=2*f-13 ∧
      MacroAt t ⟨.mBR,passWidthStack (h452FirstPeelLayout u cS) [(.W,1),(.O,1)],[(.O,0)]⟩ := by
  let X := debitPrefix 14 P
  let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
  let w := (m-44*4^(j+14)-3)-peelCharge 14 P.length
  let A := ((2*f+1)-2)::X
  let R := Y++clockSweep (16*4^U.length-2) [2*a+1,9]
  let bill := 48*4^(j+13)-76250534
  have BX : h452UniformDeposit 176 ee X :=
    h452UniformDebitPrefix 14 176 ee P (by decide) PRaw
  have BP : dTwoFloorDepositBudget 176 X := h452UniformToDeposit _ _ _ BX
  have BQ : dTwoFloorDepositBudget bill Y :=
    h452FirstPeelRightGuardFromRaw32 j P Q LP QRaw
  have SC : 64*4^P.length≤bill := by
    have N0 : 1191415≤(4:Nat)^(j+12) :=
      Nat.le_trans (by decide : 1191415≤(4:Nat)^12)
        (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega))
    have E : (4:Nat)^(j+13)=4^(j+12)*4 := by
      exact Nat.pow_succ 4 (j+12)
    change 64*4^P.length≤48*4^(j+13)-76250534
    rw [LP,E]
    exact (by omega : 64*4^(j+12)≤48*(4^(j+12)*4)-76250534)
  have Bv : ClockBudget (peelCharge 30 U.length) [2*a+1,9] := by
    rw [peelCharge_formula]
    change (2*a+1)%2=1 ∧ (30+2)*4^U.length-2+1≤2*a+1 ∧ 9%2=1
    omega
  have FI := bH452LaterBuriedResetSevenToFirstCut j m a p q f u U P Q W LU LP Real
    (dTwoFloorDepositBudgetMono (by decide : 48≤176) _ BP)
    (dTwoFloorDepositBudgetMono SC Y BQ) Bv End (by omega) H
  change A.length=j+13 ∧ R.length=354 ∧ 3*(w+1)+76250530=4^(j+14) ∧
    ClockBudget 4 (A++(4*4^A.length+1)::R) ∧ dTwoFloorDepositBudget 12 A ∧
    MacroAt (n+(1152*arcPow U+40-U.length))
      ⟨.mBR,(.O,2)::(.W,2*u+4)::[(.Z,0),(.W,0)],oddRelayFeed (A++w::R)⟩ at FI
  obtain ⟨LA,LR,Residue,V,_,Cut⟩ := FI
  have BA : h452UniformDeposit 44 ee A := by
    change ((2*f+1)-2)%2=1 ∧ 44+ee+1≤(2*f+1)-2 ∧ h452UniformDeposit 176 ee X
    exact ⟨by omega,by omega,BX⟩
  have LY : Y.length=352 := by
    have H := congrArg List.length Real
    simp only [List.length_reverse,peelDonors_length,List.length_append,List.length_cons,LU,LP] at H
    exact (dTwoLaterDebitPrefixLength _ _).trans (by omega)
  have RV : R=Y++[48*4^(j+365)+2783241,64*4^(j+365)+1] := by
    dsimp only [R]
    rw [h452FirstCutLastInherited _ _ A0,LU]
  have YB := h452OlderBillDoubleReserve j P Q LP QRaw
  have BA' : bill+67108864≤48*4^(j+13) := by
    dsimp only [bill]
    have K : (4:Nat)^13≤4^(j+13) := Nat.pow_le_pow_right (by decide) (by omega)
    have M : 76250534≤48*(4:Nat)^13 := by decide
    omega
  obtain ⟨RB,PV⟩ := h452FirstPeelRightTailBudget32 j (bill+67108864) Y LY BA' YB
  rw [←RV] at RB PV
  have CB := h452FirstPeelExactBill32 j w Residue
  have B : bill=4*(w-1)+(70156090+dTwoShortWithResidual 42 j*4^13) :=
    (Nat.eq_sub_of_add_eq CB).symm
  rw [B] at RB
  have Ahead : 47≤A.head?.getD 0 := by
    change 47≤(2*f+1)-2
    omega
  have T := dTwoFloorVirtualReserveSlack j w Residue
  have E : 4*(w-1)+(70156090+dTwoShortWithResidual 10 j*4^13)=16*4^(j+13)-76250534 :=
    Nat.eq_sub_of_add_eq T
  have EC : 6+4*peelCharge 14 P.length=16*4^(j+13)-2 := by
    rw [peelCharge_formula,LP,(Nat.pow_succ 4 (j+12))]
    have N0 : 1≤(4:Nat)^(j+12) := Nat.one_le_pow _ _ (by decide)
    omega
  have RForm : R=(debitPrefix (16*4^(j+13)-2) Q)++[48*4^(j+365)+2783241,64*4^(j+365)+1] := by
    rw [RV]
    unfold Y
    rw [EC]
  have QL : Q.length=352 := by
    have H := congrArg List.length Real
    simp only [List.length_reverse,peelDonors_length,List.length_append,List.length_cons,LU,LP] at H
    omega
  obtain ⟨t,L,Time,Anc,Lower,B32,New,Top,Odd,NewW,OldW,ReadNew,At⟩ :=
    bH452QuarterCutThroughPeel j u w ee A R Q _ QL RForm LA (by omega)
      Residue V BA EL EM (by omega) Ahead RB (by omega) PV Cut
  rw [E,RV] at Anc
  have AC := Anc
  unfold Y at AC
  rw [EC] at AC
  have NewA := h452QuarterPreCutNewWidth j f P LP Ju PW
  have Combined (i : Nat) (I : j-2≤i) (K : i≤j+16) :
      32*4^i+8589934595≤(L.drop i).head?.getD 0 := by
    rw [List.head?_drop]
    by_cases M : i≤j+12
    · exact Nat.le_trans (NewA i I M) (NewW i I M)
    · let r := i-(j+13)
      have R0 : r≤3 := by dsimp [r]; omega
      have E0 : i=j+13+r := by dsimp [r]; omega
      have I0 : r<Q.length := by omega
      have Q0 := QW r I0 R0
      by_cases Sm : r≤1
      · have P0 := OldW r Sm
        rw [List.getElem?_eq_getElem I0,Option.getD_some] at P0
        rw [E0]
        exact h452QuarterPreCutOldWidth j r _ _ Ju R0 Q0 P0
      · have O := h452CalibratedRailFromDeposit j Q L _ QL (by simp) AC r (by omega) (by omega)
        rw [E0,←List.head?_drop,O]
        have B : (32*4^(j+13)-76250534)*4^r-2≤32*4^(j+13+r) := by
          calc
            _ ≤ (32*4^(j+13))*4^r := by
              exact Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
            _ = _ := by rw [Nat.mul_assoc,←Nat.pow_add]
        exact h452QuarterPreCutOldWidth j r _ _ Ju R0 Q0 (Nat.sub_le_sub_left B _)
  refine ⟨t,L,by omega,Anc,Lower,B32,New,Top,Combined,Odd,h452QuarterNewRawRead j f P A L LP rfl ReadNew,
    h452ExposedNewFirstCutFromRaw j f P A L (by omega) LP rfl NewW,
    (by intro r I; exact OldW r (by omega)),?_,At⟩
  have Zero := ReadNew 0 (by omega)
  change L[0]?.getD 0=(((2*f+1)-2)-12) at Zero
  rw [←List.head?_eq_getElem?] at Zero
  omega

#print axioms bH452QuarterResetThroughPeel
end
end BB6.H452
