import MixedCutStripMargin
import MixedOldStripBudget
import MixedCutToPreDonorUniform
import MixedRawNewPrefixUniform
import MixedFirstPeelSplitUniform
import CalibratedD2Peel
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
theorem h452OlderBillStripReserve (j : Nat) (P Q : List Nat) (LP : P.length=j+12)
    (B : dTwoFloorDepositBudget (64*4^(j+13)-28) Q) :
    dTwoFloorDepositBudget ((48*4^(j+13)-76250534)+33554432)
      (debitPrefix (6+4*peelCharge 14 P.length) Q) := by
  let c := 6+4*peelCharge 14 P.length
  have E : c+2=16*4^(j+13) := by
    have N : 1≤(4:Nat)^P.length := Nat.one_le_pow _ _ (by decide)
    dsimp only [c]
    rw [peelCharge_formula,←show P.length+1=j+13 by omega,Nat.pow_succ]
    omega
  have M : c%2=0 := by dsimp only [c]; omega
  have K : (48*4^(j+13)-28)+c+2=64*4^(j+13)-28 := by omega
  have U := h452DebitPrefixBudgetGeometric c (48*4^(j+13)-28) Q M (by rwa [K])
  apply dTwoFloorDepositBudgetMono _ _ U
  have L : (4:Nat)^13≤4^(j+13) := Nat.pow_le_pow_right (by decide) (by omega)
  have LP0 : 76250534≤48*(4:Nat)^13 := by decide
  omega

theorem bH452LaterBuriedResetSevenThroughFirstPeelStripMargin {n : Nat}
    (j m a p q f u : Nat) (U P Q : List Nat)
    (W : 3*m+76250530=136*4^(j+14)) (LU : U.length=j+365) (LP : P.length=j+12)
    (Real : (peelDonors p q U).reverse=P++(m-44*4^(j+14)-3)::Q)
    (PRaw : h452UniformDeposit 192 2 P)
    (QRaw : dTwoFloorDepositBudget (64*4^(j+13)-28) Q)
    (A0 : 2*a+3=64*4^U.length+2783241)
    (End : peelEnd p q U=(f,u+1)) (F : 24≤f) (UP : 4≤u) (Ju : 1≤j)
    (H : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
         peelLeft [(.Z,1),(.W,1),(.O,1)] U,[(.O,0)]⟩) :
    let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
    ∃ (t : Nat) (cS : List Nat), n≤t ∧
      cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
        (Y++[48*4^(j+365)+2783241,64*4^(j+365)+1])).drop 2 ∧
      32*4^(j+14)+134217728+1≤(cS.drop (j+14)).head?.getD 0 ∧
      ClockBudget 32 cS ∧ h452UniformDeposit 32 2 (cS.take (j+15)) ∧ 35≤cS.head?.getD 0 ∧
      (∀ w∈h452FirstPeelLayout u cS, w%2=1) ∧
      MacroAt t ⟨.mBR,passWidthStack (h452FirstPeelLayout u cS) [(.W,1),(.O,1)],[(.O,0)]⟩ := by
  let X := debitPrefix 14 P
  let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
  let w := (m-44*4^(j+14)-3)-peelCharge 14 P.length
  let A := ((2*f+1)-2)::X
  let R := Y++clockSweep (16*4^U.length-2) [2*a+1,9]
  let bill := 48*4^(j+13)-76250534
  have BX : h452UniformDeposit 176 2 X :=
    h452UniformDebitPrefix 14 176 2 P (by decide) PRaw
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
  have BA : h452UniformDeposit 44 2 A := by
    change ((2*f+1)-2)%2=1 ∧ 47≤(2*f+1)-2 ∧ h452UniformDeposit 176 2 X
    exact ⟨by omega,by omega,BX⟩
  have LY : Y.length=352 := by
    have H := congrArg List.length Real
    simp only [List.length_reverse,peelDonors_length,List.length_append,List.length_cons,LU,LP] at H
    exact (dTwoLaterDebitPrefixLength _ _).trans (by omega)
  have RV : R=Y++[48*4^(j+365)+2783241,64*4^(j+365)+1] := by
    dsimp only [R]
    rw [h452FirstCutLastInherited _ _ A0,LU]
  have YB := h452OlderBillStripReserve j P Q LP QRaw
  have BA' : bill+33554432≤48*4^(j+13) := by
    dsimp only [bill]
    have K : (4:Nat)^13≤4^(j+13) := Nat.pow_le_pow_right (by decide) (by omega)
    have M : 76250534≤48*(4:Nat)^13 := by decide
    omega
  obtain ⟨RB,PV⟩ := h452FirstPeelRightTailBudget32 j (bill+33554432) Y LY BA' YB
  rw [←RV] at RB PV
  have CB := h452FirstPeelExactBill32 j w Residue
  have B : bill=4*(w-1)+(70156090+dTwoShortWithResidual 42 j*4^13) :=
    (Nat.eq_sub_of_add_eq CB).symm
  rw [B] at RB
  have Ahead : 47≤A.head?.getD 0 := by
    change 47≤(2*f+1)-2
    omega
  obtain ⟨t,L,Time,Anc,Lower,B32,New,Top,Odd,At⟩ := bH452LaterBuriedCutThroughFirstPeelStripMargin j u w A R LA (by omega)
    Residue V BA Ju Ahead RB (by omega) PV Cut
  have T := dTwoFloorVirtualReserveSlack j w Residue
  have E : 4*(w-1)+(70156090+dTwoShortWithResidual 10 j*4^13)=16*4^(j+13)-76250534 :=
    Nat.eq_sub_of_add_eq T
  rw [E,RV] at Anc
  exact ⟨t,L,by omega,Anc,Lower,B32,New,Top,Odd,At⟩

theorem bH452LaterBuriedResetSevenToCalibratedPeelStrip {n : Nat}
    (j m a p q f u b0 b1 b2 b3 : Nat) (U P Q : List Nat)
    (W : 3*m+76250530=136*4^(j+14)) (LU : U.length=j+361) (LP : P.length=j+12)
    (Real : (peelDonors p q (b0::b1::b2::b3::U)).reverse=P++(m-44*4^(j+14)-3)::Q)
    (PRaw : h452UniformDeposit 192 2 P)
    (QRaw : dTwoFloorDepositBudget (64*4^(j+13)-28) Q)
    (A0 : 2*a+3=64*4^(b0::b1::b2::b3::U).length+2783241)
    (P0 : 2*p+3=61440*4^U.length-881249)
    (Q0 : 2*q+3=7168*4^U.length-34801)
    (B0 : 2*b0+3=2304*4^U.length-317)
    (B1 : 2*b1+3=64*4^U.length-25)
    (End : peelEnd p q (b0::b1::b2::b3::U)=(f,u+1)) (F : 24≤f) (UP : 4≤u) (Ju : 1≤j)
    (H : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
         peelLeft [(.Z,1),(.W,1),(.O,1)] (b0::b1::b2::b3::U),[(.O,0)]⟩) :
    let N := 4^(j+360)
    let C := 76250534*4^348
    ∃ (t : Nat) (cS : List Nat), n≤t ∧ cS.length=j+367 ∧
      ClockBudget (32*4^(j+14)+134217728) (cS.drop (j+14)) ∧
      ClockBudget 32 cS ∧ h452UniformDeposit 32 2 (cS.take (cS.length-1)) ∧ 35≤cS.head?.getD 0 ∧
      (h452FirstPeelLayout u cS).take 5 =
        [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
         233472*N+64*C-881249,25600*N+16*C-34801] ∧
      (∀ w∈h452FirstPeelLayout u cS, w%2=1) ∧
      MacroAt t ⟨.mBR,passWidthStack (h452FirstPeelLayout u cS)
        [(.W,1),(.O,1)],[(.O,0)]⟩ := by
  let U' := b0::b1::b2::b3::U
  have LU' : U'.length=j+365 := by simp only [U',List.length_cons,LU]
  obtain ⟨t,cS,Pos,Anc,Lower,B32,New,Top,Odd,At⟩ := bH452LaterBuriedResetSevenThroughFirstPeelStripMargin
    j m a p q f u U' P Q W LU' LP Real PRaw QRaw A0 End F UP Ju H
  obtain ⟨B,LB,YS⟩ := h452FirstCutOlderDepositSuffix j p q b0 b1 b2 b3
    (m-44*4^(j+14)-3) U P Q LU LP Real P0 Q0 B0 B1
  have Old := Anc
  rw [YS] at Anc
  have Head := h452FirstPeelFullHeadFromResetTail j u B cS LB Anc
  have Len : cS.length=j+367 := by
    have H := congrArg List.length Anc
    simp only [List.length_drop,clockSweep_length,List.length_append,LB,List.length_cons,List.length_nil] at H
    omega
  have H5 := congrArg (List.take 5) Head
  rw [List.take_take] at H5
  have LQ : Q.length=352 := by
    have H := congrArg List.length Real
    simp only [List.length_reverse,peelDonors_length,List.length_append,List.length_cons,LU,LP] at H
    omega
  have Extra := h452FirstPeelSplitUniform j P Q cS Ju LP LQ Len QRaw New Old
  have D := h452OldPeelStripTailBudget j P Q LP LQ Ju
  have E : ClockBudget (32*4^(j+15)+536870912) (cS.drop (j+15)) := by
    rw [Old]
    exact D QRaw
  let k := 32*4^(j+14)+134217728
  have Cut : ClockBudget k (cS.drop (j+14)) := by
    have X : cS.drop (j+15)=(cS.drop (j+14)).drop 1 := by rw [List.drop_drop]
    cases C : cS.drop (j+14) with
    | nil =>
      rw [C,List.drop_nil] at X
      rw [X] at E
      exact False.elim E
    | cons h R =>
      have NR : R≠[] := by
        intro Z
        rw [C,Z] at X
        rw [X] at E
        exact E
      have O : h%2=1 := by
        apply h452BudgetAllOdd 32 cS B32 h
        apply List.mem_of_mem_drop
        rw [C]
        simp
      have H : k+1≤h := by simpa only [C,List.head?_cons,Option.getD_some,k] using Lower
      have N : ClockBudget (4*k) R := by
        have K : 4*k=32*4^(j+15)+536870912 := by
          have J : (4:Nat)^(j+15)=4*4^(j+14) :=
            (Nat.pow_succ 4 (j+14)).trans (Nat.mul_comm _ _)
          have D : (4:Nat)*134217728=536870912 := by decide
          dsimp only [k]
          rw [Nat.mul_add,D,J,show (4:Nat)*(32*4^(j+14))=32*(4*4^(j+14)) by ac_rfl]
        have Dq : cS.drop (j+15)=R := by simpa only [C,List.drop_succ_cons,List.drop_zero] using X
        have V : ClockBudget (32*4^(j+15)+536870912) R :=
          Eq.mp (congrArg (fun A => ClockBudget (32*4^(j+15)+536870912) A) Dq) E
        exact Eq.mpr (congrArg (fun b => ClockBudget b R) K) V
      cases R with
      | nil => exact False.elim (NR rfl)
      | cons h' R => exact ⟨O,H,N⟩
  exact ⟨t,cS,Pos,Len,Cut,B32,Extra,Top,H5,Odd,At⟩

#print axioms bH452LaterBuriedResetSevenToCalibratedPeelStrip
end
end BB6.H452
