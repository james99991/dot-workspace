import ShallowD2CapsBase
namespace BB6.H452
set_option exponentiation.threshold 4096
private theorem dTwoLaterDebitPrefixLength (j : Nat) (A : List Nat) :
    (debitPrefix j A).length=A.length := by
  induction A generalizing j with
  | nil => rfl
  | cons a A ih => simp only [debitPrefix,List.length_cons,ih]

section
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
/-- Reset seven through the first peel under bounds on its two raw
deposited packets. The old terminal rail supplies the pivot exactly,
rather than requiring another independent entrance guard. -/
theorem bH452LaterBuriedResetSevenThroughFirstPeelReserve32 {n : Nat}
    (j m a p q f u : Nat) (U P Q : List Nat)
    (W : 3*m+76250530=136*4^(j+14)) (LU : U.length=j+365) (LP : P.length=j+12)
    (Real : (peelDonors p q U).reverse=P++(m-44*4^(j+14)-3)::Q)
    (PRaw : dTwoFloorDepositBudget 192 P)
    (QRaw : dTwoFloorDepositBudget (64*4^(j+13)-28) Q)
    (A0 : 2*a+3=64*4^U.length+2783241)
    (End : peelEnd p q U=(f,u+1)) (F : 24≤f) (UP : 4≤u) (Ju : 1≤j)
    (H : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
         peelLeft [(.Z,1),(.W,1),(.O,1)] U,[(.O,0)]⟩) :
    let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
    ∃ (t : Nat) (cS : List Nat), n≤t ∧
      cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
        (Y++[48*4^(j+365)+2783241,64*4^(j+365)+1])).drop 2 ∧
      ClockBudget 32 cS ∧ 35≤cS.head?.getD 0 ∧
      (∀ w∈h452FirstPeelLayout u cS, w%2=1) ∧
      MacroAt t ⟨.mBR,passWidthStack (h452FirstPeelLayout u cS) [(.W,1),(.O,1)],[(.O,0)]⟩ := by
  let X := debitPrefix 14 P
  let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
  let w := (m-44*4^(j+14)-3)-peelCharge 14 P.length
  let A := ((2*f+1)-2)::X
  let R := Y++clockSweep (16*4^U.length-2) [2*a+1,9]
  let bill := 48*4^(j+13)-76250534
  have BP : dTwoFloorDepositBudget 176 X :=
    h452DebitPrefixBudgetGeometric 14 176 P (by decide) PRaw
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
  have BA : dTwoFloorDepositBudget 44 A := by
    change ((2*f+1)-2)%2=1 ∧ 45≤(2*f+1)-2 ∧ dTwoFloorDepositBudget 176 X
    exact ⟨by omega,by omega,BP⟩
  have LY : Y.length=352 := by
    have H := congrArg List.length Real
    simp only [List.length_reverse,peelDonors_length,List.length_append,List.length_cons,LU,LP] at H
    exact (dTwoLaterDebitPrefixLength _ _).trans (by omega)
  have RV : R=Y++[48*4^(j+365)+2783241,64*4^(j+365)+1] := by
    dsimp only [R]
    rw [h452FirstCutLastInherited _ _ A0,LU]
  obtain ⟨RB,PV⟩ := h452FirstPeelRightTailBudget32 j bill Y LY (Nat.sub_le _ _) BQ
  rw [←RV] at RB PV
  have CB := h452FirstPeelExactBill32 j w Residue
  have B : bill=4*(w-1)+(70156090+dTwoShortWithResidual 42 j*4^13) :=
    (Nat.eq_sub_of_add_eq CB).symm
  rw [B] at RB
  have Ahead : 47≤A.head?.getD 0 := by
    change 47≤(2*f+1)-2
    omega
  obtain ⟨t,L,Time,Anc,B32,Top,Odd,At⟩ := bH452LaterBuriedCutThroughFirstPeelReserve32 j u w A R LA (by omega)
    Residue V BA Ju Ahead RB (by omega) PV Cut
  have T := dTwoFloorVirtualReserveSlack j w Residue
  have E : 4*(w-1)+(70156090+dTwoShortWithResidual 10 j*4^13)=16*4^(j+13)-76250534 :=
    Nat.eq_sub_of_add_eq T
  rw [E,RV] at Anc
  exact ⟨t,L,by omega,Anc,B32,Top,Odd,At⟩

#print axioms bH452LaterBuriedResetSevenThroughFirstPeelReserve32
end
end BB6.H452
