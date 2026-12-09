import H452QuarterSharpVector
import MixedBorrowedDouble
import MixedSharpRailMargin
import MixedCutNewPeelUniform
import H452QuarterFullNewVector
namespace BB6.H452
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
private theorem leafClockSweepZero (V : List Nat) : clockSweep 0 V=V := by
  induction V with
  | nil => rfl
  | cons c V ih => cases V <;> simp [clockSweep,ih]
private def laterBuriedFloor : List Nat := [0,3,3,1,0,1,2,0,0,0,3,0,2]

theorem bH452QuarterCutThroughPeel {n : Nat} (j p w ee : Nat) (A R : List Nat)
    (Q OldT : List Nat) (LQ : Q.length=352)
    (OldForm : R=(debitPrefix (16*4^(j+13)-2) Q)++OldT)
    (L : A.length=j+13) (LR : 5≤R.length)
    (E : 3*(w+1)+76250530=4^(j+14))
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (BA : h452UniformDeposit 44 ee A) (EL : ee≤67108864) (EM : 2≤ee)
    (Ju : 2≤j) (Ahead : 47≤A.head?.getD 0)
    (BR : ClockBudget (4*(w-1)+(70156090+dTwoShortWithResidual 42 j*4^13)+67108864) R)
    (UP : 2≤p)
    (Pivot : 16*4^(R.length+j+12)+1≤R.getLast?.getD 0)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*p+4)::[(.Z,0),(.W,0)],oddRelayFeed (A++w::R)⟩) :
    ∃ (t : Nat) (cS : List Nat), n≤t ∧
      cS.drop (j+15)=(clockSweep
        (4*(w-1)+(70156090+dTwoShortWithResidual 10 j*4^13)) R).drop 2 ∧
      32*4^(j+14)+268435456+1≤(cS.drop (j+14)).head?.getD 0 ∧
      ClockBudget 32 cS ∧ h452UniformDeposit 32 ee (cS.take (j+15)) ∧ 35≤cS.head?.getD 0 ∧
      (∀ w∈h452FirstPeelLayout p cS, w%2=1) ∧
      (∀ i : Nat, j-2≤i → i≤j+12 → A[i]?.getD 0-12*4^i≤cS[i]?.getD 0) ∧
      (∀ r : Nat, r≤1 → Q[r]?.getD 0-32*4^(j+13+r)≤cS[j+13+r]?.getD 0) ∧
      (∀ i : Nat, i<j → cS[i]?.getD 0=A[i]?.getD 0-12*4^i) ∧
      MacroAt t ⟨.mBR,passWidthStack (h452FirstPeelLayout p cS) [(.W,1),(.O,1)],[(.O,0)]⟩ := by
  let T : List (TokL × Nat) := [(.Z,0),(.W,0)]
  let g := dTwoShortWithResidual 42 j
  let f := dTwoFloorHighData j p A []
  have OW : w%2=1 := by
    have H := (dTwoLaterBuriedLeafResidue (j+12) w E).2
    omega
  have WC : w=(4^(j+14)-76250530)/3-1 := by omega
  have DG : agedTallDigits A.length w = (List.replicate j 1++laterBuriedFloor,1) := by
    rw [L,WC]
    exact dTwoLaterBuriedRepeatedDigit j
  have NF : R≠[] := by intro Z; simp [Z] at LR
  have HC := h452FloorHighUniformBook 42 ee j p A [] (by decide) (by omega) BA (by trivial)
  change f.2.2.length=j+0 ∧ h452UniformDeposit (dTwoShortWithResidual 42 (j+0)+2) ee f.2.1 ∧
    h452ShortUniformWrites 42 ee f.1 f.2.2 at HC
  simp only [Nat.add_zero] at HC
  obtain ⟨JP,HB,HD⟩ := HC
  have GG : 3≤g := by
    have H : ∀ i, 42≤dTwoShortWithResidual 42 i := by
      intro i
      induction i with
      | zero => decide
      | succ i ih => rw [dTwoShortWithResidual]; omega
    exact Nat.le_trans (by decide) (H j)
  obtain ⟨LF,w',R',DF,EF⟩ := dTwoFloorHighDataExact j 13 p w A R [] laterBuriedFloor T L (by rw [DG])
  change f.2.1.length=13 at LF
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,FF⟩ :=
    dTwoFloorThirteenRailsCoordinates g f.2.1 LF GG (h452UniformToDeposit _ _ _ HB)
  obtain ⟨w5,w9,w11,w15,w17,w19,w21,w25,w27,w29,w31,w35,w39,
    E5,E9,E11,E15,E17,E19,E21,E25,E27,E29,E31,E35,E39,FBudget⟩ :=
      h452FloorThirteenUniformRails g ee b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 (FF ▸ HB)
  let U := f.2.2.foldr (fun q U => (.Z,0)::(.W,2*q+4)::U) T
  have FL := dTwoFloorFixedDigitLeftExact f.1 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 U
  change dTwoFloorDigitLeft laterBuriedFloor (2*f.1+2)
    [2*b1+5,2*b2+5,2*b3+17,2*b4+65,2*b5+249,2*b6+981,2*b7+3913,2*b8+15645,2*b9+62565,2*b10+250245,2*b11+1000965,2*b12+4003857,2*b13+16015413] U = _ at FL
  have LF' := dTwoFloorDigitLeftIsLeaf 13 (2*f.1+2) w' f.2.1 R' U
  rw [DF,FF,FL] at LF'
  obtain ⟨z,S,Vleaf,Ls,Ns,Bs,Pz,Qz,Path,Data,At⟩ :=
    bTallAgedDescent (2*p+2) w A R T NF OW V (by simpa only [T,Nat.add_assoc] using H)
  have ST := (dTwoAgedLeafTailSweep A (2*p+2) w R T OW).1
  rw [Data,DG] at ST
  change agedLeafData A.length (2*p+2) w A R T =
     agedLeafData 13 (2*f.1+2) w' f.2.1 R' U at EF
  rw [←FF,←EF,Data] at LF'
  have EZ := congrArg Prod.fst LF'
  have EV := congrArg Prod.snd LF'
  simp only at EZ EV
  rw [EZ,EV,DG] at At
  cases S with
  | nil => simp at Ls; omega
  | cons s S =>
    cases S with
    | nil => simp at Ls; omega
    | cons h S =>
      have NS : S≠[] := by intro Z; simp [Z] at Ls; omega
      have L3 : 3≤S.length := by simp only [List.length_cons] at Ls; omega
      have BR2 : ClockBudget (4*(w-1)+(70156090+g*4^13)+ee) R :=
        clockBudgetMono (by dsimp only [g]; omega) _ BR
      obtain ⟨x,y,SX,SY,Last,TR⟩ := h452FloorSharpUniformRails w s h g ee R S NS ST.symm BR2
      have YL := h452TerminalBorrowedLowerDouble j w s h y R S NS ST.symm BR SY
      have P1 : 2*((s-3)/2)+3=s := by omega
      have P2 : 2*(h/2)+1=h := by omega
      have K := bTallTwoWordReentry (2*b13+1) ((s-3)/2) (h/2) _ (corePack S)
        (by simpa only [P1,P2,oddRelayFeed,corePack] using At)
      rw [P1,P2] at K
      have PF : h452UniformDeposit g ee
          [2*w39+3,2*w35+1,2*w31+1,2*w29+1,2*w27+1,2*w25+1,2*w21+1,
           2*w19+1,2*w17+1,2*w15+1,2*w11+1,2*w9+1,2*w5+1,2*x+1,2*y+1] := by
        exact (h452UniformDepositAppend g ee _ _).2 ⟨FBudget,Last⟩
      have BR' : ClockBudget (1122497440+dTwoShortWithResidual 42 f.2.2.length*4^15) S :=
        by simpa only [JP,g] using TR
      have SL : S.length+f.2.2.length+14=R.length+j+12 := by
        simp only [List.length_cons] at Ls
        omega
      have Piv : 16*4^(S.length+f.2.2.length+14)+1≤S.getLast?.getD 0 := by
        have G := dTwoFloorSweepLast (4*(w-1)) R
        rw [←ST] at G
        simp only [List.getLast?_cons_cons,List.getLast?_cons_of_ne_nil NS] at G
        rw [SL]
        cases W : R.getLast? with
        | none =>
          simp [W] at G
          exact (NS G).elim
        | some a =>
          simp only [W,Option.map_some] at G
          rw [G]
          have K : 16*4^(R.length+j+12)+1≤a := by simpa only [W,Option.getD_some] using Pivot
          change 16*4^(R.length+j+12)+1≤a+4*(w-1)*4^(R.length-1)
          omega
      have AP : 2≤(f.1::f.2.2).getLast?.getD 0 := by
        have H := dTwoFloorHighRetainsAnchor j p A []
        change (f.1::f.2.2).getLast?=some p at H
        simpa only [H,Option.getD_some] using UP
      have Early : ∃ (B : List Nat) (g v : Nat), 21≤g ∧ f.1::f.2.2=B++[g,v] := by
        cases AA : A with
        | nil => simp [AA] at L
        | cons a A' =>
          have P : 47≤a := by simpa [AA] using Ahead
          obtain ⟨B,g,G,E⟩ := h452HighShortPenultimate j p a A' (by omega) P
          refine ⟨B,g,p,G,?_⟩
          simpa only [f,AA] using E
      have PF' : h452UniformDeposit (dTwoShortWithResidual 42 f.2.2.length) ee
          [2*w39+3,2*w35+1,2*w31+1,2*w29+1,2*w27+1,2*w25+1,2*w21+1,2*w19+1,2*w17+1,2*w15+1,2*w11+1,2*w9+1,2*w5+1,2*x+1,2*y+1] :=
        by simpa only [JP,g] using PF
      have PK := bH452QuarterSharpThroughPeelVector ee x w5 w9 w11 w15 w17 w19 w21 w25 w27 w29 w31 w35 w39 f.1 y
        f.2.2 S L3 BR' (h452UniformToDeposit _ _ _ PF') (h452ShortUniformToDeposit _ _ _ _ HD) PF' HD Early AP Piv (by
          simpa only [P1,P2,oddRelayFeed,corePack,leafClockSweepZero,List.cons_append,List.nil_append,U,T,SX,SY,
            E5,E9,E11,E15,E17,E19,E21,E25,E27,E29,E31,E35,E39,Nat.add_assoc] using K)
      obtain ⟨t,cS,Lower,Anc,HLast,B32,New,Top,Odd,ShortVec,Final⟩ := PK
      have LA : (f.1::f.2.2).getLast?.getD 0=p := by
        have J := dTwoFloorHighRetainsAnchor j p A []
        change (f.1::f.2.2).getLast?=some p at J
        exact congrArg (fun o : Option Nat => o.getD 0) J
      have NR2 : R.drop 2≠[] := by
        intro Z
        have J := congrArg List.length Z
        simp only [List.length_drop,List.length_nil] at J
        omega
      have DD : (clockSweep (4*(w-1)) R).drop 2=S :=
        congrArg (List.drop 2) ST.symm
      have SS := dTwoFloorSweepDrop (4*(w-1)) 2 R NR2
      rw [DD] at SS
      rw [LA] at Odd Final
      have C' : cS.drop (j+15)=(clockSweep
          (4*(w-1)+(70156090+dTwoShortWithResidual 10 j*4^13)) R).drop 2 := by
        rw [←JP,Anc,SS,clockSweep_add,dTwoFloorSweepDrop _ 2 R NR2]
        have M : (4*(w-1))*4^2+(1122497440+dTwoShortWithResidual 10 f.2.2.length*4^15)=
            (4*(w-1)+(70156090+dTwoShortWithResidual 10 f.2.2.length*4^13))*4^2 := by
          simp only [Nat.add_mul,Nat.mul_assoc,
            show (4:Nat)^13*4^2=4^15 by decide,
            show (70156090:Nat)*4^2=1122497440 by decide]
        rw [M]
      rw [JP] at New HLast
      let Rshort : List Nat :=
        [2*w39+3,2*w35+1,2*w31+1,2*w29+1,2*w27+1,2*w25+1,2*w21+1,
         2*w19+1,2*w17+1,2*w15+1,2*w11+1,2*w9+1,2*w5+1,2*x+1,2*y+1]
          ++clockSweep 1122497440 S
      change cS=clockSweep 10 (agedShortChainResult f.1 f.2.2 Rshort).2.1 at ShortVec
      have RL0 : 0<(clockSweep 1122497440 S).length := by
        rw [clockSweep_length]; exact List.length_pos_iff.mpr NS
      have RSL : 15<Rshort.length := by
        simp only [Rshort,List.length_append,List.length_cons,List.length_nil]
        omega
      have ExactFixed := h452QuarterFixedRailDebit
        b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 w39 w35 w31 w29 w27 w25 w21 w19 w17 w15 w11 w9 w5
        E5 E9 E11 E15 E17 E19 E21 E25 E27 E29 E31 E35 E39
      have Fixed : ∀ k : Nat, k<13 → f.2.1[k]?.getD 0-2*4^k≤Rshort[k]?.getD 0 := by
        intro k K
        rw [FF]
        have I : k<([2*w39+3,2*w35+1,2*w31+1,2*w29+1,2*w27+1,2*w25+1,2*w21+1,
         2*w19+1,2*w17+1,2*w15+1,2*w11+1,2*w9+1,2*w5+1,2*x+1,2*y+1]:List Nat).length := by simp; omega
        simp only [Rshort,List.getElem?_append_left I]
        have X := ExactFixed k K
        have K0 : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 := by omega
        rcases K0 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact X
      have NewWide := h452QuarterPeelNewWindow j p A Rshort cS Ju (by omega) (by omega)
        (h452UniformMarginMono 44 ee 2 A EM BA) Fixed ShortVec
      have New13 := h452QuarterShortInheritedRead f.1 f.2.2 Rshort cS 13 (by omega) ShortVec
      have F13 : Rshort[13]'(by omega)=2*x+1 := rfl
      rw [JP,F13] at New13
      have New14 := h452QuarterShortInheritedRead f.1 f.2.2 Rshort cS 14 (by omega) ShortVec
      have F14 : Rshort[14]'(by omega)=2*y+1 := rfl
      rw [JP,F14] at New14
      have Bill' := dTwoFloorVirtualReserveSlack j w E
      have BILL : 4*(w-1)+(70156090+dTwoShortWithResidual 10 j*4^13)=16*4^(j+13)-76250534 :=
        Nat.eq_sub_of_add_eq Bill'
      have O0 := h452TerminalBorrowedExactFirst j w s h x R S Q OldT (by omega) NS ST.symm SX OldForm BILL
      have O1 := h452TerminalBorrowedExact j w s h y R S Q OldT (by omega) NS ST.symm SY OldForm BILL
      have Older : ∀ r : Nat, r≤1 → Q[r]?.getD 0-32*4^(j+13+r)≤cS[j+13+r]?.getD 0 := by
        intro r Hr
        have H : r=0 ∨ r=1 := by omega
        rcases H with rfl|rfl
        · rw [Nat.add_zero,New13,O0,List.getElem?_eq_getElem (by omega : 0<Q.length),Option.getD_some]
          exact Nat.sub_le_sub_left (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) _
        · rw [show j+13+1=j+14 by omega,New14,O1,List.getElem?_eq_getElem (by omega : 1<Q.length),Option.getD_some]
          exact Nat.sub_le_sub_left (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) _
      exact ⟨t,cS,by omega,C',by rw [HLast]; exact YL,B32,New,Top,Odd,NewWide,Older,(h452QuarterPeelAllNewExact j p A Rshort cS (by omega)
        (h452UniformMarginMono _ _ _ _ EM BA) (by intro Z; simp [Z] at RSL) ShortVec),Final⟩


#print axioms bH452QuarterCutThroughPeel
end BB6.H452
