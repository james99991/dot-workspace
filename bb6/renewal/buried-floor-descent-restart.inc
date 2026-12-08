section
theorem dTwoFloorVirtualRightReserveSpare (j w : Nat) (A R : List Nat)
    (L : A.length=j+13) (N : R≠[])
    (E : 3*(w+1)+76250530=4^(j+14))
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R)) :
    ClockBudget (4*(w-1)+(70156090+dTwoShortWithResidual 10 j*4^13)+2) R := by
  have Q : (4*4^A.length+1)::R≠[] := by simp
  have C := ((dTwoFloorBudgetPrefix 4 A _ Q).1 V).2
  have K : ClockBudget (16*4^(j+13)) R := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h U =>
      have F := C.2.2
      simpa only [L,show 4*(4*4^(j+13))=16*4^(j+13) by omega] using F
  have S := dTwoFloorVirtualReserveSlack j w E
  exact clockBudgetMono (by omega) _ K

#print axioms dTwoFloorVirtualRightReserveSpare
end
section
/-- From the late buried-depletion cut through W2 and W1 to the first ordinary peel after redistribution. The input
guarantees a virtual core box and one 12-unit reserve on the older
prefix; no separate right-tail or intermediate guard is assumed. This does not claim that all blank runs reach such cuts. -/
theorem bH452LaterBuriedCutThroughRestart {n : Nat} (j p w : Nat) (A R : List Nat)
    (L : A.length=j+13) (LR : 5≤R.length)
    (E : 3*(w+1)+76250530=4^(j+14))
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (BA : dTwoFloorDepositBudget 12 A)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*p+4)::[(.Z,0),(.W,0)],oddRelayFeed (A++w::R)⟩) :
    ∃ (t x y z u : Nat) (S : List Nat), n≤t ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*y+1)::(.O,0)::(.W,2*z)::
        (.Z,1)::passWidthStack (S++[2*u+1]) [(.W,1),(.O,1)],
        [(.O,0),(.Z,0),(.O,0),(.W,2*x+1),(.O,1),(.W,9)]⟩ := by
  let T : List (TokL × Nat) := [(.Z,0),(.W,0)]
  let g := dTwoShortWithResidual 10 j
  let f := dTwoFloorHighData j p A []
  have OW : w%2=1 := by
    have H := (dTwoLaterBuriedLeafResidue (j+12) w E).2
    omega
  have WC : w=(4^(j+14)-76250530)/3-1 := by omega
  have DG : agedTallDigits A.length w = (List.replicate j 1++laterBuriedFloor,1) := by
    rw [L,WC]
    exact dTwoLaterBuriedRepeatedDigit j
  have NF : R≠[] := by intro Z; simp [Z] at LR
  have BR := dTwoFloorVirtualRightReserve j w A R L NF E V
  have BS := dTwoFloorVirtualRightReserveSpare j w A R L NF E V
  have HC := dTwoFloorHighBook 10 j p A [] (by decide) (by omega) BA (by trivial)
  change f.2.2.length=j+0 ∧ dTwoFloorDepositBudget (dTwoShortWithResidual 10 (j+0)+2) f.2.1 ∧
    dTwoShortDepositsWithResidual 10 f.1 f.2.2 at HC
  simp only [Nat.add_zero] at HC
  obtain ⟨JP,HB,HD⟩ := HC
  have GG : 3≤g := by
    have H : ∀ i, 10≤dTwoShortWithResidual 10 i := by
      intro i
      induction i with
      | zero => decide
      | succ i ih => rw [dTwoShortWithResidual]; omega
    exact Nat.le_trans (by decide) (H j)
  obtain ⟨LF,w',R',DF,EF⟩ := dTwoFloorHighDataExact j 13 p w A R [] laterBuriedFloor T L (by rw [DG])
  change f.2.1.length=13 at LF
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,FF⟩ :=
    dTwoFloorThirteenRailsCoordinates g f.2.1 LF GG HB
  obtain ⟨w5,w9,w11,w15,w17,w19,w21,w25,w27,w29,w31,w35,w39,
    E5,E9,E11,E15,E17,E19,E21,E25,E27,E29,E31,E35,E39,FBudget⟩ :=
      dTwoFloorThirteenRailsSuffice g b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 (FF ▸ HB)
  let U := f.2.2.foldr (fun q U => (.Z,0)::(.W,2*q+4)::U) T
  have FL := dTwoFloorFixedDigitLeftExact f.1 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 U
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
      have BT := dTwoFloorTerminalOldTailSpare w s h g R S NS ST.symm BS
      obtain ⟨x,y,SX,SY,Last,TR⟩ := dTwoFloorSharpRails w s h g R S NS ST.symm BR
      have P1 : 2*((s-3)/2)+3=s := by omega
      have P2 : 2*(h/2)+1=h := by omega
      have K := bTallTwoWordReentry (2*b13+1) ((s-3)/2) (h/2) _ (corePack S)
        (by simpa only [P1,P2,oddRelayFeed,corePack] using At)
      rw [P1,P2] at K
      have PF : dTwoFloorDepositBudget g
          [2*w39+3,2*w35+1,2*w31+1,2*w29+1,2*w27+1,2*w25+1,2*w21+1,
           2*w19+1,2*w17+1,2*w15+1,2*w11+1,2*w9+1,2*w5+1,2*x+1,2*y+1] := by
        exact (dTwoFloorDepositAppend g _ _).2 ⟨FBudget,Last⟩
      have BR' : ClockBudget (1122497440+dTwoShortWithResidual 10 f.2.2.length*4^15) S :=
        by simpa only [JP,g] using TR
      have PK := bBuriedFloorSharpThroughRestart x w5 w9 w11 w15 w17 w19 w21 w25 w27 w29 w31 w35 w39 f.1 y
        f.2.2 S L3 BR' (by simpa only [JP,g] using BT) (by simpa only [JP,g] using PF) HD (by
          simpa only [P1,P2,oddRelayFeed,corePack,leafClockSweepZero,List.cons_append,List.nil_append,U,T,SX,SY,
            E5,E9,E11,E15,E17,E19,E21,E25,E27,E29,E31,E35,E39,Nat.add_assoc] using K)
      obtain ⟨t,x,y,z,u,S,Lower,Final⟩ := PK
      exact ⟨t,x,y,z,u,S,by omega,Final⟩

#print axioms bH452LaterBuriedCutThroughRestart
end
