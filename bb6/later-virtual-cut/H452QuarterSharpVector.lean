import H452QuarterPeelWindow
import MixedFixedPeelUniform
import MixedBorrowedStrip
import MixedShortLargeMargin
namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem bH452QuarterSharpThroughPeelVector {n : Nat} (ee w1 w5 w9 w11 w15 w17 w19 w21 w25 w27 w29 w31 w35 w39 w41 p : Nat)
    (ps R : List Nat) (L : 3≤R.length)
    (B : ClockBudget (1122497440+dTwoShortWithResidual 42 ps.length*4^15) R)
    (D : dTwoFloorDepositBudget (dTwoShortWithResidual 42 ps.length) [2*w39+3,2*w35+1,2*w31+1,2*w29+1,2*w27+1,2*w25+1,2*w21+1,2*w19+1,2*w17+1,2*w15+1,2*w11+1,2*w9+1,2*w5+1,2*w1+1,2*p+1])
    (DS : dTwoShortDepositsWithResidual 42 w41 ps)
    (DU : h452UniformDeposit (dTwoShortWithResidual 42 ps.length) ee
       [2*w39+3,2*w35+1,2*w31+1,2*w29+1,2*w27+1,2*w25+1,2*w21+1,2*w19+1,2*w17+1,2*w15+1,2*w11+1,2*w9+1,2*w5+1,2*w1+1,2*p+1])
    (WU : h452ShortUniformWrites 42 ee w41 ps)
    (Early : ∃ (A : List Nat) (g v : Nat), 21≤g ∧ w41::ps=A++[g,v])
    (U : 2≤(w41::ps).getLast?.getD 0)
    (Pivot : 16*4^(R.length+ps.length+14)+1≤R.getLast?.getD 0)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*w1+70156091)::(.O,1)::(.W,1)::(.O,1)::(.W,2*w5+17539021)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*w9+4384755)::(.O,1)::(.W,2*w11+1096190)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*w15+274047)::(.O,1)::(.W,2*w17+68513)::(.O,1)::(.W,2*w19+17129)::(.O,1)::(.W,2*w21+4283)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*w25+1070)::(.Z,0)::(.W,2*w27+269)::(.O,1)::(.W,2*w29+68)::(.Z,0)::(.W,2*w31+18)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*w35+4)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*w39+3)::(.O,1)::(.W,2*w41+4)::(ps.foldr (fun q U => (.Z,0)::(.W,2*q+4)::U) [(.Z,0),(.W,0)]),oddRelayFeed ([2*p+280624361]++clockSweep 0 R)⟩) :
    ∃ (t : Nat) (cS : List Nat), n≤t ∧
      cS.drop (ps.length+15)=clockSweep (1122497440+dTwoShortWithResidual 10 ps.length*4^15) R ∧
      (cS.drop (ps.length+14)).head?.getD 0=(2*p+1)-dTwoShortWithResidual 10 ps.length*4^14 ∧
      ClockBudget 32 cS ∧ h452UniformDeposit 32 ee (cS.take (ps.length+15)) ∧ 35≤cS.head?.getD 0 ∧
      (∀ w∈h452FirstPeelLayout ((w41::ps).getLast?.getD 0) cS, w%2=1) ∧
      cS=clockSweep 10 (agedShortChainResult w41 ps ([2*w39+3,2*w35+1,2*w31+1,2*w29+1,2*w27+1,2*w25+1,2*w21+1,2*w19+1,2*w17+1,2*w15+1,2*w11+1,2*w9+1,2*w5+1,2*w1+1,2*p+1]++clockSweep 1122497440 R)).2.1 ∧
      MacroAt t ⟨.mBR,passWidthStack (h452FirstPeelLayout ((w41::ps).getLast?.getD 0) cS) [(.W,1),(.O,1)],[(.O,0)]⟩ := by
  let P : List Nat := [2*w39+3,2*w35+1,2*w31+1,2*w29+1,2*w27+1,2*w25+1,2*w21+1,2*w19+1,2*w17+1,2*w15+1,2*w11+1,2*w9+1,2*w5+1,2*w1+1,2*p+1]
  let Q := P++clockSweep 1122497440 R
  let G := dTwoShortWithResidual 42 ps.length
  have E : P.length=15 := rfl
  have NR : R≠[] := by intro Z; simp [Z] at L
  have K : ClockBudget G Q := (dTwoFloorCoreBudgetPullback 1122497440 G P R NR (by decide)).2
    ⟨D, by simpa only [E,G] using B⟩
  have KL : 2≤Q.length := by simp only [Q,List.length_append,E]; omega
  have BF : ClockBudget 1122497440 R := clockBudgetMono (by omega) _ B
  have HF := bBuriedFloorSharpThroughShort w1 w5 w9 w11 w15 w17 w19 w21 w25 w27 w29 w31 w35 w39 w41 p (ps.foldr (fun q U => (.Z,0)::(.W,2*q+4)::U) [(.Z,0),(.W,0)]) R NR BF H
  let f := agedShortChainResult w41 ps Q
  obtain ⟨c,S,EQ,B32,LL,At⟩ := bAgedShortChainThroughTerminalReserve 42 w41 ps Q
    (by decide) KL K DS (by simpa only [agedShortChainLeft,Q,P] using HF)
  change clockSweep 10 f.2.1=c::S at EQ
  have Tail := dTwoFloorTerminalOldTail w41 ps P R NR E
  change (clockSweep 10 f.2.1).drop (ps.length+15)=_ at Tail
  rw [EQ] at Tail
  have NT : (c::S).drop (ps.length+15)≠[] := by
    rw [Tail]
    intro Z
    have H := clockSweep_length (1122497440+dTwoShortWithResidual 10 ps.length*4^15) R
    rw [Z] at H
    exact NR (List.length_eq_zero_iff.mp H.symm)
  have BT : ClockBudget 2 ((c::S).drop (ps.length+15)) :=
    clockBudgetMono (by decide : 2≤32) _ (dTwoFloorBudgetDrop 32 _ _ NT B32)
  obtain ⟨x,y,z,T,Rev⟩ := dTwoFloorTerminalReverse (c::S) R (ps.length+15) _
    L (by omega) Tail BT
  have TL := congrArg List.length Rev
  simp only [List.length_reverse,List.length_cons] at TL
  have XL : T.length+2=R.length+ps.length+14 := by
    change (c::S).length=Q.length+ps.length at LL
    simp only [Q,E,List.length_append,clockSweep_length,List.length_cons] at LL
    omega
  have XP : peelNeed (T.length+2)≤2*x :=
    dTwoFloorPivotFromSuffix _ R T _ _ x y z NR Tail Rev (by rwa [XL])
  have U' : 2≤f.1 := by
    have Z := dTwoFloorShortRetainsAnchor w41 ps Q
    change some f.1=(w41::ps).getLast? at Z
    rw [←Z] at U
    exact U
  have Res := bH452TerminalThroughFirstPeel f.1 c x y z S T (clockBudgetMono (by decide : 16≤32) _ B32) Rev XP U' At
  have E' : (w41::ps).getLast?.getD 0=f.1 := by
    have Z := dTwoFloorShortRetainsAnchor w41 ps Q
    change some f.1=(w41::ps).getLast? at Z
    exact congrArg (fun o : Option Nat => o.getD 0) Z.symm
  obtain ⟨At',Odd⟩ := Res
  rw [←E'] at At' Odd
  obtain ⟨A,g,v,G,PEN⟩ := Early
  have PTop := h452ShortPenultimateAfterTen A g v w41 ps Q PEN (by
    intro NQ
    rw [NQ] at KL
    simp at KL) G
  change 35≤(clockSweep 10 f.2.1).head?.getD 0 at PTop
  rw [EQ] at PTop
  have NN : clockSweep 1122497440 R≠[] := by
    intro N0
    have L0 := clockSweep_length 1122497440 R
    rw [N0,List.length_nil] at L0
    exact NR (List.length_eq_zero_iff.mp L0.symm)
  have UF := h452CalibratedPeelPrefixMargin ee w41 ps P (clockSweep 1122497440 R) (c::S) NN DU WU EQ.symm
  rw [E] at UF
  have SP : Q=(P.take 14)++(2*p+1)::clockSweep 1122497440 R := by rfl
  have C' : c::S=clockSweep 10 (agedShortChainResult w41 ps
      ((P.take 14)++(2*p+1)::clockSweep 1122497440 R)).2.1 :=
    EQ.symm.trans (congrArg (fun V => clockSweep 10 (agedShortChainResult w41 ps V).2.1) SP)
  have Pull := h452TerminalRetainsBorrowed w41 (2*p+1) ps (P.take 14) (clockSweep 1122497440 R) (c::S) C'
  have L14 : (P.take 14).length=14 := by simp only [List.length_take,E]; decide
  rw [L14] at Pull
  have HLast : ((c::S).drop (ps.length+14)).head?.getD 0=(2*p+1)-dTwoShortWithResidual 10 ps.length*4^14 := by
    rw [Pull]
    have K (s k : Nat) (A : List Nat) (N : A≠[]) :
        (clockSweep k (s::A)).head?.getD 0=s-k := by
      cases A with
      | nil => exact (N rfl).elim
      | cons h T => rfl
    exact K _ _ _ NN
  exact ⟨_,c::S,by omega,Tail,HLast,B32,UF,PTop,Odd,EQ.symm,At'⟩


#print axioms bH452QuarterSharpThroughPeelVector
end BB6.H452
