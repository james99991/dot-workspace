section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
/-- Exact guarded left input of the fixed mixed band. -/
def h452PostBandMixedLeft (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat) (T : List (TokL × Nat)) : List (TokL × Nat) :=
  (.O,2)::(.W,0)::(.Z,0)::(.W,2*l3+76250533)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*l7+19062633)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*l11+4765658)::(.Z,0)::(.W,2*l13+1191416)::(.Z,0)::(.W,2*l15+297855)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*l19+74463)::(.O,1)::(.W,2*l21+18617)::(.O,1)::(.W,2*l23+4655)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*l27+1163)::(.O,1)::(.W,2*l29+292)::(.Z,0)::(.W,2*l31+74)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*l35+18)::(.Z,0)::(.W,2*l37+6)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*l41+1)::(.O,1)::(.W,0)::T

theorem dTwoPostPeelFixedLedgerShape {a f : Nat} {T U : List (TokL × Nat)}
    (H : H452LeftLedger 4 a T [2,3,1,3,1,0,2,0,0,2,1,1,2,2] f U) :
    ∃ (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat),
      postPeelO2Left ((f-3)/2) [] U = h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T) := by
  cases H with
  | cons b0 B0 A0 =>
    cases A0 with
    | cons b1 B1 A1 =>
      cases A1 with
      | cons b2 B2 A2 =>
        cases A2 with
        | cons b3 B3 A3 =>
          cases A3 with
          | cons b4 B4 A4 =>
            cases A4 with
            | cons b5 B5 A5 =>
              cases A5 with
              | cons b6 B6 A6 =>
                cases A6 with
                | cons b7 B7 A7 =>
                  cases A7 with
                  | cons b8 B8 A8 =>
                    cases A8 with
                    | cons b9 B9 A9 =>
                      cases A9 with
                      | cons b10 B10 A10 =>
                        cases A10 with
                        | cons b11 B11 A11 =>
                          cases A11 with
                          | cons b12 B12 A12 =>
                            cases A12 with
                            | cons b13 B13 A13 =>
                              cases A13
                              simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at B0 B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13
                              have E3 : 2*(((2*b13+3-2)-76250533)/2)+76250533=((2*b13+3-2)) := by omega
                              have E7 : 2*(((2*b12+3-2)-19062633)/2)+19062633=((2*b12+3-2)) := by omega
                              have E11 : 2*(((2*b11+3-1)-4765658)/2)+4765658=((2*b11+3-1)) := by omega
                              have E13 : 2*(((2*b10+3-1)+2-1191416)/2)+1191416=((2*b10+3-1)+2) := by omega
                              have E15 : 2*(((2*b9+3-2)+2-297855)/2)+297855=((2*b9+3-2)+2) := by omega
                              have E19 : 2*(((2*b8+3-0)-74463)/2)+74463=((2*b8+3-0)) := by omega
                              have E21 : 2*(((2*b7+3-0)+2-18617)/2)+18617=((2*b7+3-0)+2) := by omega
                              have E23 : 2*(((2*b6+3-2)+2-4655)/2)+4655=((2*b6+3-2)+2) := by omega
                              have E27 : 2*(((2*b5+3-0)-1163)/2)+1163=((2*b5+3-0)) := by omega
                              have E29 : 2*(((2*b4+3-1)+2-292)/2)+292=((2*b4+3-1)+2) := by omega
                              have E31 : 2*(((2*b3+3-3)+2-74)/2)+74=((2*b3+3-3)+2) := by omega
                              have E35 : 2*(((2*b2+3-1)-18)/2)+18=((2*b2+3-1)) := by omega
                              have E37 : 2*(((2*b1+3-3)+2-6)/2)+6=((2*b1+3-3)+2) := by omega
                              have E41 : 2*(((2*b0+3-2)-1)/2)+1=((2*b0+3-2)) := by omega
                              have W : 2*((2*b13+3-2-3)/2)+3=2*b13+3-2 := by omega
                              refine ⟨(((2*b13+3-2)-76250533)/2),(((2*b12+3-2)-19062633)/2),(((2*b11+3-1)-4765658)/2),(((2*b10+3-1)+2-1191416)/2),(((2*b9+3-2)+2-297855)/2),(((2*b8+3-0)-74463)/2),(((2*b7+3-0)+2-18617)/2),(((2*b6+3-2)+2-4655)/2),(((2*b5+3-0)-1163)/2),(((2*b4+3-1)+2-292)/2),(((2*b3+3-3)+2-74)/2),(((2*b2+3-1)-18)/2),(((2*b1+3-3)+2-6)/2),(((2*b0+3-2)-1)/2),?_⟩
                              simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,tallChildSuffix,W,E3,E7,E11,E13,E15,E19,E21,E23,E27,E29,E31,E35,E37,E41]

#print axioms dTwoPostPeelFixedLedgerShape
end

section
theorem H452LeftLedger.split {s a b T U P Q}
    (H : H452LeftLedger s a T (P++Q) b U) :
    ∃ c V, H452LeftLedger s a T P c V ∧
      H452LeftLedger (P.foldl (fun j k => 4*(j-k)) s) c V Q b U := by
  induction P generalizing s a T with
  | nil => exact ⟨a,T,.nil _ _ _,H⟩
  | cons p P ih =>
    cases H with
    | cons x B R =>
      obtain ⟨c,V,Z,W⟩ := ih R
      exact ⟨c,V,.cons x B Z,W⟩

private theorem h452LeadingThreeSlope (j : Nat) :
    (List.replicate j 3).foldl (fun j k => 4*(j-k)) 4=4 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simpa only [List.replicate_succ,List.foldl_cons,show 4*(4-3)=4 by decide] using ih

private def h452PostBandFixedDigits : List Nat := [2,3,1,3,1,0,2,0,0,2,1,1,2,2]

private theorem h452PostBandDigitsSplit (j : Nat) :
    let D := List.replicate j 3++dTwoPostPeelFloor
    D.take (j+14)=List.replicate j 3++h452PostBandFixedDigits ∧
    D.drop (j+14)=List.replicate 352 0 ∧
    (D.take (j+14)).foldl (fun j k => 4*(j-k)) 4=305002136 := by
  let P := List.replicate j 3++h452PostBandFixedDigits
  have E : List.replicate j 3++dTwoPostPeelFloor=P++List.replicate 352 0 := by
    simp only [P,dTwoPostPeelFloor,h452PostBandFixedDigits,List.append_assoc]
  have L : P.length=j+14 := by simp [P,h452PostBandFixedDigits]
  have F : P.foldl (fun j k => 4*(j-k)) 4=305002136 := by
    dsimp only [P]
    rw [List.foldl_append,h452LeadingThreeSlope]
    decide +kernel
  dsimp only
  rw [E,←L,List.take_left,List.drop_left]
  exact ⟨rfl,rfl,F⟩

private theorem h452PostBandZeroLast (v c : Nat) (U : List Nat) :
    (v::dTwoPostPeelSlots (U++[c+2])).getLast?.getD 0=(c-3)/2 := by
  unfold dTwoPostPeelSlots
  rw [List.map_append]
  change ((v::U.map (fun x => (x-5)/2))++[(c+2-5)/2]).getLast?.getD 0=_
  rw [List.getLast?_concat]
  have E : c+2-5=c-3 := by omega
  rw [E]
  rfl

theorem h452PostBandHeadBudget (p : Nat) (R : List Nat) (N : R≠[])
    (B : ClockBudget 305002134 (p::R)) :
    p%2=1 ∧ 305002135≤p ∧ ClockBudget 1220008536 R := by
  cases R with
  | nil => exact (N rfl).elim
  | cons r R => exact B

#print axioms H452LeftLedger.split
#print axioms h452PostBandHeadBudget
end

section
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

end
section
set_option maxHeartbeats 600000
private theorem h452CorePackAppend (A R : List Nat) :
    corePack (A++R)=corePack A++corePack R := by
  induction A with
  | nil => rfl
  | cons c A ih => simp only [List.cons_append,corePack,ih]

theorem bH452MixedShortPrefix {n : Nat} (a p u spent after k : Nat) (P Q R : List Nat)
    (T : List (TokL × Nat))
    (NR : R≠[])
    (B : ClockBudget 2 ((p::P)++clockSweep spent R))
    (E : dTwoFloorDepositSweep 2 (p::P)=u::Q)
    (A : spent+2*4^(p::P).length=after) (K : P.length=k)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,a)::T,
      (.O,0)::(.Z,0)::(.O,0)::(.W,p)::(corePack P++corePack (clockSweep spent R))⟩) :
    MacroAt (n+shortCount (R.length+k))
      ⟨.mBR,(.O,1)::(.W,a+1)::T,(.W,u+1)::(corePack Q++corePack (clockSweep after R))⟩ := by
  have B' : ClockBudget 2 (p::(P++clockSweep spent R)) := B
  have H' : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,a)::T,
      oddRelayFeed (p::(P++clockSweep spent R))⟩ := by
    simpa only [oddRelayFeed,h452CorePackAppend] using H
  have C := bBuriedFloorShortCore a p (P++clockSweep spent R) T B' H'
  have NR' : clockSweep spent R≠[] := by
    intro Z
    have L := clockSweep_length spent R
    rw [Z] at L
    exact NR (List.length_eq_zero_iff.mp L.symm)
  have D : clockSweep 2 (p::(P++clockSweep spent R))=(u::Q)++clockSweep after R := by
    rw [←List.cons_append,dTwoFloorSweepPrefix _ _ _ NR',E,clockSweep_add,A]
  have L : (P++clockSweep spent R).length=R.length+k := by
    rw [List.length_append,clockSweep_length,K,Nat.add_comm]
  rw [D,L] at C
  simpa only [List.cons_append,dTwoBuriedCoreOutput,h452CorePackAppend] using C

theorem bH452MixedTallPrefix {n : Nat} (a p u spent after k : Nat) (P Q R : List Nat)
    (T : List (TokL × Nat))
    (NR : R≠[])
    (B : ClockBudget 4 ((p::P)++clockSweep spent R))
    (E : dTwoFloorDepositSweep 4 (p::P)=u::Q)
    (A : spent+4*4^(p::P).length=after) (K : P.length=k)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
      (.O,0)::(.Z,0)::(.O,0)::(.W,p)::(corePack P++corePack (clockSweep spent R))⟩) :
    MacroAt (n+coreCount (R.length+k))
      ⟨.mBR,(.O,1)::(.W,a+1)::T,(.W,u+1)::(corePack Q++corePack (clockSweep after R))⟩ := by
  have B' : ClockBudget 4 (p::(P++clockSweep spent R)) := B
  have H' : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
      oddRelayFeed (p::(P++clockSweep spent R))⟩ := by
    simpa only [oddRelayFeed,h452CorePackAppend] using H
  have C := bBuriedFloorTallCore a p (P++clockSweep spent R) T B' H'
  have NR' : clockSweep spent R≠[] := by
    intro Z
    have L := clockSweep_length spent R
    rw [Z] at L
    exact NR (List.length_eq_zero_iff.mp L.symm)
  have D : clockSweep 4 (p::(P++clockSweep spent R))=(u::Q)++clockSweep after R := by
    rw [←List.cons_append,dTwoFloorSweepPrefix _ _ _ NR',E,clockSweep_add,A]
  have L : (P++clockSweep spent R).length=R.length+k := by
    rw [List.length_append,clockSweep_length,K,Nat.add_comm]
  rw [D,L] at C
  simpa only [List.cons_append,dTwoBuriedCoreOutput,h452CorePackAppend] using C

#print axioms bH452MixedShortPrefix
#print axioms bH452MixedTallPrefix
end

section
/-- Generic affine proofs keep the long certificate independent
of a tactic's treatment of large closed arithmetic. -/
theorem h452MixedDepositRail (q c x : Nat) (O : c%2=1) (B : q+1≤c) :
    (2*x+c)%2=1 ∧ q+1≤2*x+c := by omega

theorem h452MixedAffineSub (x v q u : Nat) (E : q+u=v) :
    2*x+v-q=2*x+u := by omega

#print axioms h452MixedDepositRail
#print axioms h452MixedAffineSub
end

section
/-- Reduce one explicit rail without unfolding the downstream
weighted arithmetic in the kernel. -/
theorem h452MixedDepositBudgetCons (q k w : Nat) (P : List Nat)
    (E : 4*q=k) (O : w%2=1 ∧ q+1≤w) (B : dTwoFloorDepositBudget k P) :
    dTwoFloorDepositBudget q (w::P) :=
  ⟨O.1,O.2,E.symm ▸ B⟩

theorem h452MixedDepositSweepCons (q k w u : Nat) (P Q : List Nat)
    (E : 4*q=k) (W : w-q=u) (B : dTwoFloorDepositSweep k P=Q) :
    dTwoFloorDepositSweep q (w::P)=u::Q := by
  change (w-q)::dTwoFloorDepositSweep (4*q) P=u::Q
  rw [E,W,B]

#print axioms h452MixedDepositBudgetCons
#print axioms h452MixedDepositSweepCons
end
