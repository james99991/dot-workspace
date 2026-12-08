section
/-- Preserve a chosen spare reserve through the terminal's three
paid cores. This is stronger than returning only the exact tape. -/
theorem bAgedShortChainThroughTerminalReserve {n : Nat} (b p : Nat) (ps R : List Nat)
    (Q : 10≤b) (L : 2≤R.length)
    (B : ClockBudget (dTwoShortWithResidual b ps.length) R)
    (D : dTwoShortDepositsWithResidual b p ps)
    (H : MacroAt n ⟨.mBR,agedShortChainLeft p ps [(.Z,0),(.W,0)],oddRelayFeed R⟩) :
    let f := agedShortChainResult p ps R
    let k := R.length+ps.length-1
    ∃ c S, clockSweep 10 f.2.1=c::S ∧ ClockBudget (b-10) (c::S) ∧
      (c::S).length=R.length+ps.length ∧
      MacroAt (n+f.2.2+shortCount k+29+coreCount k+7+coreCount k)
        ⟨.mBR,[(.O,1),(.W,2*f.1+1),(.Z,0),(.W,0),(.Z,0),(.O,0)],
          (.W,c+1)::corePack S⟩ := by
  let f := agedShortChainResult p ps R
  have N : R≠[] := by intro Z; simp [Z] at L
  have BF : ClockBudget b f.2.1 := (dTwoShortResidualIff b p ps R N).2 ⟨B,D⟩
  have BT : ClockBudget 10 f.2.1 := clockBudgetMono Q _ BF
  obtain ⟨B10,D10⟩ := (dTwoShortResidualIff 10 p ps R N).1 BT
  obtain ⟨c,S,E,At⟩ := bAgedShortChainThroughTerminal p ps R L B10 D10 H
  have B' : ClockBudget (10+(b-10)) f.2.1 := by rwa [show 10+(b-10)=b by omega]
  have C := clockBudgetSweep 10 (b-10) f.2.1 (by decide) B'
  have EL := (dTwoAgedShortChainClock p ps R N).1
  have LF := clockSweep_length 10 f.2.1
  rw [E] at C LF
  exact ⟨c,S,E,C,LF.trans EL,At⟩

#print axioms bAgedShortChainThroughTerminalReserve
end
section
/-- Dropping an interior prefix moves the same sweep to its
appropriately scaled coordinate in the untouched suffix. -/
theorem dTwoFloorSweepDrop (k i : Nat) (A : List Nat) (N : A.drop i≠[]) :
    (clockSweep k A).drop i=clockSweep (k*4^i) (A.drop i) := by
  induction i generalizing A k with
  | zero => simp
  | succ i ih =>
    cases A with
    | nil => exact (N (by simp)).elim
    | cons h A =>
      cases A with
      | nil => exact (N (by simp)).elim
      | cons c A =>
        have N' : (c::A).drop i≠[] := N
        change (clockSweep (4*k) (c::A)).drop i=clockSweep (k*4^(i+1)) ((c::A).drop i)
        rw [ih _ _ N',Nat.pow_succ]
        congr 1
        ac_rfl

/-- After the fixed floor, all short advances and the terminal
payment, the old rails remain an exact suffix. The spare margin
on this suffix can prove the redistribution guard without demanding
unnecessary extra reserve on the newer deposits. -/
theorem dTwoFloorTerminalOldTail (p : Nat) (ps P R : List Nat)
    (N : R≠[]) (Len : P.length=15) :
    let Q := P++clockSweep 1122497440 R
    let V := (agedShortChainResult p ps Q).2.1
    (clockSweep 10 V).drop (ps.length+15) =
      clockSweep (1122497440+dTwoShortWithResidual 10 ps.length*4^15) R := by
  let Q := P++clockSweep 1122497440 R
  let V := (agedShortChainResult p ps Q).2.1
  have K : clockSweep 1122497440 R≠[] := by
    intro E
    have H := clockSweep_length 1122497440 R
    rw [E] at H
    exact N (List.length_eq_zero_iff.mp H.symm)
  have NQ : Q≠[] := by simp [Q,K]
  have E : V.drop ps.length=clockSweep (agedShortReserve ps.length) Q :=
    dTwoAgedShortChainTail p ps Q NQ
  have NV : V.drop ps.length≠[] := by
    rw [E]
    intro Z
    have LF := clockSweep_length (agedShortReserve ps.length) Q
    rw [Z] at LF
    exact NQ (List.length_eq_zero_iff.mp LF.symm)
  change (clockSweep 10 V).drop (ps.length+15)=_
  rw [←List.drop_drop,dTwoFloorSweepDrop 10 ps.length V NV,E,clockSweep_add,Nat.mul_comm 10 (4^ps.length),←dTwoShortWithResidualClosed]
  change ((clockSweep (dTwoShortWithResidual 10 ps.length) (P++clockSweep 1122497440 R)).drop 15)=_
  have X : (P++clockSweep 1122497440 R).drop 15=clockSweep 1122497440 R := by
    rw [←Len,List.drop_left]
  rw [dTwoFloorSweepDrop _ _ _ (by rwa [X]),X,clockSweep_add]

#print axioms dTwoFloorSweepDrop
#print axioms dTwoFloorTerminalOldTail
end
section
/-- If the old terminal suffix has spare reserve and was swept
at least twice, its three end rails meet the reverse-width guard
for the verified redistribution and restart. -/
theorem dTwoFloorTerminalReverse (s R : List Nat) (k d : Nat)
    (L : 3≤R.length) (D : 2≤d)
    (E : s.drop k=clockSweep d R)
    (B : ClockBudget 2 (s.drop k)) :
    ∃ (x y z : Nat) (T : List Nat), s.reverse=(2*x+3)::(2*y+3)::(2*z+1)::T := by
  have LR : 3≤R.reverse.length := by simpa using L
  cases J : R.reverse with
  | nil => simp [J] at LR
  | cons c U =>
    cases U with
    | nil => simp [J] at LR
    | cons b U =>
      cases U with
      | nil => simp [J] at LR
      | cons a U =>
        let P := U.reverse
        have RR : R=P++[a,b,c] := by
          have X := congrArg List.reverse J
          simpa [List.reverse_cons,P,List.append_assoc] using X
        let v := d*4^P.length
        let Q := dTwoFloorDepositSweep d P
        have SW : clockSweep d R =
            Q++[a-v,b-4*v,c+16*v] := by
          rw [RR,dTwoFloorSweepPrefix d P [a,b,c] (by simp)]
          change Q++[a-v,b-4*v,c+4*(4*v)]=_
          rw [show 4*(4*v)=16*v by omega]
        have X : s.drop k=Q++[a-v,b-4*v,c+16*v] := E.trans SW
        have B' : ClockBudget (2*4^Q.length) [a-v,b-4*v,c+16*v] :=
          (dTwoFloorBudgetPrefix 2 Q _ (by simp)).1 (X ▸ B) |>.2
        have V : 2≤v := by
          exact Nat.le_trans D (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
        have Y : 1≤4^Q.length := Nat.pow_pos (by decide)
        obtain ⟨Oa,Ba,Ob,Bb,Oc⟩ := B'
        have Oc' : (c+16*v)%2=1 := Oc
        have H1 : 2*((c+16*v-3)/2)+3=c+16*v := by omega
        have H2 : 2*((b-4*v-3)/2)+3=b-4*v := by omega
        have H3 : 2*((a-v-1)/2)+1=a-v := by omega
        refine ⟨(c+16*v-3)/2,(b-4*v-3)/2,(a-v-1)/2,Q.reverse++(s.take k).reverse,?_⟩
        have E' : s.reverse=((s.take k)++(s.drop k)).reverse :=
          congrArg List.reverse (List.take_append_drop k s).symm
        rw [X] at E'
        rw [H1,H2,H3,E']
        simp [List.reverse_append,List.reverse_cons,List.append_assoc]

#print axioms dTwoFloorTerminalReverse
end
section
/-- Two extra units on the original right packet suffice for the
reverse-width guard on the inherited tail after terminal payment.
This does not charge the later deposits any extra budget. -/
theorem dTwoFloorTerminalOldTailSpare (w p q g : Nat) (R U : List Nat) (N : U≠[])
    (E : clockSweep (4*(w-1)) R=p::q::U)
    (B : ClockBudget (4*(w-1)+(70156090+g*4^13)+2) R) :
    ClockBudget 2 (clockSweep (1122497440+g*4^15) U) := by
  let k := 70156090+g*4^13+2
  have P := clockBudgetSweep (4*(w-1)) k R (by omega)
    (by simpa only [k,Nat.add_assoc] using B)
  rw [E] at P
  cases U with
  | nil => exact (N rfl).elim
  | cons u S =>
    have H : ClockBudget (4*(4*k)) (u::S) := P.2.2.2.2
    have X : 1122497440+g*4^15+2≤4*(4*k) := by
      dsimp only [k]
      omega
    exact clockBudgetSweep _ 2 (u::S) (by omega) (clockBudgetMono X _ H)

#print axioms dTwoFloorTerminalOldTailSpare
end
