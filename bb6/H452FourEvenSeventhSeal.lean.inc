/-- Exact terminal connector in the seventh ordinary sweep. -/
theorem bP7TerminalTallToF {n : Nat} (u b : Nat) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*u+3)::(.Z,0)::(.W,0)::[],(.W,2*b+2)::R⟩) :
    MacroAt (n+21) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*u+3)::(.Z,0)::(.W,0)::[],(.O,2)::(.W,2*b+1)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*u+3)::(.Z,0)::(.W,0)::[],(.W,0)::(.O,1)::(.W,2*b+1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::[],(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,0)::[],(.O,0)::(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::[],(.O,0)::(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::[],(.Z,0)::(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::[],(.Z,1)::(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,1)::[],(.O,0)::(.Z,1)::(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::[],(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::[],(.O,2)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h11 (by core_step)
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::[],(.W,0)::(.O,1)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h12 (by core_step)
  have h14 : MacroAt (n+14) ⟨.mEL,[],(.W,1)::(.O,1)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h13 (by core_step)
  have h15 : MacroAt (n+15) ⟨.mCL,[],(.O,0)::(.W,1)::(.O,1)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h14 (by core_step)
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::[],(.O,0)::(.W,1)::(.O,1)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h15 (by core_step)
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::[],(.Z,0)::(.W,1)::(.O,1)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h16 (by core_step)
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,0)::[],(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h17 (by core_step)
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::[],(.W,1)::(.O,1)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h18 (by core_step)
  have h20 : MacroAt (n+20) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::[],(.O,1)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h19 (by core_step)
  have h21 : MacroAt (n+21) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h20 (by core_step)
  exact h21

#print axioms bP7TerminalTallToF

/-- Exact terminal connector in the seventh ordinary sweep. -/
theorem fP7TerminalToCore {n : Nat} (u b : Nat) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩) :
    MacroAt (n+8) ⟨.mBR,(.O,2)::(.W,2*u+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mAR,(.O,0)::(.W,2*u+2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,1)::(.W,2*b+1)::R⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mFL,(.O,0)::(.W,2*u+2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mBR,(.O,2)::(.W,2*u+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := .next h7 (by core_step)
  exact h8

#print axioms fP7TerminalToCore

/-- The final peel takes the short marker into F instead of starting another peel. -/
theorem bP7LastPeelToF {n : Nat} (u c : Nat) (R : List Nat)
    (B : ClockBudget 6 (c::R))
    (h : MacroAt n ⟨.mBR,[(.O,2),(.W,0),(.Z,0),(.W,2*u+3),(.O,0),(.W,0),(.O,1)],
      oddRelayFeed (c::R)⟩) :
    ∃ d U, clockSweep 6 (c::R)=d::U ∧
      MacroAt (n+(shortCount R.length+coreCount R.length+31))
        ⟨.mFL,[(.O,0),(.W,1),(.Z,0),(.O,0)],(.Z,0)::(.O,0)::(.W,2*u+3)::corePack (d::U)⟩ := by
  obtain ⟨e,S,he,P⟩ := shortCorePlanOfBudget c R (clockBudgetMono (by decide : 2≤6) _ B)
  have B4 := clockBudgetSweep 2 4 (c::R) (by decide) B
  rw [he] at B4
  have B0 := clockBudgetMono (by omega : 0≤4) _ B4
  obtain ⟨b,rfl⟩ := p6OddHead 0 e S B0
  have L : S.length=R.length := by
    have H := clockSweep_length 2 (c::R)
    rw [he] at H
    simpa using H
  obtain ⟨d,U,hd,Q⟩ := corePlanOfBudget (2*b+1) S B4
  have B1 := clockBudgetSweep 4 0 ((2*b+1)::S) (by decide) B4
  rw [hd] at B1
  obtain ⟨f,rfl⟩ := p6OddHead 0 d U B1
  have H := (P.run (2*u+3) n [(.O,0),(.W,0),(.O,1)] h).1
  have J := (bEndBegin u b (corePack S) H).1
  have K := (Q.runWithNoEThree (2*u+2) _ [(.Z,0),(.W,0)] J).1
  have G := bP7TerminalTallToF u f (corePack U) K
  rw [L] at G
  have tr : n+shortCount R.length+10+coreCount R.length+21 =
      n+(shortCount R.length+coreCount R.length+31) := by omega
  rw [tr] at G
  refine ⟨2*f+1,U,?_,G⟩
  rw [show (6:Nat)=2+4 by decide,←clockSweep_add,he,hd]

/-- From the final F packet, run the two guarded tall cores and
    restore all widths to the left without inspecting their sizes. -/
theorem fP7TerminalToReset {n : Nat} (u a b : Nat) (R : List Nat)
    (B : ClockBudget 8 ((2*a+1)::(2*b+1)::R))
    (h : MacroAt n ⟨.mFL,[(.O,0),(.W,1),(.Z,0),(.O,0)],
      (.Z,0)::(.O,0)::(.W,2*u+3)::corePack ((2*a+1)::(2*b+1)::R)⟩) :
    MacroAt (n+(2*coreCount (R.length+1)+46+7*(R.length+3)))
      ⟨.mBR,passWidthStack
        ((clockSweep 8 ((2*a+1)::(2*b+1)::R)).reverse++[2*u+1]) passBase,[(.O,0)]⟩ := by
  let L : List (TokL × Nat) := [(.O,1),(.W,0),(.Z,0),(.O,0)]
  have H0 := fP7TerminalToCore (u+1) a ((.O,1)::(.W,2*b+1)::corePack R)
    (by simpa only [corePack,Nat.mul_add,Nat.add_assoc] using h)
  obtain ⟨e,f,S,E,LS,H⟩ := bP6TallCore (2*u+1) (2*a+1) (2*b+1) R L
    (clockBudgetMono (by decide : 4≤8) _ B)
    (by simpa only [L,oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc] using H0)
  have C := clockBudgetSweep 4 4 ((2*a+1)::(2*b+1)::R) (by decide) B
  rw [E] at C
  have J := (bEndThird u e ((.O,1)::(.W,2*f+1)::corePack S) H).1
  obtain ⟨g,i,U,G,LU,K⟩ := bP6TallCore (2*u) (2*e+1) (2*f+1) S
    [(.Z,0),(.W,0),(.Z,0),(.O,0)] C (by simpa only [oddRelayFeed,corePack] using J)
  have Q := (bEndRedistribute u g ((.O,1)::(.W,2*i+1)::corePack U) K).1
  have C0 := clockBudgetSweep 4 0 ((2*e+1)::(2*f+1)::S) (by decide) C
  rw [G] at C0
  have M := redistributeRight_matches (2*g+1) ((2*i+1)::U) C0
  have M0 : (2*g+1)/2=g := by omega
  rw [M0] at M
  have Z := (bRedistributeAll 1 u (g::((2*i+1)::U).map (· /2)) [(.O,1)]
    (by simpa only [redistributeRight,M,corePack] using Q)).1
  have W : redistributeLeft 1 [(.O,1)] (u::g::((2*i+1)::U).map (· /2)) =
      passWidthStack (((2*g+1)::(2*i+1)::U).reverse++[2*u+1]) passBase := by
    rw [redistributeLeft_widths]
    have F := restoreHalf_map 0 _ C0
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.map_reverse,List.map_map]
    change passWidthStack ((List.map (fun k => 2*(k/2)+1) U).reverse++
      [2*((2*i+1)/2)+1]++[2*g+1]++[2*u+1]) _=_
    have Z0 : (2*i+1)/2=i := by omega
    rw [Z0]
    simp only [List.map_cons,List.cons.injEq,true_and] at F
    rw [F.2.2]
    rfl
  rw [W] at Z
  rw [show (8:Nat)=4+4 by decide,←clockSweep_add,E,G]
  simp only [List.length_map,List.length_cons,LU,LS] at Z
  have tr : n+8+coreCount (R.length+1)+7+coreCount (R.length+1)+31+7*(R.length+1+1+1)=
      n+(2*coreCount (R.length+1)+46+7*(R.length+3)) := by omega
  rw [tr] at Z
  exact Z

#print axioms bP7LastPeelToF
#print axioms fP7TerminalToReset

/-- The guarded terminal variant of sweep seven has the full seal's
    clock and debit, even though its middle connector passes through F. -/
theorem bP7TerminalSeal {n : Nat} (u c d : Nat) (R : List Nat)
    (B : ClockBudget 14 (c::d::R))
    (h : MacroAt n ⟨.mBR,[(.O,2),(.W,0),(.Z,0),(.W,2*u+3),(.O,0),(.W,0),(.O,1)],
      oddRelayFeed (c::d::R)⟩) :
    MacroAt (n+(shortCount (R.length+1)+3*coreCount (R.length+1)+77+7*(R.length+3)))
      ⟨.mBR,passWidthStack ((clockSweep 14 (c::d::R)).reverse++[2*u+1]) passBase,[(.O,0)]⟩ := by
  obtain ⟨e,U,E,H⟩ := bP7LastPeelToF u c (d::R) (clockBudgetMono (by decide : 6≤14) _ B) h
  have C := clockBudgetSweep 6 8 (c::d::R) (by decide) B
  have L := clockSweep_length 6 (c::d::R)
  rw [E] at C L
  obtain ⟨a,rfl⟩ := p6OddHead 8 e U C
  cases U with
  | nil => simp at L
  | cons g S =>
    obtain ⟨b,rfl⟩ := p6OddHead 32 g S C.2.2
    have LS : S.length=R.length := by simpa using L
    have K := fP7TerminalToReset u a b S C H
    simp only [List.length_cons,LS] at K
    have M : (n+(shortCount (R.length+1)+coreCount (R.length+1)+31))+
        (2*coreCount (R.length+1)+46+7*(R.length+3)) =
        n+(shortCount (R.length+1)+3*coreCount (R.length+1)+77+7*(R.length+3)) := by omega
    rw [M] at K
    rw [show (14:Nat)=6+8 by decide,←clockSweep_add,E]
    exact K

#print axioms bP7TerminalSeal
/-- The last W2 marker is a separate peel: consuming it leaves W1,
    which must enter the seventh-sweep terminal seal, not a regular peel. -/
theorem bP7ConsumeMarkerToReset {n : Nat} (p u c : Nat) (R : List Nat)
    (HP : 14≤2*p) (B : ClockBudget 62 (c::R))
    (h : MacroAt n ⟨.mBR,[(.O,2),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*u+4),
          (.Z,1),(.W,1),(.O,1)],oddRelayFeed (c::R)⟩) :
    MacroAt (n+((shortCount R.length+coreCount R.length+31)+
        (shortCount (R.length+1)+3*coreCount (R.length+1)+77+7*(R.length+3))))
      ⟨.mBR,passWidthStack
        ((clockSweep 14 ((2*p+1)::clockSweep 6 (c::R))).reverse++[2*u+1]) passBase,[(.O,0)]⟩ := by
  obtain ⟨d,S,E,H,_⟩ := bPeelOne p (u+1) 0 c R [(.O,1)]
    (clockBudgetMono (by decide : 6≤62) _ B)
    (by simpa only [oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc,
      show (2:Nat)*1+2=4 by decide] using h)
  have C := clockBudgetSweep 6 56 (c::R) (by decide) B
  rw [E] at C
  have K : ClockBudget 14 ((2*p+1)::d::S) := ⟨by omega,by omega,C⟩
  have L : S.length=R.length := by
    have H := clockSweep_length 6 (c::R)
    rw [E] at H
    simpa using H
  have T := bP7TerminalSeal u (2*p+1) d S K (by
    simpa only [oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc,
      show (2:Nat)*1+1=3 by decide] using H)
  rw [E]
  simpa only [L,Nat.add_assoc] using T

#print axioms bP7ConsumeMarkerToReset
/-- Reserve only the charge needed at the chosen peel boundary. -/
def p7PeelInsert (j : Nat) (p q : Nat) : List Nat → Prop
  | [] => True
  | s::xs => peelCharge j xs.length≤2*p ∧ p7PeelInsert j q s xs

theorem mintP7Peel (j : Nat) (xs : List Nat) (p q c : Nat) (R : List Nat)
    (I : p7PeelInsert j p q xs)
    (B : ClockBudget (peelCharge j xs.length) (c::R)) :
    ∃ d S k, PeelPlan p q xs (c::R) (peelEnd p q xs).1 (peelEnd p q xs).2 (d::S) k ∧
      ClockBudget j (d::S) := by
  induction xs generalizing p q c R with
  | nil => exact ⟨c,R,0,.nil p q c R,B⟩
  | cons s xs ih =>
    obtain ⟨hp,hrest⟩ := I
    change ClockBudget (6+4*peelCharge j xs.length) (c::R) at B
    have B6 := clockBudgetMono (by omega : 6≤6+4*peelCharge j xs.length) _ B
    have C := clockBudgetSweep 6 (4*peelCharge j xs.length) (c::R) (by decide) B
    cases H : clockSweep 6 (c::R) with
    | nil => rw [H] at C; exact C.elim
    | cons d U =>
      have B' : ClockBudget (peelCharge j xs.length) ((2*p+1)::d::U) := by
        rw [H] at C
        exact ⟨by omega,by omega,C⟩
      obtain ⟨b,S,k,P,D⟩ := ih q s (2*p+1) (d::U) hrest B'
      exact ⟨b,S,_,.cons B6 H P,D⟩

/-- For a deeper ordinary packet, run a variable number of peels,
    the W2-marker transfer, and the complete seven-sweep seal.
    The input is the recovered peel frame, not the earlier B reset. -/
theorem bP7DeepPeelEntryToReset {n : Nat} (p q j u c : Nat) (xs R : List Nat)
    (I : p7PeelInsert 62 p q xs)
    (B : ClockBudget (peelCharge 62 xs.length) (c::R))
    (E : peelEnd p q xs=(j,u+1))
    (HJ : 14≤2*j)
    (h : MacroAt n (peelFrame p q (peelLeft [(.Z,1),(.W,1),(.O,1)] xs) (c::R))) :
    MacroAt (n+((1152*4^(R.length+xs.length)-36*4^R.length)+6*xs.length+7*R.length+27))
      ⟨.mBR,passWidthStack
        ((((2*j+1)-14)::(debitPrefix 62 (peelDonors p q xs).reverse ++ clockSweep (peelCharge 62 xs.length) (c::R))).reverse ++
           [2*u+1]) passBase,[(.O,0)]⟩ := by
  obtain ⟨d,S,k,P,C⟩ := mintP7Peel 62 xs p q c R I B
  rw [E] at P
  obtain ⟨H,_⟩ := P.run n [(.Z,1),(.W,1),(.O,1)] h
  have K := bP7ConsumeMarkerToReset j u d S HJ C
    (by simpa only [peelFrame,oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc,
      show (2:Nat)*1+2=4 by decide] using H)
  have W : clockSweep 14 ((2*j+1)::clockSweep 6 (d::S)) =
      ((2*j+1)-14)::clockSweep 62 (d::S) := by
    have L := clockSweep_length 6 (d::S)
    cases Q : clockSweep 6 (d::S) with
    | nil => rw [Q] at L; simp at L
    | cons e U =>
      change ((2*j+1)-14)::clockSweep 56 (e::U)=_
      rw [←Q,clockSweep_add]
  rw [W,P.sweptWidths 62] at K
  obtain ⟨L,T⟩ := P.lengthAndTime
  simp only [List.length_cons,Nat.add_sub_cancel] at L T
  have S0 : S.length=R.length+xs.length := by omega
  rw [S0] at T K
  have M : 4^R.length≤4^(R.length+xs.length) :=
    Nat.pow_le_pow_right (by decide : 0<4) (by omega)
  have B1 := shortCount_formula (R.length+xs.length)
  have B2 := coreCount_formula (R.length+xs.length)
  have B3 := shortCount_formula (R.length+xs.length+1)
  have B4 := coreCount_formula (R.length+xs.length+1)
  rw [Nat.pow_succ] at B3 B4
  have T0 : n+k+((shortCount (R.length+xs.length)+coreCount (R.length+xs.length)+31)+
      (shortCount (R.length+xs.length+1)+3*coreCount (R.length+xs.length+1)+77+
        7*(R.length+xs.length+3))) =
      n+((1152*4^(R.length+xs.length)-36*4^R.length)+6*xs.length+7*R.length+27) := by omega
  rwa [T0] at K

#print axioms bP7DeepPeelEntryToReset

/-- The suffix's absolute clock for a depth at least ten, with the
    twelve-word right packet from the fixed opening. -/
theorem bP7DeepPeelEntryExactClock {n : Nat} (p q j u c : Nat) (xs R : List Nat)
    (LR : R.length=11)
    (I : p7PeelInsert 62 p q xs)
    (B : ClockBudget (peelCharge 62 xs.length) (c::R))
    (E : peelEnd p q xs=(j,u+1))
    (HJ : 14≤2*j)
    (h : MacroAt (n+201093298) (peelFrame p q (peelLeft [(.Z,1),(.W,1),(.O,1)] xs) (c::R))) :
    MacroAt (n+(1152*4^(xs.length+11)+6*(xs.length+10)+50098398))
      ⟨.mBR,passWidthStack
        ((((2*j+1)-14)::(debitPrefix 62 (peelDonors p q xs).reverse ++ clockSweep (peelCharge 62 xs.length) (c::R))).reverse ++
           [2*u+1]) passBase,[(.O,0)]⟩ := by
  have H := bP7DeepPeelEntryToReset p q j u c xs R I B E HJ h
  have G : R.length+xs.length=xs.length+11 := by omega
  rw [G,LR,show 36*4^(11:Nat)=150994944 by decide] at H
  have lower : (150994944:Nat)≤1152*4^(xs.length+11) := by
    have B0 : 4^11≤4^(xs.length+11) := Nat.pow_le_pow_right (by decide : 0<4) (by omega)
    exact Nat.le_trans (by decide : 150994944≤1152*4^11) (Nat.mul_le_mul_left 1152 B0)
  have K : n+201093298+((1152*4^(xs.length+11)-150994944)+6*xs.length+7*11+27) =
      n+(1152*4^(xs.length+11)+6*(xs.length+10)+50098398) := by omega
  rwa [K] at H

#print axioms bP7DeepPeelEntryExactClock
/-- Seven right words remain after the descending inherited prefix
    of the seventh-restart triad chain. The scale here is N=1024*P. -/
def p7GeoSurvivors (P m x : Nat) : List Nat :=
    [2*(m*P+x)+1,64*P-25,8448*P-317,25600*P-34801,
      233472*P-881249,16384*P+2783241,196608*P+1]

def p7GeoSpent (P m x : Nat) : List Nat :=
    [2*((m-8)*P+x)+17,39,8192*P-61,24576*P-33777,
      229376*P-877153,2799625,262144*P-65535]

private theorem p7BudgetSeven (j a b c d e f g : Nat)
    (J : j%2=0) (A : a%2=1) (B : b%2=1) (C : c%2=1) (D : d%2=1)
    (E : e%2=1) (F : f%2=1) (G : g%2=1) :
    ClockBudget j [a+j,b+4*j,c+16*j,d+64*j,e+256*j,f+1024*j,g] := by
  simp only [ClockBudget,←Nat.mul_assoc]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,G⟩

private theorem p7SpendSeven (j a b c d e f g : Nat) :
    clockSweep j [a+j,b+4*j,c+16*j,d+64*j,e+256*j,f+1024*j,g] =
      [a,b,c,d,e,f,g+4096*j] := by
  simp only [clockSweep,←Nat.mul_assoc,Nat.add_sub_cancel]

private theorem p7GeoSurvivorDebitShape (P m x : Nat) (H : 4≤P) (M : 44≤m) :
    let j := 16*(P-1)
    p7GeoSurvivors P m x =
      [2*((m-8)*P+x)+17+j,39+4*j,8192*P-61+16*j,24576*P-33777+64*j,
        229376*P-877153+256*j,2799625+1024*j,196608*P+1] := by
  dsimp only [p7GeoSurvivors]
  have E : (m-8)*P=m*P-8*P := by rw [Nat.sub_mul]
  have L : 44*P≤m*P := Nat.mul_le_mul_right P M
  rw [E]
  simp only [List.cons.injEq,and_true]
  repeat' constructor <;> omega

/-- The guarded seven-word packet pays the entire inherited-chain charge.
    Its second surviving word is exactly W40 in actual widths. -/
theorem p7GeoSurvivorCertificate (P m x : Nat) (H : 4≤P) (M : 44≤m) :
    ClockBudget (16*(P-1)) (p7GeoSurvivors P m x) ∧
    clockSweep (16*(P-1)) (p7GeoSurvivors P m x)=p7GeoSpent P m x := by
  let j := 16*(P-1)
  have V := p7GeoSurvivorDebitShape P m x H M
  change p7GeoSurvivors P m x = _ at V
  change ClockBudget j (p7GeoSurvivors P m x) ∧ clockSweep j (p7GeoSurvivors P m x)=_
  rw [V]
  constructor
  · exact p7BudgetSeven j _ _ _ _ _ _ _ (by dsimp [j]; omega)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide) (by omega)
  · rw [p7SpendSeven]
    have K : 196608*P+1+4096*j=262144*P-65535 := by
      dsimp [j]
      have E : 4096*(16*(P-1))=65536*(P-1) := by rw [←Nat.mul_assoc]
      rw [E]
      omega
    rw [K]
    rfl

#print axioms p7GeoSurvivorCertificate
set_option maxRecDepth 32768 in
private theorem p7HeadFuelWidth (p J N x0 : Nat) (E : p+J+N=x0+1433)
    (NB : N-8700+8700=N) :
    2*(p+J+4+(N-8700)+7252)+39=2*x0+17 := by omega

set_option maxRecDepth 32768 in
private theorem p7LinearCoordinates (V P : Nat) (VP : V+4096=256*P) :
    2*(16*V+65426)+159=8192*P-61 ∧
    2*(48*V+179400)+639=24576*P-33777 ∧
    2*(448*V+1395152)+2559=229376*P-877153 ∧
    2*(512*V+2064384)+1=262144*P-65535 := by
  exact ⟨by omega,by omega,by omega,by omega⟩

set_option maxRecDepth 8192 in
/-- The survivor clock is exactly the right feed required by the
    W40/W8 recharge, after isolating the reserve in its oldest word. -/
theorem p7GeoRightMatchesThin (P m x b a : Nat) (xs : List Nat)
    (HP : 16≤P)
    (H : (122*(1024*P)-767210)/6+1024*P≤(m-8)*P+x+1433) :
    let V := 256*P-4096
    let p := (m-8)*P+x+1433-(122*(1024*P)-767210)/6-1024*P
    oddRelayFeed (p7GeoSpent P m x)=(phase7GeometricThin V p b a xs).R := by
  let V := 256*P-4096
  let N := 1024*P
  let J := (122*N-767210)/6
  let x0 := (m-8)*P+x
  let p := x0+1433-J-N
  change oddRelayFeed (p7GeoSpent P m x)=(phase7GeometricThin V p b a xs).R
  have VP : V+4096=256*P := by
    change 256*P-4096+4096=256*P
    exact Nat.sub_add_cancel (Nat.mul_le_mul_left 256 HP)
  have E : 16384+4*V=N := by change 16384+4*V=1024*P; omega
  have B : 8700≤N :=
    Nat.le_trans (by decide : 8700≤1024*16) (Nat.mul_le_mul_left 1024 HP)
  have X : J+N≤x0+1433 := H
  have PP : p+J+N=x0+1433 := by
    change (x0+1433-J-N)+J+N=x0+1433
    have Q := Nat.sub_add_cancel X
    omega
  have NB : N-8700+8700=N := Nat.sub_add_cancel B
  have K := p7HeadFuelWidth p J N x0 PP NB
  obtain ⟨K1,K2,K3,K4⟩ := p7LinearCoordinates V P VP
  unfold phase7GeometricThin phase7BeforeThin
  simp only [E,show (122*N-767210)/6=J by rfl,K,K1,K2,K3,K4,
    show (2:Nat)*1394693+10239=2799625 by decide,p7GeoSpent,x0]

#print axioms p7GeoRightMatchesThin
def p7GeoPeel (P f x g l : Nat) (U : List Nat) : List Nat :=
    (4608*P-160)::(128*P-14)::geoArgs f ((x::U.reverse)++[g,l])

private theorem p7GeoPeelSplit (P f x g l : Nat) (U : List Nat) :
    p7GeoPeel P f x g l U =
      ((4608*P-160)::(128*P-14)::geoArgs (16*f) (x::U.reverse)) ++
        [4*f-1+g,f-1+l] := by
  unfold p7GeoPeel
  rw [p6GeoArgsAppend]
  simp only [List.length_cons,List.length_nil,show (0+1+1:Nat)=2 by decide,
    show (4:Nat)^2=16 by decide,Nat.mul_comm f 16,List.cons_append]
  simp only [geoArgs,List.length_cons,List.length_nil,Nat.pow_zero,Nat.mul_one,Nat.zero_add,
    show (4:Nat)^(0+1)=4 by decide,Nat.mul_comm f 4]

private theorem p7GeoPow (U : List Nat) :
    ∀ f x g l, arcPow (p7GeoPeel (arcPow U) f x g l U)=1024*arcPow U := by
  intro f x g l
  change 4^(p7GeoPeel (arcPow U) f x g l U).length=_
  have L : (p7GeoPeel (arcPow U) f x g l U).length=U.length+5 := by
    simp [p7GeoPeel,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  rw [L,Nat.pow_add,show (4:Nat)^5=1024 by decide,Nat.mul_comm]
  rfl

private theorem p7GeoOuterPacket (P : Nat) (HP : 16≤P) :
    debitPrefix (192*P-2)
      [2*(128*P-14)+1,2*(4608*P-160)+1,2*(14336*P-17402)+1,2*(122880*P-440626)+1] ++
    clockSweep (48*(1024*P)-2) [2*(32768*P+1391619)+1,9] =
      [64*P-25,8448*P-317,25600*P-34801,233472*P-881249,16384*P+2783241,196608*P+1] := by
  simp only [debitPrefix,clockSweep,List.append_nil,List.cons_append,List.nil_append,List.cons.injEq,and_true]
  repeat' constructor <;> omega

/-- Exact right packet after the first short/tall seal of ordinary
    reset seven: a variable geometric prefix and seven live tail words. -/
theorem p7GeoSeedRight (f x g l : Nat) (U : List Nat) (HP : 16≤arcPow U) (HF : 16≤f) :
    let P := arcPow U
    let V := p7GeoPeel P f x g l U
    let a := 32768*P+1391619
    let p := 122880*P-440626
    let q := 14336*P-17402
    peelEnd p q V=(4*f-1+g,f-1+l) ∧
      (debitPrefix 46 (peelDonors p q V).reverse ++ clockSweep (48*arcPow V-2) [2*a+1,9]) =
        p6GeoFeedPrefix (16*f-24) U ++ p7GeoSurvivors P (16*f-24) x := by
  let P := arcPow U
  let V := p7GeoPeel P f x g l U
  let a := 32768*P+1391619
  let p := 122880*P-440626
  let q := 14336*P-17402
  obtain ⟨E,D⟩ := p6GeoPeelLast p q (4*f-1+g) (f-1+l)
    ((4608*P-160)::(128*P-14)::geoArgs (16*f) (x::U.reverse))
  rw [←p7GeoPeelSplit] at E D
  refine ⟨E,?_⟩
  rw [D,p7GeoPow]
  have R : ((p::q::(4608*P-160)::(128*P-14)::geoArgs (16*f) (x::U.reverse)).map (fun w => 2*w+1)).reverse =
      (p6GeoUp (16*f) (U++[x])).map (fun w => 2*w+1) ++
      [2*(128*P-14)+1,2*(4608*P-160)+1,2*q+1,2*p+1] := by
    rw [←List.map_reverse]
    simp only [List.reverse_cons,List.append_assoc,List.map_append,List.map_cons,List.map_nil]
    have S := p6GeoUpReverse (16*f) (U++[x])
    rw [List.reverse_append] at S
    exact congrArg (fun L => L.map (fun v => 2*v+1) ++
      [2*(128*P-14)+1,2*(4608*P-160)+1,2*q+1,2*p+1]) S
  rw [R]
  have J := p6GeoDebit (16*f) 24 (U++[x])
    [2*(128*P-14)+1,2*(4608*P-160)+1,2*q+1,2*p+1] (by omega) (by decide)
  rw [show 2*24-2=46 by decide,List.length_append,show [x].length=1 by rfl,Nat.pow_add,
    show (4:Nat)^1=4 by decide] at J
  have K : 2*(24*(4^U.length*4))=192*P := by
    change 2*(24*(P*4))=_
    rw [Nat.mul_comm P 4,←Nat.mul_assoc,←Nat.mul_assoc]
  rw [K] at J
  rw [J,p6GeoFeedAppend,List.append_assoc,p7GeoOuterPacket P HP]
  simp only [p7GeoSurvivors,p6GeoFeedPrefix,List.cons_append,List.nil_append]
  rw [List.append_assoc]
  rfl

#print axioms p7GeoSeedRight
/-- The factor-four affine coordinates of successive lifted words. -/
def p7AffineHeads (m : Nat) : List Nat → List Nat
  | [] => []
  | s::U => (m+s)::p7AffineHeads (4*m) U

@[simp] theorem p7AffineHeads_length (m : Nat) (A : List Nat) :
    (p7AffineHeads m A).length=A.length := by
  induction A generalizing m with
  | nil => rfl
  | cons s A ih => simp [p7AffineHeads,ih]

def p7CarryPack (p q : Nat) (T : List Nat) : List Nat → List (TokL × Nat)
  | [] => (.O,2)::(.W,2*p+5)::(.O,1)::(.W,2*q+4)::phase6OddSuffix T
  | s::U => p7CarryPack s (p-1) (q::T) U

/-- The left history is independent of the spent right clocks:
    it is a rotation through the affine lifted-head list. -/
theorem p7TallLeftAffine (m p q : Nat) (U T : List Nat) (HP : 1≤p) (HM : 1≤m) :
    p6TallChainLeft U.length p (2*q+2) (phase6OddSuffix T) (p6GeoFeedPrefix (m+8) U) =
      p7CarryPack p q T (p7AffineHeads m U) := by
  induction U generalizing m p q T with
  | nil => rfl
  | cons s U ih =>
    have E : (2*(m+8+s)+1-17)/2=m+s := by omega
    have G : p6PrefixDebit 48 (p6GeoFeedPrefix (4*(m+8)) U)=p6GeoFeedPrefix (4*m+8) U := by
      exact (p6FeedPrefixDebitTwice (4*(m+8)) 24 U (by omega)).trans
        (congrArg (fun x => p6GeoFeedPrefix x U) (by omega))
    simp only [List.length_cons,p6TallChainLeft,p6GeoFeedPrefix,p7AffineHeads,p7CarryPack]
    rw [E,G,show 2*p=2*(p-1)+2 by omega]
    exact ih (4*m) (m+s) (p-1) (q::T) (by omega) (by omega)

private theorem p7AffineHeadsAppend (m : Nat) (A B : List Nat) :
    p7AffineHeads m (A++B)=p7AffineHeads m A++p7AffineHeads (m*4^A.length) B := by
  induction A generalizing m with
  | nil => simp [p7AffineHeads]
  | cons x A ih =>
    simp only [List.cons_append,p7AffineHeads,List.length_cons,Nat.pow_succ,ih]
    rw [show 4*m*4^A.length=m*(4^A.length*4) by ac_rfl]

/-- At least two lifts: the last two surviving prefix widths determine
    the leading even/odd pair, and all earlier widths form the odd tail. -/
theorem p7CarryLastTwo (p q : Nat) (T A : List Nat) (x y : Nat) :
    p7CarryPack p q T (A++[x,y]) =
      (.O,2)::(.W,2*y+5)::(.O,1)::(.W,2*(x-1)+4)::
        phase6OddSuffix ((A.map (·-1)).reverse++[p-1,q]++T) := by
  induction A generalizing p q T with
  | nil => rfl
  | cons a A ih =>
    simp only [List.cons_append,p7CarryPack]
    rw [ih]
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]

#print axioms p7TallLeftAffine
#print axioms p7CarryLastTwo
private theorem p7HistoryToRecharge (T : List Nat) :
    phase6OddSuffix T=(.Z,0)::rechargeRelaysTail (T.map (·+1)) := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    change (.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+2)::phase6OddSuffix T =
      (.Z,0)::(.W,0)::rechargeRelays (a+1) (T.map (·+1))
    rw [rechargeRelays_unfold,←ih,show 2*(a+1)=2*a+2 by omega]

/-- Normalize the left side of the W40 connector, including the
    exact recharge-history coordinates, after the last two lifts. -/
theorem p7GeoLeftMatchesThin (V p0 m p q s t : Nat) (A T : List Nat)
    (HP : 1≤p) (HM : 1≤m)
    (H : 62≤4*(m*4^A.length)+t) :
    let a := m*4^A.length+s-1
    let b := 4*(m*4^A.length)+t-62
    let xs := (((p7AffineHeads m A).map (·-1)).reverse++[p-1,q]++T).map (·+1)
    p6TallChainLeft (A++[s,t]).length p (2*q+2) (phase6OddSuffix T)
        (p6GeoFeedPrefix (m+8) (A++[s,t])) =
      (phase7GeometricThin V p0 b a xs).L := by
  let x := m*4^A.length+s
  let y := 4*(m*4^A.length)+t
  let a := x-1
  let b := y-62
  let T0 := ((p7AffineHeads m A).map (·-1)).reverse++[p-1,q]++T
  change _ = (phase7GeometricThin V p0 b a (T0.map (·+1))).L
  rw [p7TallLeftAffine m p q _ T HP HM,p7AffineHeadsAppend]
  change p7CarryPack p q T (p7AffineHeads m A++[x,y])=_
  rw [p7CarryLastTwo,p7HistoryToRecharge]
  have E : 2*y+5=2*(b+48)+33 := by dsimp [b]; omega
  rw [E]
  rfl

#print axioms p7GeoLeftMatchesThin
private theorem p7GeoInsertBudget (f x g l : Nat) (U : List Nat)
    (HP : 16≤arcPow U) (HF : 16≤f) :
    let P := arcPow U
    P6InsertBudget (122880*P-440626) (14336*P-17402) (p7GeoPeel P f x g l U) := by
  let P := arcPow U
  let L := geoArgs f ((x::U.reverse)++[g,l])
  obtain ⟨a,b,R,E⟩ : ∃ a b R, L=a::b::R := by
    cases U with
    | nil => exact ⟨_,_,_,rfl⟩
    | cons h U =>
      have Q : ∃ i I, (h::U).reverse++[g,l]=i::I := by
        cases C : (h::U).reverse++[g,l] with
        | nil =>
          have G := (List.append_eq_nil_iff.mp C).2
          simp at G
        | cons i I => exact ⟨i,I,rfl⟩
      obtain ⟨i,I,F⟩ := Q
      have K : L=geoArgs f (x::i::I) := by dsimp [L]; simp only [List.cons_append,F]
      exact ⟨_,_,_,K⟩
  have Bl := geoArgs_budget f ((x::U.reverse)++[g,l]) (by omega)
  change peelArgsBudget L at Bl
  rw [E] at Bl
  have B := peelInsertImpliesP6 a b R (peelBudget_of_args a b R Bl)
  have L0 : L.length=U.length+3 := by
    simp [L,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  have LR : R.length=U.length+1 := by rw [E] at L0; simp only [List.length_cons] at L0; omega
  change P6InsertBudget _ _ ((4608*P-160)::(128*P-14)::L)
  rw [E]
  refine ⟨?_,?_,?_,?_,B⟩
  all_goals
    simp only [List.length_cons,LR,peelCharge_formula,Nat.pow_add,←Nat.mul_assoc]
    have F : 4^U.length=P := rfl
    simp only [F,←Nat.mul_assoc]
    omega

private theorem p7GeoClock (P k : Nat) (h : k+1≤P) (m : Nat) (hm : m=k+5) :
    (3456*(1024*P)+38-m)+7+(72*4^7*(P-1)-11*k)+
      (16128*(1024*P)+18*k+88025330)=20736*(1024*P)+6*k+86845722 := by
  rw [show 72*4^7=1179648 by decide,←Nat.mul_assoc 3456,←Nat.mul_assoc 16128,←Nat.mul_assoc 20736]
  omega

set_option maxRecDepth 32768 in
/-- The guarded geometric restart of sweep eight: both sides of
    the later W40 handoff are generated from the reset-seven widths.
    The oldest width's reserve is the remaining numerical guard. -/
theorem bP7RestartGeo {n : Nat} (f x g l s t : Nat) (A : List Nat)
    (HF : 16≤f)
    (HR : let P := arcPow (A++[s,t]); let N := 1024*P
      (122*N-767210)/6+N≤(16*f-32)*P+x+1433)
    (HM : (1024*arcPow (A++[s,t]))%6=4)
    (h : let U := A++[s,t]; let P := arcPow U
      MacroAt n ⟨.mBR,(.W,2*(32768*P+1391619)+3)::(.Z,1)::
        (.W,2*(122880*P-440626)+3)::(.Z,1)::(.W,2*(14336*P-17402)+3)::
        peelLeft [(.Z,1),(.W,1),(.O,1)] (p7GeoPeel P f x g l U),[(.O,0)]⟩) :
    let U := A++[s,t]
    let P := arcPow U
    let N := 1024*P
    let m := 16*f-32
    let p0 := m*P+x+1433-(122*N-767210)/6-N
    let b0 := 4*(m*4^A.length)+t-62
    let a0 := m*4^A.length+s-1
    let xs := (((p7AffineHeads m A).map (·-1)).reverse++[4*f+g-9,f-1+l-2]).map (·+1)
    MacroAt (n+(20736*N+6*U.length+86845722))
      ⟨.mBR,passWidthStack ([1152*N+4824759,2*p0+3,2*b0+125,2*a0+3]++
        xs.map (fun v => 2*v+1)) passBase,[(.O,0)]⟩ := by
  let U := A++[s,t]
  let P := arcPow U
  let N := 1024*P
  let m := 16*f-32
  let V := 256*P-4096
  let p0 := m*P+x+1433-(122*N-767210)/6-N
  let b0 := 4*(m*4^A.length)+t-62
  let a0 := m*4^A.length+s-1
  let j := 4*f+g-8
  let q0 := f-1+l-2
  let xs := (((p7AffineHeads m A).map (·-1)).reverse++[j-1,q0]).map (·+1)
  let a := 32768*P+1391619
  let p := 122880*P-440626
  let q := 14336*P-17402
  let ws := p7GeoPeel P f x g l U
  let D := p6GeoFeedPrefix (16*f-24) U
  let R := p7GeoSurvivors P (16*f-24) x
  have UL : U.length=A.length+2 := by simp [U]
  have HP : 16≤P := by
    change 16≤4^U.length
    rw [UL,Nat.pow_add,show 4^2=16 by decide]
    have Q : 1≤4^A.length := Nat.one_le_pow _ _ (by decide)
    exact Nat.le_trans (by decide : 16≤1*16) (Nat.mul_le_mul_right _ Q)
  have LA : D.length=U.length := p6GeoFeedPrefix_length _ _
  have LR : R.length=7 := rfl
  have LW : ws.length=U.length+5 := by simp [ws,p7GeoPeel,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  have LN : arcPow ws=N := p7GeoPow U f x g l
  obtain ⟨G,Y⟩ := p7GeoSeedRight f x g l U HP HF
  change peelEnd p q ws=(4*f-1+g,f-1+l) at G
  have X : ((2*(peelEnd p q ws).1+1)-10)::
      (debitPrefix 46 (peelDonors p q ws).reverse ++ clockSweep (48*arcPow ws-2) [2*a+1,9]) =
      (2*j+5)::(D++R) := by
    rw [Y,G]
    have K : 2*(4*f-1+g)+1-10=2*j+5 := by dsimp [j]; omega
    rw [K]
  have B0 : ClockBudget (peelCharge 46 ws.length) [2*a+1,9] := by
    rw [peelCharge_formula]
    change ClockBudget (48*arcPow ws-2) [2*a+1,9]
    rw [LN]
    refine ⟨by omega,?_,by change 9%2=1; decide⟩
    dsimp [a,N]
    omega
  have M0 : 16*f-24=m+8 := by dsimp [m]; omega
  have M1 : 16*f-24-8=m := by dsimp [m]; omega
  have Hm : 62≤4*(m*4^A.length)+t := by
    have Q : 1≤4^A.length := Nat.one_le_pow _ _ (by decide)
    have U0 := Nat.mul_le_mul_left m Q
    simp only [Nat.mul_one] at U0
    have B : 224≤m := by dsimp [m]; omega
    omega
  have ml := p7GeoLeftMatchesThin V p0 m j q0 s t A [] (by dsimp [j]; omega) (by dsimp [m]; omega) Hm
  have LL : p6TallChainLeft D.length j (2*(peelEnd p q ws).2-2) (phase6OddSuffix []) D =
      (phase7GeometricThin V p0 b0 a0 xs).L := by
    rw [LA,G,show 2*(f-1+l)-2=2*q0+2 by dsimp [q0]; omega]
    simpa only [D,M0,List.append_nil,U,b0,a0,xs] using ml
  obtain ⟨C,Z⟩ := p7GeoSurvivorCertificate P (16*f-24) x (by omega) (by omega)
  have CH : p6TriadCharge D.length=16*(P-1) := by rw [LA]; rfl
  have CH0 : ClockBudget (p6TriadCharge D.length) R := by rwa [CH]
  have Nv : 16384+4*V=N := by dsimp [V,N]; omega
  have RR : oddRelayFeed (clockSweep (p6TriadCharge D.length) R)=(phase7GeometricThin V p0 b0 a0 xs).R := by
    rw [CH]
    change _ = (phase7GeometricThin V p0 b0 a0 xs).R
    rw [show clockSweep (16*(P-1)) R=p7GeoSpent P (16*f-24) x from Z]
    have U0 := p7GeoRightMatchesThin P (16*f-24) x b0 a0 xs HP (by simpa only [M1] using HR)
    simpa only [M1] using U0
  have QW : 1≤(peelEnd p q ws).2 := by rw [G]; omega
  have Mod : (16384+4*V)%6=4 := by rw [Nv]; exact HM
  have H2 := bP7RestartToB a p q j V p0 b0 a0 ws D R xs
    (p7GeoInsertBudget f x g l U HP HF) B0 (by rw [LR]; decide)
    (p6PrefixBudgetMono 16 88 D (by decide) (p6GeoFeedPrefixBudget (16*f-24) U (by omega)))
    CH0 QW X LL RR Mod h
  have XA := p7AffineHeads_length m A
  have Xt : xs.length=U.length := by simp [xs,XA,UL]
  have T := p7GeoClock P U.length (p6PowLinear U.length) ws.length LW
  rw [LN,LA,LR,Nv,Xt] at H2
  change MacroAt (n+((3456*(1024*P)+38-ws.length)+7+(72*4^7*(P-1)-11*U.length)+
      (16128*(1024*P)+18*U.length+88025330))) _ at H2
  rw [T] at H2
  simpa only [xs,j,show 4*f+g-8-1=4*f+g-9 by omega] using H2

#print axioms bP7RestartGeo
private theorem p7HeadsRecovered (m : Nat) (A : List Nat) (H : 1≤m) :
    (((p7AffineHeads m A).map (·-1)).reverse.map (·+1)).map (fun v => 2*v+1) =
      (p6GeoFeedPrefix m A).reverse := by
  induction A generalizing m with
  | nil => rfl
  | cons s A ih =>
    simp only [p7AffineHeads,p6GeoFeedPrefix,List.map_cons,List.reverse_cons,List.map_append,List.map_nil]
    rw [ih (4*m) (by omega),show m+s-1+1=m+s by omega]

/-- The non-leading words of reset eight have exactly one further
    geometric debit, in the same left-to-right order as reset seven. -/
theorem p7GeoTailWidths (f s t g l : Nat) (A : List Nat) (HF : 16≤f) :
    let m := 16*f-32
    let a0 := m*4^A.length+s-1
    let b0 := 4*(m*4^A.length)+t-62
    let xs := (((p7AffineHeads m A).map (·-1)).reverse++[4*f+g-9,f-1+l-2]).map (·+1)
    (2*b0+125)::(2*a0+3)::xs.map (fun v => 2*v+1) =
       geoWidths (2*f-4) ((t::s::A.reverse)++[g,l]) := by
  let m := 16*f-32
  let P := 4^A.length
  let x := m*P+s
  let y := 4*(m*P)+t
  have P0 : 1≤P := Nat.one_le_pow _ _ (by decide)
  have HM : 224≤m := by dsimp [m]; omega
  have MM : m≤m*P := by simpa using Nat.mul_le_mul_left m P0
  have B : 2*(y-62)+125=2*y+1 := by dsimp [y]; omega
  have C : 2*(x-1)+3=2*x+1 := by dsimp [x]; omega
  have L1 : 2*(4*f+g-9+1)+1=(2*f-4)*4+2*g+1 := by omega
  have L2 : 2*(f-1+l-2+1)+1=(2*f-4)+2*l+1 := by omega
  change (2*(y-62)+125)::(2*(x-1)+3)::
      ((((p7AffineHeads m A).map (·-1)).reverse++[4*f+g-9,f-1+l-2]).map (·+1)).map (fun v => 2*v+1) =_
  rw [B,C]
  simp only [List.map_append,List.map_cons,List.map_nil,p7HeadsRecovered m A (by omega),L1,L2,p6GeoFeedReverse]
  have Q := p6GeoWidthsAppend (2*f-4) (t::s::A.reverse) [g,l]
  have J : (2*f-4)*4^([g,l].length)=2*m := by
    change (2*f-4)*4^2=2*m
    rw [show (4:Nat)^2=16 by decide]
    dsimp [m]
    omega
  rw [J] at Q
  rw [Q]
  have E1 : 4^(A.reverse.length+1)=P*4 := by rw [List.length_reverse,Nat.pow_succ]
  have E2 : 4^A.reverse.length=P := by rw [List.length_reverse]
  simp only [geoWidths,List.length_cons,List.length_nil,Nat.pow_zero,Nat.mul_one,Nat.zero_add,
    List.cons_append,E1,E2,show (4:Nat)^1=4 by decide]
  have J1 : 2*y+1=2*m*(P*4)+2*t+1 := by
    dsimp only [y]
    rw [Nat.mul_add]
    have K : 2*(4*(m*P))=2*m*(P*4) := by ac_rfl
    rw [K]
  have J2 : 2*x+1=2*m*P+2*s+1 := by dsimp [x]; rw [Nat.mul_add,←Nat.mul_assoc]
  rw [J1,J2]

#print axioms p7GeoTailWidths
/-- Exact ordinary reset-seven frame, with the inherited geometric reserve. -/
def phase7Restart (f x g l s t : Nat) (A : List Nat) : Config :=
  let U := A++[s,t]
  let P := arcPow U
  ⟨.mBR,(.W,2*(32768*P+1391619)+3)::(.Z,1)::
        (.W,2*(122880*P-440626)+3)::(.Z,1)::(.W,2*(14336*P-17402)+3)::
        peelLeft [(.Z,1),(.W,1),(.O,1)] (p7GeoPeel P f x g l U),[(.O,0)]⟩

set_option maxRecDepth 32768 in
/-- Finish the ordinary D4 return from reset seven, including the
    W40/W8 connector, both F recharge periods, and the closing sweeps.
    The oldest width must fund the ordinary recharge. -/
theorem bP7RestartGeoToD2 {n : Nat} (f x g l s t : Nat) (A : List Nat)
    (HF : 16≤f)
    (HR : let P := arcPow (A++[s,t]); let N := 1024*P
      64*P+(122*N-767210)/6+N≤(16*f-32)*P+x+1434)
    (HM : (1024*arcPow (A++[s,t]))%6=4)
    (h : MacroAt n (phase7Restart f x g l s t A)) :
    let U := A++[s,t]
    let P := arcPow U
    let N := 1024*P
    let m := 16*f-32
    let p0 := m*P+x+1433-(122*N-767210)/6-N
    let X := p0+1-64*P
    MacroAt (n+(20826*N+18*U.length+86846080))
      ⟨.mEL,(.O,2)::(.W,1179136*P+4824758)::(.Z,1)::
        passWidthStack ((2*X+1)::geoWidths (2*(f-6)) ((t::s::A.reverse)++[g,l])) passBase,
      [(.W,1),(.O,1),(.W,4096*P-1),(.O,1),(.W,9)]⟩ := by
  let U := A++[s,t]
  let P := arcPow U
  let N := 1024*P
  let m := 16*f-32
  let J := (122*N-767210)/6
  let p0 := m*P+x+1433-J-N
  let X := p0+1-64*P
  let R := A.reverse++[g,l]
  let S := geoSlack (f-6) R
  let y := (f-6)*4^(R.length+1)+t
  let z := (f-6)*4^R.length+s
  have Ppos : 1≤P := Nat.one_le_pow _ _ (by decide)
  have B : J+N≤m*P+x+1433 := by
    change 64*P+J+N≤m*P+x+1434 at HR
    omega
  have H := bP7RestartGeo f x g l s t A HF B HM h
  have PP : p0+J+N=m*P+x+1433 := by
    change (m*P+x+1433-J-N)+J+N=_
    have Q := Nat.sub_add_cancel B
    omega
  have E : 2*p0+3=128*P+2*X+1 := by
    change 64*P+J+N≤m*P+x+1434 at HR
    dsimp only [X]
    omega
  have G := p7GeoTailWidths f s t g l A HF
  have LR : R.length=U.length := by simp [R,U]
  have LS : S.length=U.length := (geoSlack_length _ _).trans LR
  have PS : arcPow S=P := by unfold arcPow P; rw [LS]; rfl
  have LY : geoSlack (f-6) ((t::s::A.reverse)++[g,l])=y::z::S := rfl
  have F0 : geoWidths 8 (y::z::S)=geoWidths (2*f-4) ((t::s::A.reverse)++[g,l]) := by
    rw [←LY,geoWidths_slack,show 8+2*(f-6)=2*f-4 by omega]
  have F1 : geoWidths 0 (y::z::S)=geoWidths (2*(f-6)) ((t::s::A.reverse)++[g,l]) := by
    rw [←LY,geoWidths_slack,Nat.zero_add]
  have H0 : MacroAt (n+(20736*N+6*U.length+86845722))
      ⟨.mBR,passWidthStack
        ((1179648*arcPow S+4824759)::(128*arcPow S+2*X+1)::geoWidths 8 (y::z::S))
        passBase,[(.O,0)]⟩ := by
    rw [PS,F0,←E,←G,show 1179648*P=1152*N by dsimp [N]; rw [←Nat.mul_assoc]]
    exact H
  have H1 := bDFourRechargeToD2 X y z S H0
  rw [PS,LS,F1] at H1
  have T : n+(20736*N+6*U.length+86845722)+(92160*P+12*U.length+358)=
      n+(20826*N+18*U.length+86846080) := by
    dsimp [N]
    rw [←Nat.mul_assoc 20736,←Nat.mul_assoc 20826]
    omega
  rwa [T] at H1

#print axioms bP7RestartGeoToD2
/-- Stored form of the modeled reset-seven packet; the visible
    widths are one greater than these stored clock coordinates. -/
theorem phase7Restart_stack (f x g l s t : Nat) (A : List Nat) (hf : 16≤f) :
    let U := A++[s,t]
    let P := arcPow U
    phase7Restart f x g l s t A =
      ⟨.mBR,passWidthStack
        ([65536*P+2783241,245760*P-881249,28672*P-34801,9216*P-317,256*P-25]++
          geoWidths (2*f) ((x::U.reverse)++[g,l])) passBase,[(.O,0)]⟩ := by
  let U := A++[s,t]
  let P := arcPow U
  have H : 16≤P := by
    change 16≤4^U.length
    have L : U.length=A.length+2 := by simp [U]
    rw [L,Nat.pow_add,show 4^2=16 by decide]
    exact Nat.le_trans (by decide : 16≤1*16)
      (Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by decide)))
  have K := geoWidths_peelLeft f ((x::U.reverse)++[g,l]) passBase (by omega)
  have J1 : 2*(32768*P+1391619)+3=65536*P+2783241 := by omega
  have J2 : 2*(122880*P-440626)+3=245760*P-881249 := by
    rw [←show 2*122880=245760 by decide,Nat.mul_assoc]
    exact p6HalfNormalize (122880*P) 440626 881249
      (Nat.le_trans (by decide : 440626≤122880*16) (Nat.mul_le_mul_left _ H)) (by decide)
  have J3 : 2*(14336*P-17402)+3=28672*P-34801 := by
    rw [←show 2*14336=28672 by decide,Nat.mul_assoc]
    exact p6HalfNormalize (14336*P) 17402 34801
      (Nat.le_trans (by decide : 17402≤14336*16) (Nat.mul_le_mul_left _ H)) (by decide)
  have J4 : 2*(4608*P-160)+3=9216*P-317 := by omega
  have J5 : 2*(128*P-14)+3=256*P-25 := by omega
  have K0 : peelLeft [(.Z,1),(.W,1),(.O,1)] (geoArgs f ((x::U.reverse)++[g,l])) =
      (.Z,1)::passWidthStack (geoWidths (2*f) ((x::U.reverse)++[g,l])) passBase := K.symm
  change (⟨.mBR,(.W,2*(32768*P+1391619)+3)::(.Z,1)::
      (.W,2*(122880*P-440626)+3)::(.Z,1)::(.W,2*(14336*P-17402)+3)::
      peelLeft [(.Z,1),(.W,1),(.O,1)] (p7GeoPeel P f x g l U),[(.O,0)]⟩ : Config) = _
  simp only [p7GeoPeel,peelLeft,J1,J2,J3,J4,J5]
  rw [K0]
  rfl

#print axioms phase7Restart_stack
private theorem p7PowFourMod (k : Nat) : 4^(k+1)%6=4 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

/-- All seventh-restart scales at the stated depth are admissible
    for the integer recharge subdivision. -/
theorem p7RestartScaleMod (s t : Nat) (A : List Nat) :
    (1024*arcPow (A++[s,t]))%6=4 := by
  have E : (A++[s,t]).length=(A.length+1)+1 := by simp [Nat.add_assoc]
  unfold arcPow
  rw [E,Nat.mul_mod,p7PowFourMod]

#print axioms p7RestartScaleMod
