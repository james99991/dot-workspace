section
set_option linter.unusedSimpArgs false
macro "h452_normal_literal" : tactic =>
  `(tactic| first
      | core_step
      | (simp [stepMacro,pushOL,pushWL,pushZ1L,pushZL,pushOR,pushZ1R,pushWR,
          push01PairsR,repZOR,tailOL,tailWL,tailZL,tailOR,tailZR,tailWR,
          Nat.add_mod,Nat.mul_mod,Nat.add_assoc] <;> first
            | omega
            | (split <;> simp only [List.cons.injEq,Prod.mk.injEq,and_true,true_and,Nat.reduceAdd] <;> omega)))
theorem bH452NormalizeRelay13 {n : Nat} (a b c p : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+4)::(.O,0)::(.W,2*b+4)::(.Z,1)::(.W,2*c+5)::T,(.W,2*p+2)::(.O,1)::R⟩) :
    MacroAt (n+13) ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::(.W,2*b+5)::(.O,0)::(.W,2*c+4)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,1)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+4)::(.O,0)::(.W,2*b+4)::(.Z,1)::(.W,2*c+5)::T,(.O,2)::(.W,2*p+1)::(.O,1)::R⟩ := .next H0 (by h452_normal_literal)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+4)::(.O,0)::(.W,2*b+4)::(.Z,1)::(.W,2*c+5)::T,(.W,0)::(.O,1)::(.W,2*p+1)::(.O,1)::R⟩ := .next H1 (by h452_normal_literal)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,0)::(.W,2*b+4)::(.Z,1)::(.W,2*c+5)::T,(.W,2*a+5)::(.O,1)::(.W,2*p+1)::(.O,1)::R⟩ := .next H2 (by h452_normal_literal)
  have H4 : MacroAt (n+4) ⟨.mEL,(.Z,1)::(.W,2*c+5)::T,(.W,2*b+4)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::(.O,1)::R⟩ := .next H3 (by h452_normal_literal)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*c+5)::T,(.O,0)::(.W,2*b+4)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::(.O,1)::R⟩ := .next H4 (by h452_normal_literal)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*c+5)::T,(.Z,0)::(.W,2*b+4)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::(.O,1)::R⟩ := .next H5 (by h452_normal_literal)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*c+4)::T,(.O,0)::(.Z,0)::(.W,2*b+4)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::(.O,1)::R⟩ := .next H6 (by h452_normal_literal)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*c+4)::T,(.W,2*b+4)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::(.O,1)::R⟩ := .next H7 (by h452_normal_literal)
  have H9 : MacroAt (n+9) ⟨.mBR,(.W,2*b+5)::(.O,0)::(.W,2*c+4)::T,(.O,0)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::(.O,1)::R⟩ := .next H8 (by h452_normal_literal)
  have H10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*b+5)::(.O,0)::(.W,2*c+4)::T,(.W,2*a+5)::(.O,1)::(.W,2*p+1)::(.O,1)::R⟩ := .next H9 (by h452_normal_literal)
  have H11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,2*a+5)::(.Z,0)::(.W,2*b+5)::(.O,0)::(.W,2*c+4)::T,(.O,1)::(.W,2*p+1)::(.O,1)::R⟩ := .next H10 (by h452_normal_literal)
  have H12 : MacroAt (n+12) ⟨.mFL,(.O,0)::(.W,2*a+5)::(.Z,0)::(.W,2*b+5)::(.O,0)::(.W,2*c+4)::T,(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,1)::R⟩ := .next H11 (by h452_normal_literal)
  exact .next H12 (by h452_normal_literal)

#print axioms bH452NormalizeRelay13

theorem bH452NormalizeOpening {n : Nat} (a b p : Nat) (T : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mEL,(.O,1)::(.W,2*a+3)::(.O,0)::(.W,2*b+4)::T,(.W,1)::(.O,1)::(.W,2*p+1)::(.O,1)::(.W,9)::[]⟩) :
    MacroAt (n+4) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.O,0)::(.W,2*b+4)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,1)::(.W,9)::[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+3)::(.O,0)::(.W,2*b+4)::T,(.W,1)::(.O,1)::(.W,2*p+1)::(.O,1)::(.W,9)::[]⟩ := .next H0 (by h452_normal_literal)
  have H2 : MacroAt (n+2) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a+3)::(.O,0)::(.W,2*b+4)::T,(.O,1)::(.W,2*p+1)::(.O,1)::(.W,9)::[]⟩ := .next H1 (by h452_normal_literal)
  have H3 : MacroAt (n+3) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a+3)::(.O,0)::(.W,2*b+4)::T,(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,1)::(.W,9)::[]⟩ := .next H2 (by h452_normal_literal)
  exact .next H3 (by h452_normal_literal)

#print axioms bH452NormalizeOpening

end
section
theorem bH452NormalizePair {n : Nat} (a b c p : Nat) (R : List Nat)
    (T : List (TokL × Nat)) (N : R≠[]) (B : ClockBudget 6 (p::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.O,0)::(.W,2*b+4)::(.Z,1)::(.W,2*c+5)::T,
      oddRelayFeed (p::R)⟩) :
    MacroAt (n+shortCount R.length+13+coreCount R.length+18)
      ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c+4)::T,
        oddRelayFeed ((2*a+3)::clockSweep 6 (p::R))⟩ := by
  let L := (.O,0)::(.W,2*b+4)::(.Z,1)::(.W,2*c+5)::T
  let E := clockSweep 2 (p::R)
  have PE : p%2=1 ∧ 7≤p := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h U => exact ⟨B.1,B.2.1⟩
  have E2 : E=(p-2)::clockSweep 8 R := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h U => rfl
  have E6 : clockSweep 6 (p::R)=(p-6)::clockSweep 24 R := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h U => rfl
  have A1 := bBuriedFloorShortCore (2*a+3) p R L (clockBudgetMono (by decide : 2≤6) _ B) H
  change MacroAt (n+shortCount R.length) ⟨.mBR,(.O,1)::(.W,2*a+4)::L,dTwoBuriedCoreOutput E⟩ at A1
  rw [E2] at A1
  have HT : ClockBudget 4 ((p-2)::clockSweep 8 R) := by
    have C := clockBudgetSweep 2 4 (p::R) (by decide) B
    change ClockBudget 4 E at C
    rwa [E2] at C
  have U1 : MacroAt (n+shortCount R.length+13)
      ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::(.W,2*b+5)::(.O,0)::(.W,2*c+4)::T,
        oddRelayFeed ((p-2)::clockSweep 8 R)⟩ := by
    cases J : clockSweep 8 R with
    | nil =>
      have LEN := clockSweep_length 8 R
      rw [J] at LEN
      exact (N (List.length_eq_zero_iff.mp LEN.symm)).elim
    | cons e U =>
      have P1 : 2*((p-3)/2)+1=p-2 := by omega
      have P2 : 2*((p-3)/2)+2=p-2+1 := by omega
      have C := bH452NormalizeRelay13 a b c ((p-3)/2) T ((.W,e)::corePack U) (by
        simpa [L,J,P1,P2,dTwoBuriedCoreOutput,corePack,Nat.mul_add,Nat.add_assoc] using A1)
      simpa [J,P1,oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc] using C
  have A2 := bBuriedFloorTallCore (2*a+2) (p-2) (clockSweep 8 R)
      ((.Z,0)::(.W,2*b+5)::(.O,0)::(.W,2*c+4)::T) HT U1
  have E' : clockSweep 4 ((p-2)::clockSweep 8 R)=clockSweep 6 (p::R) := by
    rw [←E2,clockSweep_add]
  rw [E',E6,clockSweep_length] at A2
  rw [E6]
  cases J : clockSweep 24 R with
  | nil =>
    have LEN := clockSweep_length 24 R
    rw [J] at LEN
    exact (N (List.length_eq_zero_iff.mp LEN.symm)).elim
  | cons e U =>
    have P1 : 2*((p-7)/2)+1=p-6 := by omega
    have P2 : 2*((p-7)/2)+2=p-6+1 := by omega
    have C := bBuriedFloorLink6 a (b+1) ((p-7)/2) ((.O,0)::(.W,2*c+4)::T) ((.W,e)::corePack U) (by
      simpa [J,P1,P2,dTwoBuriedCoreOutput,corePack,Nat.mul_add,Nat.add_assoc] using A2)
    simpa [J,P1,oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc] using C


#print axioms bH452NormalizePair
end

section
def h452NormalizeStripLeft (a b : Nat) (W : List Nat) (T : List (TokL × Nat)) :=
  (.O,2)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.O,0)::(.W,2*b+4)::
    W.foldr (fun q U => (.Z,1)::(.W,2*q+5)::U) T

def h452NormalizeStripBudget : Nat → Nat → List Nat → List Nat → Prop
  | _,_,[],_ => True
  | a,b,c::S,R =>
      ClockBudget 6 R ∧ h452NormalizeStripBudget b c S ((2*a+3)::clockSweep 6 R)

def h452NormalizeStripResult : Nat → Nat → List Nat → List Nat → Nat × Nat × List Nat × Nat
  | a,b,[],R => (a,b,R,0)
  | a,b,c::S,R =>
      let (x,y,V,t) := h452NormalizeStripResult b c S ((2*a+3)::clockSweep 6 R)
      (x,y,V,shortCount (R.length-1)+13+coreCount (R.length-1)+18+t)

/-- The first normalization sweep is not the previous O2 band:
each pair has a thirteen-step relay, followed by its tall turn. -/
theorem bH452NormalizeStrip {n : Nat} (a b : Nat) (W R : List Nat)
    (T : List (TokL × Nat)) (LR : 2≤R.length) (B : h452NormalizeStripBudget a b W R)
    (H : MacroAt n ⟨.mBR,h452NormalizeStripLeft a b W T,oddRelayFeed R⟩) :
    let (a',b',S,t) := h452NormalizeStripResult a b W R
    MacroAt (n+t) ⟨.mBR,h452NormalizeStripLeft a' b' [] T,oddRelayFeed S⟩ := by
  induction W generalizing n a b R with
  | nil => exact H
  | cons c W ih =>
    cases R with
    | nil => simp at LR
    | cons h R =>
      obtain ⟨V,Z⟩ := B
      have N : R≠[] := by intro E; simp [E] at LR
      let S := (2*a+3)::clockSweep 6 (h::R)
      have LS : 2≤S.length := by simp [S]
      have C := bH452NormalizePair a b c h R
        (W.foldr (fun q U => (.Z,1)::(.W,2*q+5)::U) T) N V H
      have D := ih b c S LS Z C
      cases ZR : h452NormalizeStripResult b c W S with
      | mk x B =>
        cases B with
        | mk y B =>
          cases B with
          | mk V t =>
            rw [ZR] at D
            change (let (u,v,L,k) := h452NormalizeStripResult b c W S; MacroAt (n+(shortCount ((h::R).length-1)+
              13+coreCount ((h::R).length-1)+18+k)) _) 
            rw [ZR]
            simpa only [List.length_cons,Nat.add_sub_cancel,Nat.add_assoc] using D

theorem h452NormalizeStripClock (a b : Nat) (W R : List Nat) (L : 2≤R.length) :
    let (_,_,S,t) := h452NormalizeStripResult a b W R
    S.length=R.length+W.length ∧
    t+W.length+9*4^R.length=9*4^(R.length+W.length) := by
  induction W generalizing a b R with
  | nil => simp [h452NormalizeStripResult]
  | cons c W ih =>
    let S := (2*a+3)::clockSweep 6 R
    have LS : S.length=R.length+1 := by simp [S,Nat.add_comm]
    have L2 : 2≤S.length := by omega
    have I := ih b c S L2
    cases C : h452NormalizeStripResult b c W S with
    | mk x B =>
      cases B with
      | mk y B =>
        cases B with
        | mk V t =>
          rw [C] at I
          obtain ⟨Q,E⟩ := I
          let r := R.length-1
          have ER : r+1=R.length := by dsimp [r]; omega
          have EC : shortCount r+13+coreCount r+18+1=27*4^R.length := by
            have A := shortCount_formula r
            have B := coreCount_formula r
            rw [←ER,Nat.pow_succ]
            omega
          have P : 9*4^S.length=36*4^R.length := by rw [LS,Nat.pow_succ]; omega
          have P1 : S.length+W.length=R.length+(c::W).length := by simp only [LS,List.length_cons]; omega
          rw [P,P1] at E
          rw [P1] at Q
          change (let (_,_,L,k) := h452NormalizeStripResult b c W S;
            L.length=R.length+(c::W).length ∧
            shortCount r+13+coreCount r+18+k+(c::W).length+9*4^R.length=9*4^(R.length+(c::W).length))
          rw [C]
          simp only [List.length_cons] at E ⊢
          exact ⟨Q,by omega⟩

#print axioms bH452NormalizeStrip
#print axioms h452NormalizeStripClock
end
section
theorem h452NormalizeStripBudgetIff (a b : Nat) (W R : List Nat) :
    h452NormalizeStripBudget a b W R ↔ postPeelO2Budget a ((b::W).take W.length) R := by
  induction W generalizing a b R with
  | nil => rfl
  | cons c W ih =>
    change (ClockBudget 6 R ∧ h452NormalizeStripBudget b c W ((2*a+3)::clockSweep 6 R)) ↔
      (ClockBudget 6 R ∧ postPeelO2Budget b ((c::W).take W.length) ((2*a+3)::clockSweep 6 R))
    rw [ih]

theorem bH452NormalizeOpeningThroughStrip {n : Nat} (a b p : Nat) (W : List Nat)
    (T : List (TokL × Nat))
    (B : h452NormalizeStripBudget a b W [2*p+1,9])
    (H : MacroAt n ⟨.mEL,(.O,1)::(.W,2*a+3)::(.O,0)::(.W,2*b+4)::
          W.foldr (fun q U => (.Z,1)::(.W,2*q+5)::U) T,
        [(.W,1),(.O,1),(.W,2*p+1),(.O,1),(.W,9)]⟩) :
    let (a',b',R,t) := h452NormalizeStripResult a b W [2*p+1,9]
    MacroAt (n+4+t) ⟨.mBR,h452NormalizeStripLeft a' b' [] T,oddRelayFeed R⟩ := by
  have K := bH452NormalizeOpening a b p _ H
  exact bH452NormalizeStrip a b W [2*p+1,9] T (Nat.le_refl 2) B K
#print axioms h452NormalizeStripBudgetIff
#print axioms bH452NormalizeOpeningThroughStrip
end
section
theorem bH452NormalizeThinAvoid27 {n : Nat} (a b p q r u c : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+8)::(.O,0)::(.W,2*b+8)::(.Z,1)::(.W,2*c+7)::T,(.W,2*p+8)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩) :
    MacroAt (n+27) ⟨.mBR,(.O,2)::(.W,2*q+7)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+8)::(.O,0)::(.W,2*b+8)::(.Z,1)::(.W,2*c+7)::T,(.O,2)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H0 (by h452_normal_literal)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+8)::(.O,0)::(.W,2*b+8)::(.Z,1)::(.W,2*c+7)::T,(.W,0)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H1 (by h452_normal_literal)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,0)::(.W,2*b+8)::(.Z,1)::(.W,2*c+7)::T,(.W,2*a+9)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H2 (by h452_normal_literal)
  have H4 : MacroAt (n+4) ⟨.mEL,(.Z,1)::(.W,2*c+7)::T,(.W,2*b+8)::(.Z,0)::(.W,2*a+9)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H3 (by h452_normal_literal)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*c+7)::T,(.O,0)::(.W,2*b+8)::(.Z,0)::(.W,2*a+9)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H4 (by h452_normal_literal)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*c+7)::T,(.Z,0)::(.W,2*b+8)::(.Z,0)::(.W,2*a+9)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H5 (by h452_normal_literal)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*c+6)::T,(.O,0)::(.Z,0)::(.W,2*b+8)::(.Z,0)::(.W,2*a+9)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H6 (by h452_normal_literal)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*c+6)::T,(.W,2*b+8)::(.Z,0)::(.W,2*a+9)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H7 (by h452_normal_literal)
  have H9 : MacroAt (n+9) ⟨.mBR,(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,0)::(.Z,0)::(.W,2*a+9)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H8 (by h452_normal_literal)
  have H10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.W,2*a+9)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H9 (by h452_normal_literal)
  have H11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,2*a+9)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H10 (by h452_normal_literal)
  have H12 : MacroAt (n+12) ⟨.mFL,(.O,0)::(.W,2*a+9)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.Z,0)::(.O,0)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H11 (by h452_normal_literal)
  have H13 : MacroAt (n+13) ⟨.mBR,(.O,2)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H12 (by h452_normal_literal)
  have H14 : MacroAt (n+14) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,0)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H13 (by h452_normal_literal)
  have H15 : MacroAt (n+15) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.Z,0)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H14 (by h452_normal_literal)
  have H16 : MacroAt (n+16) ⟨.mBR,(.O,3)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,0)::(.Z,0)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H15 (by h452_normal_literal)
  have H17 : MacroAt (n+17) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H16 (by h452_normal_literal)
  have H18 : MacroAt (n+18) ⟨.mAR,(.O,0)::(.W,2*p+8)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H17 (by h452_normal_literal)
  have H19 : MacroAt (n+19) ⟨.mFL,(.O,0)::(.W,2*p+8)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.Z,0)::(.O,0)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H18 (by h452_normal_literal)
  have H20 : MacroAt (n+20) ⟨.mBR,(.O,2)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H19 (by h452_normal_literal)
  have H21 : MacroAt (n+21) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,0)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H20 (by h452_normal_literal)
  have H22 : MacroAt (n+22) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.Z,0)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H21 (by h452_normal_literal)
  have H23 : MacroAt (n+23) ⟨.mBR,(.O,3)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,0)::(.Z,0)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H22 (by h452_normal_literal)
  have H24 : MacroAt (n+24) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H23 (by h452_normal_literal)
  have H25 : MacroAt (n+25) ⟨.mAR,(.O,0)::(.W,2*q+8)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H24 (by h452_normal_literal)
  have H26 : MacroAt (n+26) ⟨.mFL,(.O,0)::(.W,2*q+8)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.Z,0)::(.O,0)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H25 (by h452_normal_literal)
  exact .next H26 (by h452_normal_literal)

#print axioms bH452NormalizeThinAvoid27

end
section
/-- The incomplete normalization pair does not need its failed tall guard.
After the short core, a different literal relay consumes the first
two right words and exposes the next ordinary tall entrance. -/
theorem bH452NormalizeShortThroughThin27 {n : Nat} (a b p q r u c : Nat)
    (T : List (TokL × Nat)) (R : List Nat) (N : R≠[])
    (B : ClockBudget 2 ((2*p+9)::(2*q+15)::(2*r+39)::(2*u+135)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a+7)::(.O,0)::
          (.W,2*b+8)::(.Z,1)::(.W,2*c+7)::T,
        oddRelayFeed ((2*p+9)::(2*q+15)::(2*r+39)::(2*u+135)::R)⟩) :
    MacroAt (n+shortCount (R.length+3)+27)
      ⟨.mBR,(.O,2)::(.W,2*q+7)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::
          (.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,
        oddRelayFeed ((2*r+7)::(2*u+7)::clockSweep 512 R)⟩ := by
  let L : List (TokL × Nat) := (.O,0)::(.W,2*b+8)::(.Z,1)::(.W,2*c+7)::T
  let V := (2*q+15)::(2*r+39)::(2*u+135)::R
  let U := (2*p+9)::V
  have C := bBuriedFloorShortCore (2*a+7) (2*p+9) V L B H
  have G : clockSweep 2 U=(2*p+7)::(2*q+7)::(2*r+7)::(2*u+7)::clockSweep 512 R := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h R => simp only [U,V,clockSweep,Nat.reduceMul,List.cons.injEq,and_true,true_and] <;> omega
  change MacroAt (n+shortCount V.length)
    ⟨.mBR,(.O,1)::(.W,2*a+8)::L,dTwoBuriedCoreOutput (clockSweep 2 U)⟩ at C
  rw [G] at C
  have F := bH452NormalizeThinAvoid27 a b p q r u c T (corePack (clockSweep 512 R)) (by
    simpa only [L,dTwoBuriedCoreOutput,corePack] using C)
  simpa only [V,List.length_cons,Nat.add_assoc,oddRelayFeed,corePack] using F
#print axioms bH452NormalizeShortThroughThin27
end
section
/-- The pull phase does not scramble the payload. On returning to the
left, its rail addresses are the old right addresses in reverse order,
the two carry registers, and then the original left widths. -/
theorem h452PostBandPullReverse (a c : Nat) (R W : List Nat) :
    let (b,d,S) := h452PostBandPullLogical a c R W
    ((b-1)::(d-1)::S).reverse=R.reverse++[c-1,a-1]++W := by
  induction W generalizing a c R with
  | nil => simp [h452PostBandPullLogical,List.reverse_cons,List.append_assoc]
  | cons w W ih =>
    change (let (u,v,L) := h452PostBandPullLogical (w+1) a ((c-1)::R) W;
      ((u-1)::(v-1)::L).reverse=R.reverse++[c-1,a-1]++w::W)
    simpa [List.reverse_cons,List.append_assoc] using ih (w+1) a ((c-1)::R)

theorem bH452PostBandReturnExact {n : Nat} (a c p q z : Nat) (W R U : List Nat)
    (A : 1≤a) (B : 1≤c) (N : R≠[])
    (E : R.reverse++[c-1,a-1]++W=p::q::z::U)
    (H : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+1)::
      h452PostBandPullSlots W [(.Z,0),(.W,0),(.Z,0),(.O,0)],
      (.W,2*c+2)::corePack (h452PostBandOddSlots R)⟩) :
    MacroAt (n+18*W.length+229+7*R.length)
      ⟨.mEL,(.O,1)::(.W,2*q+1)::(.O,0)::(.W,2*z+2)::(.Z,1)::
        h452PostBandTurnStack U [(.W,1),(.O,1)],
        [(.W,1),(.O,1),(.W,2*p+1),(.O,1),(.W,9)]⟩ := by
  have C := bH452PostBandPullLogicalAll a c W R [(.Z,0),(.W,0),(.Z,0),(.O,0)] A B N H
  have F := h452PostBandPullReverse a c R W
  cases V : h452PostBandPullLogical a c R W with
  | mk b P =>
    cases P with
    | mk d S =>
      rw [V] at C F
      obtain ⟨BH,DH,LS,HH⟩ := C
      have AD : 2*(b-1)+3=2*b+1 := by omega
      have BD : 2*(d-1)+4=2*d+2 := by omega
      have G := bH452PostBandLast11ToDonor (b-1) (d-1) p q z S U (F.trans E) (by
        simpa only [AD,BD,h452PostBandOddSlots] using HH)
      rw [show n+11*W.length+229+7*S.length=n+18*W.length+229+7*R.length by omega] at G
      exact G
#print axioms h452PostBandPullReverse
#print axioms bH452PostBandReturnExact
end
