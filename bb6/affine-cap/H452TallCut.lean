import H452LateBase

namespace BB6.H452

/-- At a nonterminal tall core, reaching the fourth recursive call
requires the budget for three complete children, not four. The fourth
entry tape and the exact clock are exposed without assuming it succeeds. -/
theorem h452TallEnterFourth {n : Nat} (a b c : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : ClockBudget 12 (c::R))
    (H : MacroAt n
      ⟨.mBR,(.O,2)::(.W,a+2)::T,
       (.O,0)::(.Z,0)::(.O,0)::(.W,2*b+5)::corePack (c::R)⟩) :
    ∃ c3 S3, clockSweep 12 (c::R)=c3::S3 ∧
      MacroAt (n+46+3*coreCount R.length)
        ⟨.mBR,(.O,2)::(.W,2*b+2)::(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,
          (.O,0)::(.Z,0)::(.O,0)::(.W,c3)::corePack S3⟩ := by
  obtain ⟨c1,S1,E1,P1⟩ := corePlanOfBudget c R (clockBudgetMono (by decide : 4≤12) _ B)
  have L1 : S1.length=R.length := by
    have H := clockSweep_length 4 (c::R)
    rw [E1] at H
    simpa using H
  have B1 := clockBudgetSweep 4 8 (c::R) (by decide) B
  rw [E1] at B1
  obtain ⟨c2,S2,E2,P2⟩ := corePlanOfBudget c1 S1 (clockBudgetMono (by decide : 4≤8) _ B1)
  have L2 : S2.length=R.length := by
    have H := clockSweep_length 4 (c1::S1)
    rw [E2] at H
    simpa [L1] using H
  have B2 := clockBudgetSweep 4 4 (c1::S1) (by decide) B1
  rw [E2] at B2
  obtain ⟨c3,S3,E3,P3⟩ := corePlanOfBudget c2 S2 B2
  obtain ⟨h0,_,_⟩ := coreEnter a b T ((.W,c)::corePack R) H
  obtain ⟨h1,_,_⟩ := P1.runWithNoEThree (2*b+3) _ ((.O,1)::(.W,a+2)::T) h0
  obtain ⟨h2,_,_⟩ := coreTurn (b+2) c1 (a+2) T (corePack S1) h1
  obtain ⟨h3,_,_⟩ := P2.runWithNoEThree (2*b+2) _ ((.Z,0)::(.W,a+2)::T) h2
  obtain ⟨h4,_,_⟩ := coreMiddle a b c2 T (corePack S2) h3
  obtain ⟨h5,_,_⟩ := P3.runWithNoEThree (2*b+1) _ ((.O,1)::(.W,0)::(.Z,0)::(.W,a)::T) h4
  obtain ⟨h6,_,_⟩ := coreTurn (b+1) c3 0 ((.Z,0)::(.W,a)::T) (corePack S3) h5
  refine ⟨c3,S3,?_,?_⟩
  · have E12 : clockSweep 8 (c::R) = c2::S2 := by
      change clockSweep (4+4) (c::R)=c2::S2
      rw [←clockSweep_add,E1,E2]
    change clockSweep (8+4) (c::R)=c3::S3
    rw [←clockSweep_add,E12,E3]
  · have ht : n+7+coreCount R.length+7+coreCount S1.length+25+coreCount S2.length+7 =
       n+46+3*coreCount R.length := by rw [L1,L2]; omega
    exact ht ▸ h6

/-- The first child entry is just the literal seven-step opening. -/
theorem h452TallEnterFirst {n : Nat} (a b c : Nat) (R : List Nat) (T : List (TokL × Nat))
    (H : MacroAt n
      ⟨.mBR,(.O,2)::(.W,a+2)::T,
       (.O,0)::(.Z,0)::(.O,0)::(.W,2*b+5)::corePack (c::R)⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+5)::(.O,1)::(.W,a+2)::T,
          (.O,0)::(.Z,0)::(.O,0)::(.W,c)::corePack R⟩ :=
  (coreEnter a b T ((.W,c)::corePack R) H).1

theorem h452TallEnterSecond {n : Nat} (a b c : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : ClockBudget 4 (c::R))
    (H : MacroAt n
      ⟨.mBR,(.O,2)::(.W,a+2)::T,
       (.O,0)::(.Z,0)::(.O,0)::(.W,2*b+5)::corePack (c::R)⟩) :
    ∃ c1 S1, clockSweep 4 (c::R)=c1::S1 ∧
      MacroAt (n+14+coreCount R.length)
        ⟨.mBR,(.O,2)::(.W,2*b+4)::(.Z,0)::(.W,a+2)::T,
          (.O,0)::(.Z,0)::(.O,0)::(.W,c1)::corePack S1⟩ := by
  obtain ⟨c1,S1,E1,P1⟩ := corePlanOfBudget c R B
  have h0 := h452TallEnterFirst a b c R T H
  obtain ⟨h1,_,_⟩ := P1.runWithNoEThree (2*b+3) _ ((.O,1)::(.W,a+2)::T) h0
  obtain ⟨h2,_,_⟩ := coreTurn (b+2) c1 (a+2) T (corePack S1) h1
  have ht : n+7+coreCount R.length+7=n+14+coreCount R.length := by omega
  exact ⟨c1,S1,E1,ht ▸ h2⟩

theorem h452TallEnterThird {n : Nat} (a b c : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : ClockBudget 8 (c::R))
    (H : MacroAt n
      ⟨.mBR,(.O,2)::(.W,a+2)::T,
       (.O,0)::(.Z,0)::(.O,0)::(.W,2*b+5)::corePack (c::R)⟩) :
    ∃ c2 S2, clockSweep 8 (c::R)=c2::S2 ∧
      MacroAt (n+39+2*coreCount R.length)
        ⟨.mBR,(.O,2)::(.W,2*b+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,
          (.O,0)::(.Z,0)::(.O,0)::(.W,c2)::corePack S2⟩ := by
  obtain ⟨c1,S1,E1,H1⟩ := h452TallEnterSecond a b c R T
    (clockBudgetMono (by decide : 4≤8) _ B) H
  have L1 : S1.length=R.length := by
    have H := clockSweep_length 4 (c::R)
    rw [E1] at H
    simpa using H
  have B1 := clockBudgetSweep 4 4 (c::R) (by decide) B
  rw [E1] at B1
  obtain ⟨c2,S2,E2,P2⟩ := corePlanOfBudget c1 S1 B1
  obtain ⟨h2,_,_⟩ := P2.runWithNoEThree (2*b+2) _ ((.Z,0)::(.W,a+2)::T) H1
  obtain ⟨h3,_,_⟩ := coreMiddle a b c2 T (corePack S2) h2
  have ht : n+14+coreCount R.length+coreCount S1.length+25 = n+39+2*coreCount R.length := by
    rw [L1]
    omega
  refine ⟨c2,S2,?_,ht ▸ h3⟩
  change clockSweep (4+4) (c::R)=c2::S2
  rw [←clockSweep_add,E1,E2]

#print axioms h452TallEnterFirst
#print axioms h452TallEnterSecond
#print axioms h452TallEnterThird

structure TallCutEntry where
  time : Nat
  a : Nat
  head : Nat
  rails : List Nat
  suffix : List (TokL × Nat)
  deriving DecidableEq

def TallCutEntry.config (p : TallCutEntry) : Config :=
  ⟨.mBR,(.O,2)::(.W,p.a+2)::p.suffix,
    (.O,0)::(.Z,0)::(.O,0)::(.W,p.head)::corePack p.rails⟩

def TallCutEntry.checkFourth (p : TallCutEntry) : Bool :=
  decide (5≤p.head ∧ p.head%2=1) && checkClockBudgetAged 12 p.rails

def TallCutEntry.nextFourth (p : TallCutEntry) : Option TallCutEntry :=
  if p.checkFourth then
    match clockSweep 12 p.rails with
    | c::S => some ⟨p.time+46+3*coreCount (p.rails.length-1),
        p.head-5,c,S,(.Z,0)::(.W,0)::(.Z,0)::(.W,p.a)::p.suffix⟩
    | [] => none
  else none

theorem TallCutEntry.nextFourth_sound (p q : TallCutEntry)
    (cert : p.nextFourth=some q) (H : MacroAt p.time p.config) :
    MacroAt q.time q.config := by
  rcases p with ⟨n,a,w,R,T⟩
  have C : (decide (5≤w ∧ w%2=1) && checkClockBudgetAged 12 R)=true := by
    cases C0 : (decide (5≤w ∧ w%2=1) && checkClockBudgetAged 12 R)
    · unfold TallCutEntry.nextFourth at cert
      change (if decide (5≤w ∧ w%2=1) && checkClockBudgetAged 12 R then _ else _) = some q at cert
      rw [C0] at cert
      simp at cert
    · rfl
  simp only [Bool.and_eq_true,decide_eq_true_eq] at C
  have E : ∃ b, w=2*b+5 := ⟨(w-5)/2,by omega⟩
  rcases E with ⟨b,rfl⟩
  cases R with
  | nil => simp [checkClockBudgetAged] at C
  | cons c R =>
    have H0 : MacroAt n
      ⟨.mBR,(.O,2)::(.W,a+2)::T,
       (.O,0)::(.Z,0)::(.O,0)::(.W,2*b+5)::corePack (c::R)⟩ := H
    obtain ⟨d,S,Ed,H1⟩ := h452TallEnterFourth a b c R T
      (checkClockBudgetAgedSound 12 _ C.2) H0
    simp [TallCutEntry.nextFourth,TallCutEntry.checkFourth,C.1,C.2,Ed] at cert
    subst q
    have B : 2*b+5-5+2=2*b+2 := by omega
    simpa [TallCutEntry.config,B] using H1

def h452TallFourthRun : Nat → TallCutEntry → Option TallCutEntry
  | 0,p => some p
  | k+1,p => (p.nextFourth).bind (h452TallFourthRun k)

theorem h452TallFourthRun_sound (k : Nat) (p q : TallCutEntry)
    (cert : h452TallFourthRun k p=some q) (H : MacroAt p.time p.config) :
    MacroAt q.time q.config := by
  induction k generalizing p with
  | zero =>
    have E : p=q := Option.some.inj cert
    exact E ▸ H
  | succ k ih =>
    cases E : p.nextFourth with
    | none => simp [h452TallFourthRun,E] at cert
    | some r =>
      simp [h452TallFourthRun,E] at cert
      exact ih r cert (p.nextFourth_sound r E H)

/-- The arithmetic checker can run at clock zero and with an empty
external left trailer. Adding either afterward changes no guard. -/
def TallCutEntry.frame (p : TallCutEntry) (delta : Nat) (T : List (TokL × Nat)) :
    TallCutEntry :=
  {p with time:=delta+p.time, suffix:=p.suffix++T}

theorem TallCutEntry.frame_nextFourth (p : TallCutEntry) (delta : Nat) (T : List (TokL × Nat)) :
    (p.frame delta T).nextFourth = p.nextFourth.map (fun q => q.frame delta T) := by
  have C : (p.frame delta T).checkFourth=p.checkFourth := by cases p; rfl
  have E : (p.frame delta T).rails=p.rails := rfl
  unfold TallCutEntry.nextFourth
  rw [C,E]
  by_cases H : p.checkFourth=true
  · simp only [H,ite_true]
    cases S : clockSweep 12 p.rails <;> simp [TallCutEntry.frame,Nat.add_assoc]
  · simp [H]

theorem h452TallFourthRun_frame (k : Nat) (p q : TallCutEntry) (delta : Nat)
    (T : List (TokL × Nat)) (cert : h452TallFourthRun k p=some q) :
    h452TallFourthRun k (p.frame delta T)=some (q.frame delta T) := by
  induction k generalizing p with
  | zero =>
    have E : p=q := Option.some.inj cert
    exact congrArg (fun r => some (r.frame delta T)) E
  | succ k ih =>
    cases E : p.nextFourth with
    | none => simp [h452TallFourthRun,E] at cert
    | some r =>
      simp [h452TallFourthRun,E] at cert
      rw [h452TallFourthRun,p.frame_nextFourth,E]
      exact ih r cert

#print axioms h452TallFourthRun_frame
#print axioms TallCutEntry.nextFourth_sound
#print axioms h452TallFourthRun_sound
#print axioms h452TallEnterFourth
end BB6.H452
