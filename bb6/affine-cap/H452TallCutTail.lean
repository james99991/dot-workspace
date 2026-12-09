import H452TallCut
namespace BB6.H452

/-- Child numbers are zero-based. Only the first, third and fourth are
needed by the nominal terminal quaternary suffix. -/
def TallCutEntry.nextCutDigit (p : TallCutEntry) (d : Nat) : Option TallCutEntry :=
  match d with
  | 0 =>
    if decide (5≤p.head ∧ p.head%2=1) then
      match p.rails with
      | c::R => some ⟨p.time+7,p.head-2,c,R,(.O,1)::(.W,p.a+2)::p.suffix⟩
      | [] => none
    else none
  | 2 =>
    if decide (5≤p.head ∧ p.head%2=1) && checkClockBudgetAged 8 p.rails then
      match clockSweep 8 p.rails with
      | c::R => some ⟨p.time+39+2*coreCount (p.rails.length-1),
          p.head-4,c,R,(.O,1)::(.W,0)::(.Z,0)::(.W,p.a)::p.suffix⟩
      | [] => none
    else none
  | 3 => p.nextFourth
  | _ => none

theorem TallCutEntry.nextCutDigit_sound (p q : TallCutEntry) (d : Nat)
    (cert : p.nextCutDigit d=some q) (H : MacroAt p.time p.config) :
    MacroAt q.time q.config := by
  by_cases D0 : d=0
  · subst d
    rcases p with ⟨n,a,w,R,T⟩
    by_cases C : 5≤w ∧ w%2=1
    · have E : ∃ b, w=2*b+5 := ⟨(w-5)/2,by omega⟩
      rcases E with ⟨b,rfl⟩
      cases R with
      | nil => simp [TallCutEntry.nextCutDigit,C] at cert
      | cons c R =>
        have H0 : MacroAt n
          ⟨.mBR,(.O,2)::(.W,a+2)::T,
           (.O,0)::(.Z,0)::(.O,0)::(.W,2*b+5)::corePack (c::R)⟩ := H
        have K := h452TallEnterFirst a b c R T H0
        simp [TallCutEntry.nextCutDigit,C] at cert
        subst q
        have E : 2*b+5-2+2=2*b+5 := by omega
        simpa [TallCutEntry.config,E] using K
    · simp [TallCutEntry.nextCutDigit,C] at cert
  · by_cases D2 : d=2
    · subst d
      rcases p with ⟨n,a,w,R,T⟩
      have C : (decide (5≤w ∧ w%2=1) && checkClockBudgetAged 8 R)=true := by
        cases C0 : (decide (5≤w ∧ w%2=1) && checkClockBudgetAged 8 R)
        · unfold TallCutEntry.nextCutDigit at cert
          change (if decide (5≤w ∧ w%2=1) && checkClockBudgetAged 8 R then _ else _) = some q at cert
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
        obtain ⟨e,S,Ed,H1⟩ := h452TallEnterThird a b c R T
          (checkClockBudgetAgedSound 8 _ C.2) H0
        simp [TallCutEntry.nextCutDigit,C.1,C.2,Ed] at cert
        subst q
        have E : 2*b+5-4+2=2*b+3 := by omega
        simpa [TallCutEntry.config,E] using H1
    · by_cases D3 : d=3
      · subst d
        exact p.nextFourth_sound q cert H
      · rcases d with _ | _ | _ | _ | d
        · contradiction
        · simp [TallCutEntry.nextCutDigit] at cert
        · contradiction
        · contradiction
        · simp [TallCutEntry.nextCutDigit] at cert

def h452TallCutRunDigits : List Nat → TallCutEntry → Option TallCutEntry
  | [],p => some p
  | d::ds,p => (p.nextCutDigit d).bind (h452TallCutRunDigits ds)

theorem h452TallCutRunDigits_sound (ds : List Nat) (p q : TallCutEntry)
    (cert : h452TallCutRunDigits ds p=some q) (H : MacroAt p.time p.config) :
    MacroAt q.time q.config := by
  induction ds generalizing p with
  | nil => exact (Option.some.inj cert) ▸ H
  | cons d ds ih =>
    cases E : p.nextCutDigit d with
    | none => simp [h452TallCutRunDigits,E] at cert
    | some r =>
      simp [h452TallCutRunDigits,E] at cert
      exact ih r cert (p.nextCutDigit_sound r d E H)

theorem TallCutEntry.frame_nextCutDigit (p : TallCutEntry) (delta d : Nat) (T : List (TokL × Nat)) :
    (p.frame delta T).nextCutDigit d = (p.nextCutDigit d).map (fun q => q.frame delta T) := by
  rcases d with _ | _ | _ | _ | d
  · have C : decide (5≤(p.frame delta T).head ∧ (p.frame delta T).head%2=1) =
        decide (5≤p.head ∧ p.head%2=1) := rfl
    have E : (p.frame delta T).rails=p.rails := rfl
    simp only [TallCutEntry.nextCutDigit,C,E]
    by_cases H : decide (5≤p.head ∧ p.head%2=1)=true
    · simp only [H,ite_true]
      cases S : p.rails <;> simp [TallCutEntry.frame,Nat.add_assoc]
    · simp [H]
  · rfl
  · have C : decide (5≤(p.frame delta T).head ∧ (p.frame delta T).head%2=1) =
        decide (5≤p.head ∧ p.head%2=1) := rfl
    have E : (p.frame delta T).rails=p.rails := rfl
    simp only [TallCutEntry.nextCutDigit,C,E]
    by_cases H : (decide (5≤p.head ∧ p.head%2=1) && checkClockBudgetAged 8 p.rails)=true
    · simp only [H,ite_true]
      cases S : clockSweep 8 p.rails <;> simp [TallCutEntry.frame,Nat.add_assoc]
    · simp only [H,Bool.false_eq_true,ite_false,Option.map_none]
  · exact p.frame_nextFourth delta T
  · rfl

theorem h452TallCutRunDigits_frame (ds : List Nat) (p q : TallCutEntry) (delta : Nat)
    (T : List (TokL × Nat)) (cert : h452TallCutRunDigits ds p=some q) :
    h452TallCutRunDigits ds (p.frame delta T)=some (q.frame delta T) := by
  induction ds generalizing p with
  | nil =>
    have E : p=q := Option.some.inj cert
    exact congrArg (fun r => some (r.frame delta T)) E
  | cons d ds ih =>
    cases E : p.nextCutDigit d with
    | none => simp [h452TallCutRunDigits,E] at cert
    | some r =>
      simp [h452TallCutRunDigits,E] at cert
      rw [h452TallCutRunDigits,p.frame_nextCutDigit,E]
      exact ih r cert

#print axioms h452TallCutRunDigits_frame
#print axioms TallCutEntry.nextCutDigit_sound
#print axioms h452TallCutRunDigits_sound
end BB6.H452
