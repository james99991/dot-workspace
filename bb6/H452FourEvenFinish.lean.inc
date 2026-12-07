/-- A three-word clock also recovers; merely being even is insufficient,
because the middle word must pay the eight-word charge. -/
theorem threeEvenClockConsumesX {n : Nat} (a b c k : Nat) (Q : List (TokL × Nat))
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,k)::Q,[(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,2*b+9),(.O,1),(.W,2*c+1)]⟩) :
    MacroAt (n+564) ⟨.mAR,(.O,0)::(.W,k+1)::Q,
      [(.O,0),(.Z,0),(.W,2*a+2),(.O,1),(.W,2*b+1),(.O,1),(.W,2*c+33)]⟩ ∧
      ClockQuiet ((.W,k)::Q) n 564 := by
  have hb : ClockBudget 8 [2*b+9,2*c+1] := by simp [ClockBudget] <;> omega
  obtain ⟨e,R,hs,hA,hQ⟩ := arbitraryEvenClockConsumesX a (2*b+9) k [2*c+1] Q hb h
  have hs' : clockSweep 8 [2*b+9,2*c+1]=[2*b+1,2*c+33] := by simp [clockSweep] <;> omega
  rw [hs'] at hs
  cases hs
  exact ⟨hA,hQ⟩

#print axioms threeEvenClockConsumesX

theorem fourEvenClockConsumesX {n : Nat} (a b c d k : Nat) (Q : List (TokL × Nat))
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,k)::Q,[(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,2*b+17),(.O,1),(.W,2*c+33),(.O,1),(.W,2*d+3)]⟩) :
    MacroAt (n+2292) ⟨.mAR,(.O,0)::(.W,k+1)::Q,
      [(.O,0),(.Z,0),(.W,2*a+2),(.O,1),(.W,2*b+9),(.O,1),(.W,2*c+1),(.O,1),(.W,2*d+131)]⟩ ∧
      ClockQuiet ((.W,k)::Q) n 2292 := by
  have hb : ClockBudget 8 [2*b+17,2*c+33,2*d+3] := by simp [ClockBudget] <;> omega
  obtain ⟨e,R,hs,hA,hQ⟩ := arbitraryEvenClockConsumesX a (2*b+17) k [2*c+33,2*d+3] Q hb h
  have hs' : clockSweep 8 [2*b+17,2*c+33,2*d+3]=[2*b+9,2*c+1,2*d+131] := by simp [clockSweep] <;> omega
  rw [hs'] at hs
  cases hs
  exact ⟨hA,hQ⟩

#print axioms fourEvenClockConsumesX
