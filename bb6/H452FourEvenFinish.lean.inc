
theorem fourEvenClockConsumesX {n : Nat} (a b c d k : Nat) (Q : List (TokL × Nat))
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,k)::Q,[(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,2*b+17),(.O,1),(.W,2*c+33),(.O,1),(.W,2*d+3)]⟩) :
    MacroAt (n+2292) ⟨.mAR,(.O,0)::(.W,k+1)::Q,
      [(.O,0),(.Z,0),(.W,2*a+2),(.O,1),(.W,2*b+9),(.O,1),(.W,2*c+1),(.O,1),(.W,2*d+131)]⟩ ∧
      ClockQuiet ((.W,k)::Q) n 2292 := by
  obtain ⟨h2291,q2291⟩ := fourEvenClockRecoversX a b c d ((.W,k)::Q) h
  have h2292 : MacroAt (n+2292) ⟨.mAR,(.O,0)::(.W,k+1)::Q,
      [(.O,0),(.Z,0),(.W,2*a+2),(.O,1),(.W,2*b+9),(.O,1),(.W,2*c+1),(.O,1),(.W,2*d+131)]⟩ := .next h2291 rfl
  exact ⟨h2292,clockQuietExtend (k := 2291) h2292 (by clock_hidden) q2291⟩

#print axioms fourEvenClockConsumesX
