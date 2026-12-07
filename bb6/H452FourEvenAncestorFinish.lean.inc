/-- From the earlier C checkpoint through the four-block donor and its
full recovery. All middle and right counts stay parametrically exact. -/
theorem cFourPacketThroughRecovery {n : Nat} (v x y z k b : Nat)
    (L : List (TokL × Nat))
    (h : MacroAt n ⟨.mCL,(.W,2*v+4)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::(.Z,1)::(.W,b)::L,
      [(.O,0),(.W,2*x+20),(.O,1),(.W,2*y+41),(.O,1),(.W,2*z+1)]⟩) :
    MacroAt (n+591) ⟨.mEL,(.O,2)::(.W,k)::(.Z,1)::(.W,b)::L,
      [(.W,1),(.O,1),(.W,2*v+3),(.O,1),(.W,2*x+17),(.O,1),(.W,2*y+33),(.O,1),(.W,2*z+33)]⟩ ∧
    MacroAt (n+2883) ⟨.mAR,(.O,0)::(.W,k+1)::(.Z,1)::(.W,b)::L,
      [(.O,0),(.Z,0),(.W,2*v+2),(.O,1),(.W,2*x+9),(.O,1),(.W,2*y+1),(.O,1),(.W,2*z+161)]⟩ ∧
    ClockQuiet ((.W,k)::(.Z,1)::(.W,b)::L) (n+591) 2292 := by
  obtain ⟨_,_,h18⟩ := cWordPacketCopiesAndShortens (2*v+2) (2*x+19) _ _ h
  obtain ⟨_,_,h591⟩ := aTripleWordPacketFeedsFourDonor v x y z k b L h18
  obtain ⟨h2883,hquiet⟩ := fourEvenClockConsumesX v x y (z+15) k _ h591
  exact ⟨h591,h2883,hquiet⟩

#print axioms cFourPacketThroughRecovery
