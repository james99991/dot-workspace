theorem cFourPacketThroughRecovery {n : Nat} (v x y z k b : Nat)
    (L : List (TokL × Nat))
    (h : MacroAt n ⟨.mCL,(.W,2*v+4)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::(.Z,1)::(.W,b)::L,
      [(.O,0),(.W,2*x+20),(.O,1),(.W,2*y+41),(.O,1),(.W,2*z+1)]⟩) :
    MacroAt (n+591) ⟨.mEL,(.O,2)::(.W,k)::(.Z,1)::(.W,b)::L,
      [(.W,1),(.O,1),(.W,2*v+3),(.O,1),(.W,2*x+17),(.O,1),(.W,2*y+33),(.O,1),(.W,2*z+33)]⟩ ∧
    MacroAt (n+2883) ⟨.mAR,(.O,0)::(.W,k+1)::(.Z,1)::(.W,b)::L,
      [(.O,0),(.Z,0),(.W,2*v+2),(.O,1),(.W,2*x+9),(.O,1),(.W,2*y+1),(.O,1),(.W,2*z+161)]⟩ ∧
    ClockQuiet ((.W,k)::(.Z,1)::(.W,b)::L) (n+591) 2292 := by
  have hb : ClockBudget 40 [2*y+41,2*z+1] := by simp [ClockBudget] <;> omega
  obtain ⟨d1,S1,hs1,hD⟩ := cArbitraryPacketFeedsClock v (x+4) (2*y+41) k [2*z+1] _
    (clockBudgetMono (by decide : 8≤40) _ hb) h
  have hh1 : clockSweep 8 [2*y+41,2*z+1]=[2*y+33,2*z+33] := by simp [clockSweep] <;> omega
  rw [hh1] at hs1
  cases hs1
  obtain ⟨d2,S2,hs2,hA,hQ⟩ := cArbitraryPacketThroughRecovery v (x+4) (2*y+41) k [2*z+1] _ hb h
  have hh2 : clockSweep 40 [2*y+41,2*z+1]=[2*y+1,2*z+161] := by simp [clockSweep] <;> omega
  rw [hh2] at hs2
  cases hs2
  exact ⟨by simpa [packetDonorCount,coreCount,corePack,Nat.mul_add,Nat.add_assoc] using hD,
    by simpa [packetRecoveryCount,packetDonorCount,fullClockCount,coreCount,corePack,Nat.mul_add,Nat.add_assoc] using hA,
    by simpa [packetDonorCount,fullClockCount,coreCount] using hQ⟩

#print axioms cFourPacketThroughRecovery
