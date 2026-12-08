section
theorem bH452PostPeelFirstShortWordTurn {n : Nat} (a b c : Nat) (T : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+11)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*c+3)::T, (.W,2*b+10)::[]⟩) :
    MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,2*c+5)::T, (.O,0)::(.Z,0)::(.O,0)::(.W,2*a+11)::(.O,1)::(.W,2*b+9)::[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+11)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*c+3)::T, (.O,2)::(.W,2*b+9)::[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+11)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*c+3)::T, (.W,0)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,1)::(.O,1)::(.W,2*c+3)::T, (.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,1)::(.O,1)::(.W,2*c+3)::T, (.O,0)::(.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,0)::(.O,1)::(.W,2*c+3)::T, (.O,0)::(.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,2*c+3)::T, (.Z,0)::(.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,4)::(.W,2*c+3)::T, (.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,2)::(.W,2*c+3)::T, (.O,0)::(.Z,0)::(.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,2)::(.W,2*c+3)::T, (.Z,1)::(.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,5)::(.W,2*c+3)::T, (.O,0)::(.Z,1)::(.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,3)::(.W,2*c+3)::T, (.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,3)::(.W,2*c+3)::T, (.O,2)::(.W,2*a+11)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,3)::(.W,2*c+3)::T, (.W,0)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H12 (by core_step)
  have H14 : MacroAt (n+14) ⟨.mEL,(.O,3)::(.W,2*c+3)::T, (.W,1)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H13 (by core_step)
  have H15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.W,2*c+4)::T, (.W,1)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H14 (by core_step)
  have H16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,2*c+6)::T, (.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H15 (by core_step)
  have H17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,2*c+6)::T, (.Z,0)::(.O,0)::(.W,2*a+11)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H16 (by core_step)
  exact .next H17 (by core_step)
#print axioms bH452PostPeelFirstShortWordTurn
theorem bH452PostPeelRelaySeven {n : Nat} (p w b : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*p+2)::(.O,1)::(.W,w)::T,(.W,2*b+2)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*p+2)::(.Z,0)::(.W,w)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*p+2)::(.O,1)::(.W,w)::T,(.O,2)::(.W,2*b+1)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*p+2)::(.O,1)::(.W,w)::T,(.W,0)::(.O,1)::(.W,2*b+1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,w)::T,(.W,2*p+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,w)::T,(.W,2*p+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*p+3)::(.Z,0)::(.W,w)::T,(.O,1)::(.W,2*b+1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*p+3)::(.Z,0)::(.W,w)::T,(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := .next h5 (by core_step)
  exact .next h6 (by core_step)


/-- The two short-word opening turns bridge from the singleton right
stream to the three-rail homogeneous repeat. -/
theorem bH452PostPeelBootstrap {n : Nat} (a b c d : Nat) (T : List (TokL × Nat))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+13)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+3)::
      (.O,1)::(.W,2*d+5)::T,oddRelayFeed [2*b+1]⟩) :
    MacroAt (n+694) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*d+3)::T,
      oddRelayFeed [2*c+3,2*a+3,2*b+41]⟩ := by
  let L := (.O,1)::(.W,2*d+5)::T
  let V := (.O,1)::(.W,2*c+3)::L
  have B1 : ClockBudget 4 [2*b+1] := by change (2*b+1)%2=1; omega
  have B2 : ClockBudget 4 [2*b+5] := by change (2*b+5)%2=1; omega
  have B3 : ClockBudget 4 [2*a+11,2*b+9] := by
    exact ⟨by omega,by omega,by change (2*b+9)%2=1; omega⟩
  have B4 : ClockBudget 4 [2*a+7,2*b+25] := by
    exact ⟨by omega,by omega,by change (2*b+25)%2=1; omega⟩
  have C0 := bBuriedFloorTallCore (2*a+11) (2*b+1) [] ((.O,1)::(.W,1)::V) B1 H
  have R0 := bH452PostPeelRelaySeven (a+5) 1 (b+2) V [] (by
    simpa [coreCount,clockSweep,dTwoBuriedCoreOutput,corePack,Nat.mul_add,Nat.add_assoc] using C0)
  have C1 := bBuriedFloorTallCore (2*a+10) (2*b+5) [] ((.Z,0)::(.W,1)::V) B2 (by
    simpa [oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc] using R0)
  have R1 := bH452PostPeelFirstShortWordTurn a b c L (by
    simpa [V,coreCount,clockSweep,dTwoBuriedCoreOutput,corePack,Nat.mul_add,Nat.add_assoc] using C1)
  have C2 := bBuriedFloorTallCore (2*c+3) (2*a+11) [2*b+9] L B3 R1
  have E1 : 2*a+11-4=2*a+7 := by omega
  have R2 := bH452PostPeelRelaySeven (c+1) (2*d+5) (a+3) T [(.O,1),(.W,2*b+25)] (by
    simpa [L,coreCount,clockSweep,dTwoBuriedCoreOutput,corePack,E1,Nat.mul_add,Nat.add_assoc] using C2)
  have C3 := bBuriedFloorTallCore (2*c+2) (2*a+7) [2*b+25] ((.Z,0)::(.W,2*d+5)::T) B4 (by
    simpa [oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc] using R2)
  have E2 : 2*a+7-4=2*a+3 := by omega
  have R3 := bBuriedFloorLink6 c (d+1) (a+1) T [(.W,2*b+41)] (by
    simpa [coreCount,clockSweep,dTwoBuriedCoreOutput,corePack,E2,Nat.mul_add,Nat.add_assoc] using C3)
  simpa [oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc] using R3

#print axioms bH452PostPeelRelaySeven
#print axioms bH452PostPeelBootstrap
end
