/-- A right even word can be moved to the left without paying a tall
core. In particular W4, whose stored count is 3, can take this
connector when it is below the first tall-core budget. -/
theorem bDTwoEvenWordTransfer {n : Nat} (a p c : Nat)
    (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,a)::T,
      (.O,0)::(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,1)::(.W,c)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*p+1)::(.O,1)::(.W,a)::T,
      (.O,0)::(.Z,0)::(.O,0)::(.W,c)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,a)::T,
      (.O,0)::(.W,2*p+1)::(.O,1)::(.W,c)::R⟩ := .next h (by core_step)
  have h2 : MacroAt (n+2) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,a)::T,
      (.Z,0)::(.W,2*p+1)::(.O,1)::(.W,c)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mBR,(.O,3)::(.W,a)::T,
      (.O,0)::(.Z,0)::(.W,2*p+1)::(.O,1)::(.W,c)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,a)::T,
      (.W,2*p+1)::(.O,1)::(.W,c)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*p+2)::(.O,1)::(.W,a)::T,
      (.O,1)::(.W,c)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*p+2)::(.O,1)::(.W,a)::T,
      (.Z,0)::(.O,0)::(.W,c)::R⟩ := .next h5 (by core_step)
  exact .next h6 (by core_step)

/-- A paid tall pass consumes the leading left separator before
the W4 bypass, and leaves Z1 rather than O2 in its place. These
are different stack contexts, even though they expose the same
short right W4. -/
theorem bDTwoPaidThenTurn {n : Nat} (a x p b : Nat)
    (T : List (TokL × Nat)) (R S : List Nat)
    (B : ClockBudget 4 ((2*p+5)::R))
    (s : clockSweep 4 ((2*p+5)::R)=(2*b+1)::S)
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+3)::(.O,1)::(.W,x)::T,
      oddRelayFeed ((2*p+5)::R)⟩) :
    MacroAt (n+(coreCount R.length+7))
      ⟨.mBR,(.O,2)::(.W,2*a+2)::(.Z,0)::(.W,x)::T,
        oddRelayFeed ((2*b+1)::S)⟩ := by
  obtain ⟨d,U,E,P⟩ := corePlanOfBudget (2*p+5) R B
  rw [s] at E
  obtain ⟨rfl,rfl⟩ := List.cons.inj E
  have H := (P.run (2*a+1) _ ((.O,1)::(.W,x)::T) h).1
  have I := (coreTurn (a+1) (2*b+1) x T (corePack S) H).1
  simpa only [Nat.add_assoc,Nat.mul_add,Nat.mul_one,oddRelayFeed,corePack] using I

#print axioms bDTwoEvenWordTransfer
#print axioms bDTwoPaidThenTurn

/-- The nearest-to-right nonterminal W2 loses its token in F but
does not immediately leave the legal sweep: exactly 19 macro
steps expose a new core with the older right word on the left. -/
theorem fDTwoSecondWordExhausted {n : Nat} (a b : Nat) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mFL,(.O,2)::(.W,0)::(.O,0)::(.W,0)::(.O,1)::[],
      (.Z,0)::(.W,2*a+2)::(.O,1)::(.W,b)::R⟩) :
    MacroAt (n+19) ⟨.mBR,(.O,2)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,0)::(.O,1)::[],
      (.O,0)::(.Z,0)::(.O,0)::(.W,b)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mBR,(.O,3)::(.W,0)::(.O,1)::[],
      (.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,b)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.O,1)::[],
      (.O,0)::(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,b)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mFL,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.O,1)::[],
      (.Z,1)::(.W,2*a+2)::(.O,1)::(.W,b)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mBR,(.O,4)::(.W,0)::(.O,1)::[],
      (.O,0)::(.Z,1)::(.W,2*a+2)::(.O,1)::(.W,b)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mBR,(.O,1)::(.W,0)::(.O,2)::(.W,0)::(.O,1)::[],
      (.W,2*a+2)::(.O,1)::(.W,b)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mCL,(.O,1)::(.W,0)::(.O,2)::(.W,0)::(.O,1)::[],
      (.O,2)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mEL,(.W,0)::(.O,2)::(.W,0)::(.O,1)::[],
      (.W,0)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mEL,(.O,2)::(.W,0)::(.O,1)::[],
      (.W,1)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,0)::(.O,1)::[],
      (.W,1)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::(.W,0)::(.O,1)::[],
      (.O,1)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::(.W,0)::(.O,1)::[],
      (.Z,0)::(.O,0)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.O,0)::(.W,0)::(.O,1)::[],
      (.O,0)::(.Z,0)::(.O,0)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h11 (by core_step)
  simpa only [Nat.add_assoc] using
    (bDTwoEvenWordTransfer 0 a b [(.Z,0),(.O,0),(.W,0),(.O,1)] R h12)

#print axioms fDTwoSecondWordExhausted
