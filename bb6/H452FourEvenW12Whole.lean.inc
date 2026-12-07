set_option maxHeartbeats 5000000 in
theorem bW12TinyBegin {n : Nat} (p : Nat) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2)::(.O,0)::(.W,0)::(.O,1)::[],(.W,2*p+2)::(.O,1)::R⟩) :
    MacroAt (n+10) ⟨.mBR,(.O,2)::(.W,2)::(.Z,0)::(.W,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,1)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2)::(.O,0)::(.W,0)::(.O,1)::[],(.O,2)::(.W,2*p+1)::(.O,1)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2)::(.O,0)::(.W,0)::(.O,1)::[],(.W,0)::(.O,1)::(.W,2*p+1)::(.O,1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,0)::(.W,0)::(.O,1)::[],(.W,3)::(.O,1)::(.W,2*p+1)::(.O,1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mEL,(.O,1)::[],(.W,0)::(.Z,0)::(.W,3)::(.O,1)::(.W,2*p+1)::(.O,1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::[],(.W,0)::(.Z,0)::(.W,3)::(.O,1)::(.W,2*p+1)::(.O,1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mBR,(.W,0)::[],(.O,0)::(.Z,0)::(.W,3)::(.O,1)::(.W,2*p+1)::(.O,1)::R⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::[],(.W,3)::(.O,1)::(.W,2*p+1)::(.O,1)::R⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,3)::(.Z,0)::(.W,0)::[],(.O,1)::(.W,2*p+1)::(.O,1)::R⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,0)::[],(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,1)::R⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,2)::(.W,2)::(.Z,0)::(.W,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,1)::R⟩ := .next h9 (by core_step)
  exact h10

#print axioms bW12TinyBegin

set_option maxHeartbeats 5000000 in
theorem bW12TinyTurn {n : Nat} (p q : Nat) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,1)::(.Z,0)::(.W,0)::[],(.W,2*p+6)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩) :
    MacroAt (n+36) ⟨.mBR,(.O,2)::(.W,2*p+5)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*q+3)::(.O,1)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,1)::(.Z,0)::(.W,0)::[],(.O,2)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,1)::(.Z,0)::(.W,0)::[],(.W,0)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::[],(.W,2)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,0)::[],(.O,0)::(.W,2)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::[],(.O,0)::(.W,2)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::[],(.Z,0)::(.W,2)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.W,2)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::[],(.Z,1)::(.W,2)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,1)::[],(.O,0)::(.Z,1)::(.W,2)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::[],(.W,2)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::[],(.O,2)::(.W,1)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h11 (by core_step)
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::[],(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h12 (by core_step)
  have h14 : MacroAt (n+14) ⟨.mEL,[],(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h13 (by core_step)
  have h15 : MacroAt (n+15) ⟨.mCL,[],(.O,0)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h14 (by core_step)
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::[],(.O,0)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h15 (by core_step)
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::[],(.Z,0)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h16 (by core_step)
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,0)::[],(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h17 (by core_step)
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::[],(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h18 (by core_step)
  have h20 : MacroAt (n+20) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::[],(.O,1)::(.W,1)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h19 (by core_step)
  have h21 : MacroAt (n+21) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h20 (by core_step)
  have h22 : MacroAt (n+22) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h21 (by core_step)
  have h23 : MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.W,1)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h22 (by core_step)
  have h24 : MacroAt (n+24) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.W,1)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h23 (by core_step)
  have h25 : MacroAt (n+25) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h24 (by core_step)
  have h26 : MacroAt (n+26) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,1)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h25 (by core_step)
  have h27 : MacroAt (n+27) ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,1)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h26 (by core_step)
  have h28 : MacroAt (n+28) ⟨.mFL,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h27 (by core_step)
  have h29 : MacroAt (n+29) ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h28 (by core_step)
  have h30 : MacroAt (n+30) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h29 (by core_step)
  have h31 : MacroAt (n+31) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h30 (by core_step)
  have h32 : MacroAt (n+32) ⟨.mBR,(.O,3)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h31 (by core_step)
  have h33 : MacroAt (n+33) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*p+5)::(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h32 (by core_step)
  have h34 : MacroAt (n+34) ⟨.mAR,(.O,0)::(.W,2*p+6)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,1)::(.W,2*q+3)::(.O,1)::R⟩ := .next h33 (by core_step)
  have h35 : MacroAt (n+35) ⟨.mFL,(.O,0)::(.W,2*p+6)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,2*q+3)::(.O,1)::R⟩ := .next h34 (by core_step)
  have h36 : MacroAt (n+36) ⟨.mBR,(.O,2)::(.W,2*p+5)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*q+3)::(.O,1)::R⟩ := .next h35 (by core_step)
  exact h36

#print axioms bW12TinyTurn

set_option maxHeartbeats 5000000 in
theorem bW12PrepFinalA {n : Nat} (p q : Nat) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*p+4)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*q+2)::(.O,1)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*p+4)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*q+1)::(.O,1)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*p+4)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,2)::(.W,2*q+1)::(.O,1)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*p+4)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,2*q+1)::(.O,1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*p+5)::(.O,1)::(.W,2*q+1)::(.O,1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*p+5)::(.O,1)::(.W,2*q+1)::(.O,1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*p+5)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,1)::(.W,2*q+1)::(.O,1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*p+5)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,2*q+1)::(.O,1)::R⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*p+4)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*q+1)::(.O,1)::R⟩ := .next h6 (by core_step)
  exact h7

#print axioms bW12PrepFinalA

set_option maxHeartbeats 5000000 in
theorem bW12PrepFinalB {n : Nat} (p q : Nat) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*p+3)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*q+2)::(.O,1)::R⟩) :
    MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.W,2*p+4)::(.O,1)::(.W,2*q+1)::(.O,1)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*p+3)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,2)::(.W,2*q+1)::(.O,1)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*p+3)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,2*q+1)::(.O,1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*p+4)::(.O,1)::(.W,2*q+1)::(.O,1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.W,2*p+4)::(.O,1)::(.W,2*q+1)::(.O,1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.W,2*p+4)::(.O,1)::(.W,2*q+1)::(.O,1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.W,2*p+4)::(.O,1)::(.W,2*q+1)::(.O,1)::R⟩ := .next h5 (by core_step)
  exact h6

#print axioms bW12PrepFinalB

private theorem splitClockTail (k c : Nat) (S : List Nat) :
    ∃ a A, clockSweep k (c::S)=a::A ∧ A.length=S.length := by
  cases H : clockSweep k (c::S) with
  | nil =>
    have l := clockSweep_length k (c::S)
    rw [H] at l
    simp at l
  | cons a A =>
    refine ⟨a,A,rfl,?_⟩
    have l := clockSweep_length k (c::S)
    rw [H] at l
    simpa using l

private theorem bW12TinyTurnPacked {n : Nat} (p q : Nat) (S : List Nat) (hs : S ≠ [])
    (h : MacroAt n ⟨.mBR,[(.O,1),(.W,1),(.Z,0),(.W,0)],
      (.W,2*p+6)::corePack ((2*q+3)::S)⟩) :
    MacroAt (n+36) ⟨.mBR,[(.O,2),(.W,2*p+5),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.O,0)],
      oddRelayFeed ((2*q+3)::S)⟩ := by
  cases S with
  | nil => exact (hs rfl).elim
  | cons s S => exact bW12TinyTurn p q ((.W,s)::corePack S) h

set_option maxRecDepth 8192 in
/-- The tiny terminal W2 in the third sweep takes a different
seal. The first large right word is extracted then restored
with odd width, producing the exact F rollover split. -/
theorem bW12TinySealToSplit {n : Nat} (b c : Nat) (S : List Nat)
    (hS : S ≠ []) (hb : b%2=1) (hlarge : 11≤b)
    (B : ClockBudget 32 (c::S))
    (h : MacroAt n ⟨.mBR,[(.O,2),(.W,0),(.Z,0),(.W,1),(.O,0),(.W,0),(.O,1)],
      oddRelayFeed (b::c::S)⟩) :
    MacroAt (n+(shortCount (c::S).length+coreCount (c::S).length+2*coreCount S.length+59))
      ⟨.mFL,[(.O,2),(.W,0),(.O,1),(.W,0),(.Z,0),(.O,0)],
        (.Z,0)::(.W,b-7)::corePack (clockSweep 32 (c::S))⟩ := by
  let R := c::S
  have B6 : ClockBudget 6 (b::R) := ⟨hb,by omega,clockBudgetMono (by decide : 24≤32) _ B⟩
  have B2 : ClockBudget 2 (b::R) := clockBudgetMono (by decide) _ B6
  obtain ⟨d,U,hU,P⟩ := shortCorePlanOfBudget b R B2
  have S2 : clockSweep 2 (b::R)=(b-2)::clockSweep 8 R := rfl
  rw [S2] at hU
  obtain ⟨rfl,rfl⟩ := List.cons.inj hU
  obtain ⟨c8,S8,E8,L8⟩ := splitClockTail 8 c S
  obtain ⟨h0a,_,_⟩ := P.run 1 _ [(.O,0),(.W,0),(.O,1)] h
  have O1 : 2*((b-3)/2)+1=b-2 := by omega
  have h0 := bW12TinyBegin ((b-3)/2) ((.W,c8)::corePack S8)
    (by simpa only [R,E8,corePack,show 2*((b-3)/2)+2=b-2+1 by omega] using h0a)
  have C4 := clockBudgetSweep 2 4 (b::R) (by decide) B6
  rw [S2,E8] at C4
  obtain ⟨d,U,hU,Q⟩ := corePlanOfBudget (b-2) (c8::S8) C4
  have E24 : clockSweep 4 ((b-2)::c8::S8)=(b-6)::clockSweep 24 R := by
    change (b-2-4)::clockSweep 16 (c8::S8)=_
    rw [←E8,clockSweep_add]
    rw [show b-2-4=b-6 by omega]
  rw [E24] at hU
  obtain ⟨rfl,rfl⟩ := List.cons.inj hU
  obtain ⟨c24,S24,E24R,L24⟩ := splitClockTail 24 c S
  have Q8 := clockBudgetSweep 24 8 R (by decide) B
  rw [E24R] at Q8
  have cpar : c24%2=1 := by cases S24 <;> first | exact Q8 | exact Q8.1
  have cmin : 9≤c24 := by
    cases S24 with
    | nil => simp at L24; exact (hS (List.length_eq_zero_iff.mp L24.symm)).elim
    | cons a A => exact Q8.2.1
  obtain ⟨h1a,_,_⟩ := Q.runWithNoEThree 0 _ [(.Z,0),(.W,0)]
    (by simpa only [O1,oddRelayFeed,corePack] using h0)
  let p := (b-11)/2
  let q := (c24-3)/2
  have p1 : 2*p+6=b-6+1 := by dsimp [p]; omega
  have q1 : 2*q+3=c24 := by dsimp [q]; omega
  have hn24 : S24 ≠ [] := by intro I; rw [I] at L24; exact hS (List.length_eq_zero_iff.mp L24.symm)
  have h1 := bW12TinyTurnPacked p q S24 hn24 (by
    simpa only [R,p1,q1,E24R,Nat.zero_add] using h1a)
  obtain ⟨x,A,hx,T⟩ := corePlanOfBudget c24 S24 (clockBudgetMono (by decide : 4≤8) _ Q8)
  have T0 := clockBudgetSweep 4 4 (c24::S24) (by decide) Q8
  rw [hx] at T0
  have Tx : A.length=S.length := by
    have K := clockSweep_length 4 (c24::S24)
    rw [hx] at K
    simpa [L24] using K
  cases A with
  | nil => simp at Tx; exact (hS (List.length_eq_zero_iff.mp Tx.symm)).elim
  | cons v V =>
    have px : x%2=1 := T0.1
    obtain ⟨h2a,_,_⟩ := T.runWithNoEThree (2*p+3) _ [(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.O,0)]
      (by simpa only [q1,oddRelayFeed,Nat.add_assoc] using h1)
    have h2 := bW12PrepFinalA p (x/2) ((.W,v)::corePack V) (by
      simpa only [corePack,show 2*(x/2)+2=x+1 by omega,Nat.add_assoc] using h2a)
    obtain ⟨y,Y,hy,E⟩ := corePlanOfBudget x (v::V) T0
    have Fy := clockBudgetSweep 4 0 (x::v::V) (by decide) T0
    rw [hy] at Fy
    have Yl : Y.length=S.length := by
      have K := clockSweep_length 4 (x::v::V)
      rw [hy] at K
      simpa using K.trans (congrArg (· + 1) Tx)
    cases Y with
    | nil => simp at Yl; exact (hS (List.length_eq_zero_iff.mp Yl.symm)).elim
    | cons z Z =>
      have py : y%2=1 := Fy.1
      obtain ⟨h3a,_,_⟩ := E.runWithNoEThree (2*p+2) _ [(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.O,0)]
        (by simpa only [corePack,show 2*(x/2)+1=x by omega,Nat.add_assoc] using h2)
      have h3 := bW12PrepFinalB p (y/2) ((.W,z)::corePack Z) (by
        simpa only [corePack,show 2*(y/2)+2=y+1 by omega,Nat.add_assoc] using h3a)
      have ER : clockSweep 32 R=y::z::Z := by
        rw [←hy,←hx,←E24R,clockSweep_add,clockSweep_add]
      have time : n+(shortCount (c::S).length+(10+(coreCount (c8::S8).length+(36+(coreCount S24.length+(7+coreCount (v::V).length))))))+6 =
          n+(shortCount (c::S).length+coreCount (c::S).length+2*coreCount S.length+59) := by
        simp only [List.length_cons,L8,L24,R]
        have L : (v::V).length=S.length := Tx
        simp only [List.length_cons] at L
        rw [L]
        omega
      rw [time] at h3
      rw [ER]
      simpa only [corePack,show 2*p+4=b-7 by dsimp [p]; omega,
        show 2*(y/2)+1=y by omega] using h3

#print axioms bW12TinySealToSplit
def w12InsertBudget (p q : Nat) : List Nat → Prop
  | [] => 5≤p ∧ q=0
  | s::xs => peelCharge 38 xs.length≤2*p ∧ w12InsertBudget q s xs

/-- Synthesize the ordinary transfers up to the tiny seal. Here
the last nonmarker word is allowed to be exactly W4. -/
theorem mintW12Prefix (xs : List Nat) (p q c : Nat) (R : List Nat)
    (I : w12InsertBudget p q xs)
    (B : ClockBudget (peelCharge 38 xs.length) (c::R)) :
    ∃ f d U k, PeelPlan p q xs (c::R) f 0 (d::U) k ∧
      5≤f ∧ ClockBudget 38 (d::U) := by
  induction xs generalizing p q c R with
  | nil =>
    obtain ⟨hp,rfl⟩ := I
    exact ⟨p,c,R,0,.nil p 0 c R,hp,B⟩
  | cons s xs ih =>
    obtain ⟨hp,hrest⟩ := I
    change ClockBudget (6+4*peelCharge 38 xs.length) (c::R) at B
    have B6 := clockBudgetMono (by omega : 6≤6+4*peelCharge 38 xs.length) _ B
    have C := clockBudgetSweep 6 (4*peelCharge 38 xs.length) (c::R) (by decide) B
    cases H : clockSweep 6 (c::R) with
    | nil => rw [H] at C; exact C.elim
    | cons d U =>
      have B' : ClockBudget (peelCharge 38 xs.length) ((2*p+1)::d::U) := by
        rw [H] at C
        exact ⟨by omega,by omega,C⟩
      obtain ⟨f,b,S,k,P,L,D⟩ := ih q s (2*p+1) (d::U) hrest B'
      exact ⟨f,b,S,_,.cons B6 H P,L,D⟩

set_option maxRecDepth 8192 in
/-- Reach the F split from a recovered third-sweep frame, rather
than assuming it as input. The output retains the exact right
debits, and the spent penultimate word has disappeared. -/
theorem bW12RecoveredToSplit {n : Nat} (p q c : Nat) (xs R : List Nat)
    (hR : 1≤R.length)
    (I : w12InsertBudget p q xs)
    (B : ClockBudget (peelCharge 38 xs.length) (c::R))
    (h : MacroAt n (peelFrame p q (peelLeft [(.Z,1),(.W,1),(.O,1)] xs) (c::R))) :
    MacroAt (n+((720*4^(R.length+xs.length)-36*4^R.length)-(xs.length+12)))
      ⟨.mFL,[(.O,2),(.W,0),(.O,1),(.W,0),(.Z,0),(.O,0)],
        (.Z,0)::(.W,2*(peelEnd p q xs).1-6)::
        corePack (debitPrefix 38 (peelDonors p q xs).reverse ++
          clockSweep (40*4^xs.length-2) (c::R))⟩ := by
  obtain ⟨f,d,U,k,P,Hf,HU⟩ := mintW12Prefix xs p q c R I B
  obtain ⟨h0,_⟩ := P.run _ [(.Z,1),(.W,1),(.O,1)] h
  have B6 := clockBudgetMono (by decide : 6≤38) _ HU
  obtain ⟨a,A,ha,h1,_⟩ := bPeelOne f 0 0 d U [(.O,1)] B6
    (by simpa only [peelFrame,peelLeft,corePack,Nat.zero_mul,Nat.zero_add] using h0)
  have B32 := clockBudgetSweep 6 32 (d::U) (by decide) HU
  rw [ha] at B32
  have au : A.length=U.length := by
    have H := clockSweep_length 6 (d::U); rw [ha] at H; simpa using H
  obtain ⟨LU,KT⟩ := P.lengthAndTime
  simp only [List.length_cons,Nat.add_sub_cancel] at LU KT
  have L : U.length=R.length+xs.length := by omega
  have NA : A≠[] := by intro I; simp [I] at au; omega
  have h2 := bW12TinySealToSplit (2*f+1) a A NA (by omega) (by omega) B32
    (by simpa only [corePack,oddRelayFeed,Nat.zero_mul,Nat.zero_add] using h1)
  have F : clockSweep 32 (a::A)=clockSweep 38 (d::U) := by rw [←ha,clockSweep_add]
  rw [F,P.sweptWidths,peelCharge_formula] at h2
  have E := P.endParameters
  have ef : (peelEnd p q xs).1=f := congrArg Prod.fst E
  have T1 := shortCount_formula U.length
  have T2 := coreCount_formula U.length
  have T3 := shortCount_formula (U.length+1)
  have T4 := coreCount_formula (U.length+1)
  rw [Nat.pow_succ] at T3 T4
  have KF : 36*4^R.length≤36*4^U.length := by
    exact Nat.mul_le_mul_left 36 (Nat.pow_le_pow_right (by decide : 0<4) (by omega))
  have K : k+(shortCount U.length+coreCount U.length+31)+
      (shortCount (a::A).length+coreCount (a::A).length+2*coreCount A.length+59) =
      (720*4^(R.length+xs.length)-36*4^R.length)-(xs.length+12) := by
    simp only [List.length_cons,au]
    rw [←L]
    omega
  have KK : n+k+(shortCount U.length+coreCount U.length+31)+
      (shortCount (a::A).length+coreCount (a::A).length+2*coreCount A.length+59)=
      n+((720*4^(R.length+xs.length)-36*4^R.length)-(xs.length+12)) := by
    rw [←K]
    omega
  rw [KK] at h2
  simpa only [ef,show 2*f+1-7=2*f-6 by omega,show (38:Nat)+2=40 by decide] using h2

#print axioms mintW12Prefix
#print axioms bW12RecoveredToSplit
theorem geoArgs_append (f : Nat) (A B : List Nat) :
    geoArgs f (A++B)=geoArgs (f*4^B.length) A++geoArgs f B := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp [geoArgs,ih,Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

private theorem w12PeelList (A : List Nat) (f g : Nat) :
    ∃ p q xs, A++[f,g]=p::q::xs ∧
      peelDonors p q xs=A.map (fun v => 2*v+1) ∧ peelEnd p q xs=(f,g) := by
  induction A with
  | nil => exact ⟨f,g,[],rfl,rfl,rfl⟩
  | cons a A ih =>
    obtain ⟨p,q,xs,H,D,E⟩ := ih
    refine ⟨a,p,q::xs,?_,?_,?_⟩
    · change a::(A++[f,g])=_; rw [H]
    · simp [peelDonors,D]
    · exact E

private theorem w12CarriedGeo (S : List Nat) :
   (geoArgs 56 S).map (fun v => 2*v+1)=(geoWidths 112 S).map (· - 2) := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    simp only [geoArgs,geoWidths,List.map_cons,List.cons.injEq,ih,and_true]
    have L : 1≤4^S.length := Nat.one_le_pow _ _ (by decide)
    omega

private theorem w12DebitCarried (S : List Nat) :
    debitPrefix 38 ((geoWidths 112 S).map (· - 2)).reverse=(geoWidths 72 S).reverse := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    rw [geoWidths,geoWidths,List.map_cons,List.reverse_cons,List.reverse_cons,
      passDebitPrefix_append,ih,List.length_reverse,List.length_map,geoWidths_length,peelCharge_formula]
    change (geoWidths 72 S).reverse ++ [(112*4^S.length+2*a+1-2)-(40*4^S.length-2)] =
      (geoWidths 72 S).reverse++[72*4^S.length+2*a+1]
    have L : 1≤4^S.length := Nat.one_le_pow _ _ (by decide)
    rw [show (112*4^S.length+2*a+1-2)-(40*4^S.length-2)=72*4^S.length+2*a+1 by omega]

private theorem w12GeoBudget (A : List Nat) (t : Nat) :
    ∃ p q xs, geoArgs 56 A++[13+t,0]=p::q::xs ∧ w12InsertBudget p q xs := by
  induction A with
  | nil => exact ⟨13+t,0,[],rfl,by change 5≤13+t ∧ 0=0; omega⟩
  | cons a A ih =>
    obtain ⟨p,q,xs,H,B⟩ := ih
    have Hlen : xs.length=A.length := by
      have L := congrArg List.length H
      simp only [List.length_append,geoArgs_length,List.length_cons,List.length_nil,Nat.zero_add] at L
      omega
    refine ⟨56*4^A.length-1+a,p,q::xs,?_,?_⟩
    · change (56*4^A.length-1+a)::(geoArgs 56 A++[13+t,0])=_
      rw [H]
    · refine ⟨?_, B⟩
      rw [Hlen,peelCharge_formula]
      have L : 1≤4^A.length := Nat.one_le_pow _ _ (by decide)
      omega

/-- Uniform arithmetic on the inherited tail of a W12 split.
The last survivor is kept separately; the spent word is zero in
peel coordinates and is not included in the donated prefix. -/
theorem w12GeometryTail (A : List Nat) (t : Nat) :
    ∃ p q xs, (geoArgs 14 (A++[t]) ++ [0] = p::q::xs) ∧
       w12InsertBudget p q xs ∧
       (peelEnd p q xs).1=13+t ∧
       debitPrefix 38 (peelDonors p q xs).reverse=(geoWidths 72 A).reverse ∧
       xs.length=A.length := by
  obtain ⟨p,q,xs,H,B⟩ := w12GeoBudget A t
  obtain ⟨u,v,S,H',D,E⟩ := w12PeelList (geoArgs 56 A) (13+t) 0
  have K : p::q::xs=u::v::S := H.symm.trans H'
  have hu : p=u := (List.cons.inj K).1
  have LK := (List.cons.inj K).2
  have hv : q=v := (List.cons.inj LK).1
  have hs : xs=S := (List.cons.inj LK).2
  rw [←hu,←hv,←hs] at D E
  have G : geoArgs 14 (A++[t])++[0]=p::q::xs := by
    rw [geoArgs_append]
    change (geoArgs 56 A++[13+t])++[0]=_
    rw [List.append_assoc]
    exact H
  have D' := w12CarriedGeo A
  rw [←D] at D'
  have L := congrArg List.length H
  simp only [List.length_append,geoArgs_length,List.length_cons,List.length_nil,Nat.zero_add] at L
  refine ⟨p,q,xs,G,B,congrArg Prod.fst E,?_,by omega⟩
  rw [D',w12DebitCarried]

#print axioms w12GeometryTail
theorem peelLeft_append (T : List (TokL × Nat)) (A B : List Nat) :
    peelLeft T (A++B)=peelLeft (peelLeft T B) A := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [peelLeft,ih]

def w12Packet2 (x y z u v t : Nat) (Z : List Nat) : Config :=
  ⟨.mBR,passWidthStack
       ([4194304*arcPow Z+1,1289,3670016*arcPow Z-321,393216*arcPow Z-25] ++
          geoWidths 28 (x::y::z::u::v::(Z++[t])) ++ [3]) passBase,[(.O,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Starting at the second B reset with a spent W4 penultimate
and the W12 inherited budget, enter the exact F rollover split. -/
theorem bW12Packet2ToSplit {n : Nat} (x y z u v t : Nat) (Z : List Nat)
    (h : MacroAt n (w12Packet2 x y z u v t Z)) :
    MacroAt (n+((47185920*arcPow Z+278377)-Z.length))
      ⟨.mFL,[(.O,2),(.W,0),(.O,1),(.W,0),(.Z,0),(.O,0)],
        (.Z,0)::(.W,2*t+20)::corePack
          ((geoWidths 72 (x::y::z::u::v::Z)).reverse ++
            [352256*arcPow Z-25,3506176*arcPow Z-319,3538944*arcPow Z-3865,2621440*arcPow Z+15465])⟩ := by
  let P := arcPow Z
  have Pp : 1≤P := arcPow_pos Z
  let F := 56*P
  let p := 2097152*P-4096
  let q := 1835008*P-672
  let r := 196608*P-524
  let a := 256*F+x-511
  let b := 64*F+y-1028
  let c := 16*F+z-260
  let d := 4*F+u-68
  let e := F+v-20
  let S := geoArgs 14 (Z++[t]) ++ [0]
  have SZ : S.length=Z.length+2 := by simp [S,Nat.add_assoc]
  have W0 : geoWidths 28 (x::y::z::u::v::(Z++[t]))=
      (512*F+2*x+1)::(128*F+2*y+1)::(32*F+2*z+1)::(8*F+2*u+1)::(2*F+2*v+1)::geoWidths 28 (Z++[t]) := by
    have H0 : 28*4^(y::z::u::v::(Z++[t])).length=512*F := by
      simp only [List.length_cons,List.length_append,List.length_nil,Nat.zero_add]
      change 28*4^(Z.length+5)=512*(56*P)
      rw [Nat.pow_add]; change 28*(P*1024)=512*(56*P)
      rw [Nat.mul_comm P,←Nat.mul_assoc,←Nat.mul_assoc 512]
    have H1 : 28*4^(z::u::v::(Z++[t])).length=128*F := by
      simp only [List.length_cons,List.length_append,List.length_nil,Nat.zero_add]
      change 28*4^(Z.length+4)=128*(56*P)
      rw [Nat.pow_add]; change 28*(P*256)=128*(56*P)
      rw [Nat.mul_comm P,←Nat.mul_assoc,←Nat.mul_assoc 128]
    have H2 : 28*4^(u::v::(Z++[t])).length=32*F := by
      simp only [List.length_cons,List.length_append,List.length_nil,Nat.zero_add]
      change 28*4^(Z.length+3)=32*(56*P)
      rw [Nat.pow_add]; change 28*(P*64)=32*(56*P)
      rw [Nat.mul_comm P,←Nat.mul_assoc,←Nat.mul_assoc 32]
    have H3 : 28*4^(v::(Z++[t])).length=8*F := by
      simp only [List.length_cons,List.length_append,List.length_nil,Nat.zero_add]
      change 28*4^(Z.length+2)=8*(56*P)
      rw [Nat.pow_add]; change 28*(P*16)=8*(56*P)
      rw [Nat.mul_comm P,←Nat.mul_assoc,←Nat.mul_assoc 8]
    have H4 : 28*4^(Z++[t]).length=2*F := by
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
      change 28*4^(Z.length+1)=2*(56*P)
      rw [Nat.pow_succ]; change 28*(P*4)=2*(56*P)
      rw [Nat.mul_comm P,←Nat.mul_assoc,←Nat.mul_assoc 2]
    simp only [geoWidths,H0,H1,H2,H3,H4]
  have tail : peelLeft [(.Z,1),(.W,1),(.O,1)] S =
      (.Z,1)::passWidthStack (geoWidths 28 (Z++[t])++[3]) passBase := by
    change peelLeft [(.Z,1),(.W,1),(.O,1)] (geoArgs 14 (Z++[t]) ++ [0])=_
    rw [peelLeft_append,passWidthStack_append]
    exact (geoWidths_peelLeft 14 (Z++[t]) (passWidthStack [3] passBase) (by decide)).symm
  have H := bPhase3Recovers p q r a b c d e S (by
    unfold phase3Input
    rw [tail]
    simp only [w12Packet2,W0,List.nil_append,List.cons_append,passWidthStack,List.foldr_cons] at h
    simpa only [passWidthStack,
      show 2*p+8193=4194304*P+1 by dsimp [p]; omega,
      show 2*q+1023=3670016*P-321 by dsimp [q]; omega,
      show 2*r+1023=393216*P-25 by dsimp [r]; omega,
      show 2*a+1023=512*F+2*x+1 by dsimp [a,F]; omega,
      show 2*b+2057=128*F+2*y+1 by dsimp [b,F]; omega,
      show 2*c+521=32*F+2*z+1 by dsimp [c,F]; omega,
      show 2*d+137=8*F+2*u+1 by dsimp [d,F]; omega,
      show 2*e+41=2*F+2*v+1 by dsimp [e,F]; omega] using h)
  obtain ⟨j,k,X,GS,IS,ES,DS,LS⟩ := w12GeometryTail (u::v::Z) t
  have EQ : (d+67)::(e+19)::S=j::k::X := by
    rw [←GS]
    change (d+67)::(e+19)::S=geoArgs 14 (u::v::(Z++[t]))++[0]
    rw [geoArgs_twoHead]
    have M : arcPow (Z++[t])=4*P := by
      change 4^(Z++[t]).length=4*4^Z.length
      rw [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.pow_succ,Nat.mul_comm]
    rw [M]
    change (d+67)::(e+19)::S=(14*(4*(4*P))-1+u)::(14*(4*P)-1+v)::S
    rw [show d+67=14*(4*(4*P))-1+u by dsimp [d,F]; omega,
      show e+19=14*(4*P)-1+v by dsimp [e,F]; omega]
  have jd := (List.cons.inj EQ).1
  have kd := (List.cons.inj (List.cons.inj EQ).2).1
  have Sd := (List.cons.inj (List.cons.inj EQ).2).2
  rw [←jd,←kd,←Sd] at IS ES DS
  have charge : peelCharge 38 S.length=640*P-2 := by
    rw [peelCharge_formula,SZ,Nat.pow_add]
    change 40*(P*16)-2=_
    rw [Nat.mul_comm P,←Nat.mul_assoc]
  have B : ClockBudget (peelCharge 38 S.length) (phase3Recovered p q r a b c) := by
    rw [charge]
    unfold phase3Recovered
    refine ⟨by omega,?_,⟨by omega,?_,⟨by omega,?_,⟨by omega,?_,⟨by omega,?_,⟨by omega,?_,?_⟩⟩⟩⟩⟩⟩
    · change 640*P-2+1≤2*c+519; dsimp [c,F]; omega
    · change 4*(640*P-2)+1≤2*b+2049; dsimp [b,F]; omega
    · change 4*(4*(640*P-2))+1≤2*a+991; dsimp [a,F]; omega
    · change 4*(4*(4*(640*P-2)))+1≤2*r+895; dsimp [r]; omega
    · change 4*(4*(4*(4*(640*P-2))))+1≤2*q+513; dsimp [q]; omega
    · change 4*(4*(4*(4*(4*(640*P-2)))))+1≤2*p+2279; dsimp [p]; omega
    · change 23657%2=1; decide
  have H2 := bW12RecoveredToSplit (d+67) (e+19) (2*c+519) S
    [2*b+2049,2*a+991,2*r+895,2*q+513,2*p+2279,23657] (by simp) IS B H
  have J : 40*4^S.length-2=640*P-2 := by
    rw [SZ,Nat.pow_add]; change 40*(P*16)-2=_; rw [Nat.mul_comm P,←Nat.mul_assoc]
  rw [ES,DS,J] at H2
  have V : clockSweep (640*P-2) (phase3Recovered p q r a b c)=
      [1152*P+2*z+1,4608*P+2*y+1,18432*P+2*x+1,
        352256*P-25,3506176*P-319,3538944*P-3865,2621440*P+15465] := by
    simp only [phase3Recovered,clockSweep,List.cons.injEq,and_true,true_and]
    dsimp [p,q,r,a,b,c,F]
    repeat' constructor <;> omega
  have comb : (geoWidths 72 (u::v::Z)).reverse++clockSweep (640*P-2) (phase3Recovered p q r a b c)
        = (geoWidths 72 (x::y::z::u::v::Z)).reverse ++
            [352256*P-25,3506176*P-319,3538944*P-3865,2621440*P+15465] := by
    rw [V]
    have CZ : 72*4^(u::v::Z).length=1152*P := by
      change 72*4^(Z.length+2)=_
      rw [Nat.pow_add]; change 72*(P*16)=_; rw [Nat.mul_comm P,←Nat.mul_assoc]
    have CY : 72*4^(z::u::v::Z).length=4608*P := by
      change 72*4^(Z.length+3)=_
      rw [Nat.pow_add]; change 72*(P*64)=_; rw [Nat.mul_comm P,←Nat.mul_assoc]
    have CX : 72*4^(y::z::u::v::Z).length=18432*P := by
      change 72*4^(Z.length+4)=_
      rw [Nat.pow_add]; change 72*(P*256)=_; rw [Nat.mul_comm P,←Nat.mul_assoc]
    change (geoWidths 72 (u::v::Z)).reverse++_ =
      ((72*4^(y::z::u::v::Z).length+2*x+1)::(72*4^(z::u::v::Z).length+2*y+1)::
        (72*4^(u::v::Z).length+2*z+1)::geoWidths 72 (u::v::Z)).reverse++_
    rw [CX,CY,CZ]
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
  change MacroAt _ ⟨.mFL,_,(.Z,0)::(.W,2*(13+t)-6)::
    corePack ((geoWidths 72 (u::v::Z)).reverse++clockSweep (640*P-2) (phase3Recovered p q r a b c))⟩ at H2
  rw [comb,show 2*(13+t)-6=2*t+20 by omega] at H2
  have LP : 4^(6+S.length)=65536*P := by
    rw [SZ,show 6+(Z.length+2)=Z.length+8 by omega,Nat.pow_add]
    change P*65536=65536*P
    rw [Nat.mul_comm]
  have K : n+425847+((720*4^(6+S.length)-36*4^6)-(S.length+12)) =
      n+((47185920*P+278377)-Z.length) := by
    rw [LP,SZ,←Nat.mul_assoc 720]
    have L : Z.length≤P := by
      change Z.length≤4^Z.length
      generalize Z.length=k
      induction k with
      | zero => decide
      | succ k ih =>
        rw [Nat.pow_succ]
        have Q : 1≤4^k := Nat.one_le_pow _ _ (by decide)
        omega
    omega
  simp only [List.length_cons,List.length_nil,Nat.zero_add] at H2
  rw [K] at H2
  exact H2

#print axioms bW12Packet2ToSplit
def w12DFour (x y z u v t : Nat) (Z : List Nat) : Config :=
  ⟨.mEL,(.O,2)::(.W,61440*arcPow Z+2*x-2)::(.Z,1)::
       passWidthStack (geoWidths 60 (y::z::u::v::(Z++[t])) ++ [11]) passBase,
      [(.W,1),(.O,1),(.W,524288*arcPow Z-27),(.O,1),(.W,97),(.O,1),
        (.W,4194304*arcPow Z-31),(.O,1),(.W,129)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- The first two W12 sweeps do not take a special route: their
normal debits leave a penultimate W4. The inherited guard here
reserves the rest of the W12 branch, not the full ordinary arc. -/
theorem dFourW12FirstTwo {n : Nat} (x y z u v t : Nat) (Z : List Nat)
    (h : MacroAt n (w12DFour x y z u v t Z)) :
    MacroAt (n+(94371840*arcPow Z+12*Z.length+21076)) (w12Packet2 x y z u v t Z) := by
  let P := arcPow Z
  let W := y::z::u::v::(Z++[t])
  let D := Z++[t]
  let S := geoSlack 14 D ++ [1]
  let xa := 14*4^W.length+x-1
  let ya := 14*4^(z::u::v::D).length+y
  let za := 14*4^(u::v::D).length+z
  let ua := 14*4^(v::D).length+u
  let va := 14*4^D.length+v
  have Pp : 1≤P := arcPow_pos Z
  have Pd : 1≤4^W.length := Nat.one_le_pow _ _ (by decide)
  have SL : S.length=Z.length+2 := by simp [S,D,Nat.add_assoc]
  have VP : arcPow (va::S)=64*P := by
    change 4^(S.length+1)=_
    rw [SL,show Z.length+2+1=Z.length+3 by omega,Nat.pow_add]
    change P*64=64*P
    rw [Nat.mul_comm]
  have WL : 4^W.length=1024*P := by
    simp only [W,D,List.length_cons,List.length_append,List.length_nil,Nat.zero_add]
    change 4^(Z.length+5)=_
    rw [Nat.pow_add]; change P*1024=1024*P; rw [Nat.mul_comm]
  have VL : 4^(ya::za::ua::va::S).length=4096*P := by
    change 4^(S.length+4)=_
    rw [SL,show Z.length+2+4=Z.length+6 by omega,Nat.pow_add]
    change P*4096=4096*P; rw [Nat.mul_comm]
  have A : ya::za::ua::va::S=geoSlack 14 W++[1] := rfl
  have X : xa+1=14*4^W.length+x := by dsimp [xa]; omega
  have R : geoWidths 8 (ya::za::ua::va::S)=geoWidths 60 W++[11] := by
    rw [A,geoWidths_append]
    change geoWidths 32 (geoSlack 14 W)++[11]=_
    rw [geoWidths_slack]
  have R0 : geoWidths 0 ((xa+1)::ya::za::ua::va::S)=
      geoWidths 28 (x::W)++[3] := by
    rw [A,X]
    change geoWidths 0 (geoSlack 14 (x::W) ++ [1])=_
    rw [geoWidths_append]
    change geoWidths 0 (geoSlack 14 (x::W))++[3]=_
    rw [geoWidths_slack]
  have C := dFourClosedPasses12 2 xa ya za ua va S (by decide) (by
    rw [VP,VL]
    change MacroAt n ⟨.mEL,(.O,2)::
      (.W,256*(64*P)+2*(2*(4096*P)+xa))::(.Z,1)::
      passWidthStack (geoWidths 8 (ya::za::ua::va::S)) passBase,
      [(.W,1),(.O,1),(.W,8192*(64*P)-27),(.O,1),(.W,97),(.O,1),
        (.W,65536*(64*P)-31),(.O,1),(.W,129)]⟩
    rw [R,
      show 8192*(64*P)=524288*P by rw [←Nat.mul_assoc],
      show 65536*(64*P)=4194304*P by rw [←Nat.mul_assoc],
      show 256*(64*P)+2*(2*(4096*P)+xa)=61440*P+2*x-2 by dsimp [xa]; rw [WL]; omega]
    exact h)
  have Htime : 1474560*(64*P)+6*0+12*(va::S).length+21040=
      94371840*P+12*Z.length+21076 := by
    rw [←Nat.mul_assoc]
    simp only [List.length_cons,SL]
    omega
  rw [VP] at C
  have Ht : 1474560*(64*P)+12*(va::S).length+21040=
      94371840*P+12*Z.length+21076 := by simpa only [Nat.mul_zero,Nat.add_zero] using Htime
  rw [Ht,
    show 65536*(64*P)=4194304*P by rw [←Nat.mul_assoc],
    show 57344*(64*P)=3670016*P by rw [←Nat.mul_assoc],
    show 6144*(64*P)=393216*P by rw [←Nat.mul_assoc],
    show 2*2-4=0 by decide,R0] at C
  simpa only [w12Packet2,List.cons_append,List.nil_append] using C

#print axioms dFourW12FirstTwo
set_option maxRecDepth 8192 in
/-- Complete W12 D4-to-D2 rollover on a geometric inherited
packet of arbitrary depth. It deletes the penultimate word and
produces the next D2 with sixty-four times the starting scale. -/
theorem dFourW12ToDTwo {n : Nat} (x y z u v t : Nat) (Z : List Nat)
    (h : MacroAt n (w12DFour x y z u v t Z)) :
    MacroAt (n+(566231040*arcPow Z+30*Z.length+299953))
      ⟨.mEL,(.O,2)::passWidthStack
        ((3145728*arcPow Z+15464)::(2359296*arcPow Z-3865)::(3211264*arcPow Z-319)::
          (278528*arcPow Z-25)::geoWidths 0 (x::y::z::u::v::(Z++[t]))) passBase,
      [(.W,1),(.O,1),(.W,16777216*arcPow Z-1),(.O,1),(.W,9)]⟩ := by
  let P := arcPow Z
  have Pp : 1≤P := arcPow_pos Z
  have H := dFourW12FirstTwo x y z u v t Z h
  have H2 := bW12Packet2ToSplit x y z u v t Z H
  have GP : arcPow (z::u::v::Z)=64*P := by
    change 4^(Z.length+3)=64*P
    rw [Nat.pow_add]
    change P*64=64*P
    rw [Nat.mul_comm]
  have H3 := fW12PostSplitToD2 x y t (z::u::v::Z) (by
    rw [GP,←Nat.mul_assoc 5504,←Nat.mul_assoc 54784,←Nat.mul_assoc 55296,←Nat.mul_assoc 40960]
    exact H2)
  have L : (z::u::v::Z).length=Z.length+3 := by simp [Nat.add_assoc]
  have Za : Z.length≤4^Z.length := by
    generalize Z.length=k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ]
      have K : 1≤4^k := Nat.one_le_pow _ _ (by decide)
      omega
  have A : Z.length≤P := Za
  have T : n+(94371840*P+12*Z.length+21076)+((47185920*P+278377)-Z.length)+
      (6635520*arcPow (z::u::v::Z)+19*(z::u::v::Z).length+443)
      = n+(566231040*P+30*Z.length+299953) := by
    rw [GP,L,←Nat.mul_assoc 6635520]
    omega
  rw [T,GP,←Nat.mul_assoc 49152,←Nat.mul_assoc 36864,←Nat.mul_assoc 50176,
    ←Nat.mul_assoc 4352,←Nat.mul_assoc 262144] at H3
  exact H3

#print axioms dFourW12ToDTwo
/-- The guarded W12 theorem's input shape is exactly the recorded
D4 packet at macro boundary 300045207604. This is a configuration
identity, not a proof of reaching the boundary from blank. -/
theorem w12RecordedPacketMatches :
    w12DFour 605114205 4696262814 212145346 4252544 107315 6121 [96556,3641] =
      ⟨.mEL,[(.O,2),(.W,1211211448),(.Z,1),(.W,9392771389),(.Z,1),(.W,424352133),
          (.Z,1),(.W,8520449),(.Z,1),(.W,218471),(.Z,1),(.W,194073),(.Z,1),
          (.W,7523),(.Z,1),(.W,12303),(.Z,1),(.W,11),(.Z,1),(.W,1),(.O,1)],
        [(.W,1),(.O,1),(.W,8388581),(.O,1),(.W,97),(.O,1),(.W,67108833),(.O,1),(.W,129)]⟩ := by
  rfl

#print axioms w12RecordedPacketMatches
