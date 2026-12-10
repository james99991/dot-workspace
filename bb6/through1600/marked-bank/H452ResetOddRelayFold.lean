import H452ResetFFork

namespace BB6.H452
set_option maxHeartbeats 1500000

def resetOddRelayFeed (W : List Nat) : List (TokR × Nat) :=
  W.foldr (fun w R => (.O,1)::(.W,2*w+1)::R) []

def resetOddRelayWrite (a : Nat) (L : List (TokL × Nat)) : List Nat → Nat × List (TokL × Nat)
  | [] => (a,L)
  | b::W => resetOddRelayWrite b ((.O,1)::(.W,2*a+1)::L) W

/-- Turn over the two synchronized head words; the shared carrier
keeps one odd head and deposits the previous head as an even rail. -/
theorem h452ResetOddRelay7 {n : Nat} (a b : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mAR,(.O,0)::(.W,2*a+2)::L,(.O,1)::(.W,2*b+1)::R⟩) :
    MacroAt (n+7) ⟨.mAR,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,2*a+1)::L,R⟩ := by
  have H1 : MacroAt (n+1)
      ⟨.mFL,(.O,0)::(.W,2*a+2)::L,(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2)
      ⟨.mBR,(.O,2)::(.W,2*a+1)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3)
      ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+1)::L,(.O,0)::(.W,2*b+1)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4)
      ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+1)::L,(.Z,0)::(.W,2*b+1)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5)
      ⟨.mBR,(.O,3)::(.W,2*a+1)::L,(.O,0)::(.Z,0)::(.W,2*b+1)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6)
      ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*a+1)::L,(.W,2*b+1)::R⟩ := .next H5 (by core_step)
  exact .next H6 (by core_step)

/-- Both sides of the actual reset fork use this same seven-move
turnover on the remaining even bank. No left suffix cell is used. -/
theorem h452ResetOddRelayFold {n : Nat} (a : Nat) (L : List (TokL × Nat)) (W : List Nat)
    (H : MacroAt n ⟨.mAR,(.O,0)::(.W,2*a+2)::L,resetOddRelayFeed W⟩) :
    MacroAt (n+7*W.length)
      ⟨.mAR,(.O,0)::(.W,2*(resetOddRelayWrite a L W).1+2)::(resetOddRelayWrite a L W).2,[]⟩ := by
  induction W generalizing n a L with
  | nil => simpa [resetOddRelayFeed,resetOddRelayWrite] using H
  | cons b W ih =>
    have H1 := h452ResetOddRelay7 a b L (resetOddRelayFeed W) H
    have K := ih b ((.O,1)::(.W,2*a+1)::L) H1
    have E : n+7+7*W.length=n+7*(W.length+1) := by omega
    simpa only [resetOddRelayWrite,List.length_cons,E] using K

#print axioms h452ResetOddRelay7
#print axioms h452ResetOddRelayFold
end BB6.H452
