import H452MixedExactPrepared
namespace BB6.H452
set_option maxHeartbeats 1500000

/-- A physical W12 cannot re-enter the mixed-phase 19-width head
guard, but can still pay its first ordinary tall core. The left tail
is arbitrary. This is a safe exit, not a halting witness. -/
theorem h452DigitHeadExit {n : Nat} (L : DigitLeftFrame) (R : List Nat)
    (N : R≠[]) (F : ClockBudget 4 (11::R))
    (H : MacroAt n ⟨.mBR,L.tape,oddRelayFeed (11::R)⟩) :
    MacroAt (n+coreCount R.length)
      ⟨.mBR,(.O,1)::(.W,2*L.a+6)::(.O,1)::(.W,L.z+4)::L.tail,
        (.W,8)::corePack (clockSweep 16 R)⟩ := by
  cases R with
  | nil => exact (N rfl).elim
  | cons w R =>
    have W := bBuriedFloorTallCore (2*L.a+5) 11 (w::R) ((.O,1)::(.W,L.z+4)::L.tail) F H
    simpa [clockSweep,Nat.add_assoc,dTwoBuriedCoreOutput] using W

theorem h452MixedEndingBaseCanExit : ClockBudget 4 mixedEndingBase := by simp [mixedEndingBase,mixedEndingPlusFour,ClockBudget]
theorem h452MixedEndingPlusFourCanExit : ClockBudget 4 mixedEndingPlusFour := by simp [mixedEndingBase,mixedEndingPlusFour,ClockBudget]

#print axioms h452DigitHeadExit
#print axioms h452MixedEndingBaseCanExit
#print axioms h452MixedEndingPlusFourCanExit
end BB6.H452
