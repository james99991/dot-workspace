import H452DigitSurplusLift
import H452MixedTallExitPrepared
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.all false

/-- Add twice each supplied increment to a prefix, leaving the
remaining widths exactly as given. Excess increments are ignored. -/
def addDigitPrefixEven : List Nat → List Nat → List Nat
  | [], U => U
  | _, [] => []
  | k::K, x::U => (x+2*k)::addDigitPrefixEven K U

theorem h452DigitPrefixOffsets (K U : List Nat) :
    H452RailEvenOffset U (addDigitPrefixEven K U) := by
  induction K generalizing U with
  | nil =>
    induction U with
    | nil => exact .nil
    | cons h U ih =>
      change H452RailEvenOffset (h::U) ((h+2*0)::U)
      exact .cons ih
  | cons k K ih =>
    cases U with
    | nil => exact .nil
    | cons h U => exact .cons (ih U)

theorem h452DigitPrefixDrop (K U : List Nat) (k : Nat) (H : K.length≤k) :
    (addDigitPrefixEven K U).drop k=U.drop k := by
  induction K generalizing U k with
  | nil => rfl
  | cons z K ih =>
    cases U with
    | nil => rfl
    | cons x U =>
      cases k with
      | zero => simp at H
      | succ k =>
        change (addDigitPrefixEven K U).drop k=U.drop k
        exact ih U k (by simpa only [List.length_cons,Nat.succ_le_succ_iff] using H)

/-- Reuse the existing 516-digit clock, final right bank, and tall
exit for all even surpluses in the consumed prefix. The new
left tape uses the actual, possibly larger promoted widths. -/
theorem h452MixedTallExitSurplus516 {n : Nat} (R : List Nat) (L : DigitLeftFrame)
    (O : H452RailEvenOffset mixedPreparedBase R)
    (T : mixedPreparedBase.drop mixedScheduleBase.length=R.drop mixedScheduleBase.length)
    (H : MacroAt n ⟨.mBR,L.tape,oddRelayFeed R⟩) :
    let E := digitLeftRun mixedScheduleBase R L
    MacroAt (n+mixedElapsedBase+4589)
      ⟨.mBR,(.O,1)::(.W,2*E.a+6)::(.O,1)::(.W,E.z+4)::E.tail,
        (.W,8)::corePack (clockSweep 16 mixedExitTailBase)⟩ := by
  have B : ∀ m ∈ mixedScheduleBase,m≤3 := by
    have V : (mixedScheduleBase.all (fun m => decide (m≤3))) = true := by decide +kernel
    intro m I
    exact of_decide_eq_true ((List.all_eq_true.mp V) m I)
  have E := h452DigitExactLift mixedScheduleBase mixedPreparedBase R L B O h452MixedPreparedBase516 T H
  rw [mixedElapsedBaseExact,mixedEndingBaseExact,show mixedEndingBase=11::mixedExitTailBase from rfl] at E
  have F := h452MixedEndingBaseCanExit
  rw [show mixedEndingBase=11::mixedExitTailBase from rfl] at F
  have N : mixedExitTailBase ≠ [] := by intro V; contradiction
  have G := h452DigitHeadExit _ _ N F E
  rw [show coreCount mixedExitTailBase.length=4589 by decide +kernel] at G
  exact G

#print axioms h452DigitPrefixOffsets
#print axioms h452DigitPrefixDrop
#print axioms h452MixedTallExitSurplus516
end BB6.H452
