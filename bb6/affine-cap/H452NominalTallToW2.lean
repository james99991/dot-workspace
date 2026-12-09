import H452NominalTallThrough812
import H452TallCutTail
import H452AffineRepairFullFixture
import H452TallUnpaidBridge

namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096

def nominalTallW2 :=
  (h452TallCutRunDigits [0,0,3,2,2] tallBatch800to812Target).getD tallBatch800to812Target

theorem h452NominalTallW2Cert :
    h452TallCutRunDigits [0,0,3,2,2] tallBatch800to812Target = some nominalTallW2 := by decide +kernel

/-- Literal W2 is stored as one. This checks the exact endpoint, not
that the machine halts at it or that a full tall core can be paid. -/
theorem h452NominalTallW2Shape :
    nominalTallW2.head=1 ∧ nominalTallW2.rails.length=3 := by decide +kernel

theorem h452NominalTallFromFailedB (t : Nat) (T : List (TokL × Nat))
    (h : MacroAt (tallBatch0to32Source.frame t T).time (tallBatch0to32Source.frame t T).config) :
    MacroAt (nominalTallW2.frame t T).time (nominalTallW2.frame t T).config := by
  have K := h452NominalTallThrough812 t T h
  exact h452TallCutRunDigits_sound _ _ _
    (h452TallCutRunDigits_frame _ _ _ t T h452NominalTallW2Cert) K

private theorem nominalTallFrameRight :
    tallBatch0to32Source.head::tallBatch0to32Source.rails =
      clockSweep (6*fixturePeriods 556) (fixturePrefix++fixtureEnd 556) := by decide +kernel

private theorem nominalTallFrameLeft :
    tallBatch0to32Source.time=0 ∧ tallBatch0to32Source.a=0 ∧
      tallBatch0to32Source.suffix=[] := by decide

/-- From the unrefilled nominal F-four fixture to the first unpaid
local W2 entry, including every successful child selected by 3^81200322. -/
theorem h452NominalF4ToUnpaidW2 (n : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*fixtureFuel)::T,
       (.Z,0)::(.O,0)::(.W,fixtureHead0)::corePack (fixtureHead1::(fixturePrefixTail++fixtureEnd 556))⟩) :
    let t := n+fixturePeriods 556 * fFourCount (fixturePrefixTail++fixtureEnd 556).length+1
    let T' := (.Z,0)::(.W,2*(fixtureFuel-fixturePeriods 556))::T
    MacroAt (nominalTallW2.frame t T').time (nominalTallW2.frame t T').config := by
  dsimp only
  obtain ⟨d,e,S,D,H,_⟩ := h452RealF4Jump n 556 T h
  have K := h452F4ExitToTallB S T H
  have W := nominalTallFrameRight.trans D
  obtain ⟨E0,E1⟩ := List.cons.inj W
  apply h452NominalTallFromFailedB
  have hL := nominalTallFrameLeft
  simpa only [TallCutEntry.frame,TallCutEntry.config,hL.1,hL.2.1,hL.2.2,List.nil_append,
    Nat.add_zero,E0,E1] using K

theorem h452NominalF4PastUnpaidW2 (n : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*fixtureFuel)::T,
       (.Z,0)::(.O,0)::(.W,fixtureHead0)::corePack (fixtureHead1::(fixturePrefixTail++fixtureEnd 556))⟩) :
    let t := n+fixturePeriods 556 * fFourCount (fixturePrefixTail++fixtureEnd 556).length+1
    let T' := (.Z,0)::(.W,2*(fixtureFuel-fixturePeriods 556))::T
    MacroAt ((nominalTallW2.frame t T').time+7)
      ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,nominalTallW2.a+2)::(nominalTallW2.suffix++T'),
        (.O,0)::(.Z,0)::(.O,0)::(.W,nominalTallW2.rails.headD 0)::corePack nominalTallW2.rails.tail⟩ := by
  dsimp only
  have K := h452NominalF4ToUnpaidW2 n T h
  dsimp only at K
  have RL : nominalTallW2.rails = nominalTallW2.rails.headD 0 :: nominalTallW2.rails.tail := by
    cases C : nominalTallW2.rails with
    | nil =>
      have A := h452NominalTallW2Shape.2
      rw [C] at A
      cases A
    | cons h t => rfl
  simp only [TallCutEntry.frame,TallCutEntry.config,h452NominalTallW2Shape.1] at K
  have E := congrArg corePack RL
  rw [E] at K
  exact h452TallUnpaidW2ToEvenB _ _ _ _ K

private def recover0 := nominalTallW2.rails.headD 0
private def recover1 := nominalTallW2.rails.tail.headD 0
private def recover2 := nominalTallW2.rails.tail.tail.headD 0
private theorem recoverTail : nominalTallW2.rails.tail=[recover1,recover2] := by decide +kernel
private theorem recoverOdd : 3≤recover0 ∧ recover0%2=1 := by decide +kernel
private theorem recoverBudget : ClockBudget 4 [recover1,recover2] := by
  apply checkClockBudgetAgedSound
  decide +kernel

/-- The nominal failed route rejoins a payable two-rail tall core.
The two literal bridges and the complete 269-step core are checked. -/
theorem h452NominalF4FirstRecoveredCore (n : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*fixtureFuel)::T,
       (.Z,0)::(.O,0)::(.W,fixtureHead0)::corePack (fixtureHead1::(fixturePrefixTail++fixtureEnd 556))⟩) :
    let t := n+fixturePeriods 556 * fFourCount (fixturePrefixTail++fixtureEnd 556).length+1
    let T' := (.Z,0)::(.W,2*(fixtureFuel-fixturePeriods 556))::T
    ∃ d S, clockSweep 4 [recover1,recover2] = d::S ∧
      MacroAt ((nominalTallW2.frame t T').time+283)
        ⟨.mBR,(.O,1)::(.W,recover0-1)::(.O,1)::(.W,1)::(.O,1)::(.W,nominalTallW2.a+2)::(nominalTallW2.suffix++T'),
          (.W,d+1)::corePack S⟩ := by
  dsimp only
  have K := h452NominalF4PastUnpaidW2 n T h
  dsimp only at K
  rw [recoverTail] at K
  have R : ∃ b, recover0=2*b+1 := ⟨(recover0-1)/2,by have E := recoverOdd; omega⟩
  obtain ⟨b,R⟩ := R
  change MacroAt _ ⟨.mBR,_,(.O,0)::(.Z,0)::(.O,0)::(.W,recover0)::(.O,1)::(.W,recover1)::corePack [recover2]⟩ at K
  rw [R] at K
  obtain ⟨d,S,ED,P⟩ := corePlanOfBudget recover1 [recover2] recoverBudget
  have J := h452TallUnpaidEvenBToTall (nominalTallW2.a+2) b recover1 _ (corePack [recover2]) K
  have A : recover0-2+2=2*b+1 := by have E := recoverOdd; omega
  have AO : recover0-2+1=recover0-1 := by have E := recoverOdd; omega
  rw [←A] at J
  obtain ⟨H,_,_⟩ := P.runWithNoEThree (recover0-2) _ _ J
  refine ⟨d,S,ED,?_⟩
  simpa only [AO,List.length_cons,List.length_nil,show coreCount 1=269 by decide,Nat.add_assoc] using H

#print axioms h452NominalF4FirstRecoveredCore
#print axioms h452NominalF4PastUnpaidW2
#print axioms h452NominalTallW2Cert
#print axioms h452NominalTallW2Shape
#print axioms h452NominalTallFromFailedB
#print axioms h452NominalF4ToUnpaidW2
end BB6.H452
