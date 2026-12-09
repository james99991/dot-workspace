import H452NominalTallToW2
import H452TallRecoveryFromSource

namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096

private def w := nominalTallW2.rails.headD 0
private def c := nominalTallW2.rails.tail.headD 0
private def d := nominalTallW2.rails.tail.tail.headD 0
private theorem rails : nominalTallW2.rails=[w,c,d] := by decide +kernel
private theorem tall : 7≤w ∧ w%2=1 := by decide +kernel
private theorem paid : ClockBudget 24 [c,d] := by
  apply checkClockBudgetAgedSound
  decide +kernel

/-- The nominal prepared W2 trace now passes three recovered cores.
The intervening small turns are literal macro transitions. -/
theorem h452NominalF4ThirdRecoveredCore (n : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*fixtureFuel)::T,
       (.Z,0)::(.O,0)::(.W,fixtureHead0)::corePack (fixtureHead1::(fixturePrefixTail++fixtureEnd 556))⟩) :
    let t := n+fixturePeriods 556 * fFourCount (fixturePrefixTail++fixtureEnd 556).length+1
    let T' := (.Z,0)::(.W,2*(fixtureFuel-fixturePeriods 556))::T
    ∃ e U, clockSweep 4 ((w-2)::clockSweep 8 [c,d])=e::U ∧
      MacroAt ((nominalTallW2.frame t T').time+1710)
        ⟨.mBR,(.O,1)::(.W,nominalTallW2.a+3)::(nominalTallW2.suffix++T'),
          (.W,e+1)::corePack U⟩ := by
  dsimp only
  have K := h452NominalF4ToUnpaidW2 n T h
  dsimp only at K
  simp only [TallCutEntry.frame,TallCutEntry.config,h452NominalTallW2Shape.1,rails,corePack] at K
  obtain ⟨e,U,E,H⟩ := h452TallW2ThirdRecoveredCore [d] _ tall paid K
  refine ⟨e,U,E,?_⟩
  have T0 (u : Nat) : u+39+2*269+1133=u+1710 := by omega
  have E0 : nominalTallW2.a+2+1=nominalTallW2.a+3 := by omega
  simp only [List.length_cons,List.length_nil,Nat.zero_add,
    show (1:Nat)+1=2 by decide,show coreCount 1=269 by decide,
    show coreCount 2=1133 by decide,T0,E0] at H
  exact H

#print axioms h452NominalF4ThirdRecoveredCore
end BB6.H452
