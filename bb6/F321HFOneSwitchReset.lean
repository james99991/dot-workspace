import F321HFOneSwitch
import F321ResetOneParity
namespace BB6.F321

/-- Applies the necessary classification directly to an actual
preceding counter transition. Its predecessor is still not asserted
reachable from the blank seed. -/
theorem oneSwitchAfterRealOutput (a d s t h m : Nat) (Dph : d=1 ∨ d=2)
    (Entry : step s t=some (a,d)) (M : 1≤m)
    (H : ∀ j<h, highBlockGood a d j)
    (F : ∀ j<m, farBlockGood (a+d+h-((d+3)*2^h-3)) ((d+3)*2^h-3) j)
    (G : ∃ k, run (h+m) (a,d) = some (k+1,k)) :
    m=1 ∧ d=1 ∧ h%6=4 ∧ 7*(a+d+h+4)+1=32*2^h := by
  apply oneSwitchResetNecessary a d h m Dph _ M H F G
  intro E
  subst d
  exact f321AnyOutputInPhaseOneEven s t a Entry
#print axioms oneSwitchAfterRealOutput
end BB6.F321
