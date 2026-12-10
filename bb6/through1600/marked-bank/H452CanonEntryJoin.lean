import H452CanonEntryRightFold
import H452CanonEntryLeftCalc
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem entryShape (e : Nat → Nat) :
    interp e (addLeftContext deepC ContextPart5008Done) = h452Normalize33Frame (RX e) (WX e) [(.O,1)] := by
  change (⟨.mBR,evalL e (ContextPart5008Done.L++deepC),evalR e ContextPart5008Done.R⟩ : Config) = _
  have E (L₁ L₂ : List (TokL × Nat)) (R₁ R₂ : List (TokR × Nat))
      (L : L₁=L₂) (R : R₁=R₂) : (⟨.mBR,L₁,R₁⟩ : Config)=⟨.mBR,L₂,R₂⟩ := by
    subst L₂
    subst R₂
    rfl
  exact E _ _ _ _ (entryL e) (entryR e)

#print axioms entryShape
end BB6.H452.Symbolic.CanonJoin
