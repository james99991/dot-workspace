import H452DeepGate110010
import H452DeepGate1110010
import H452DeepGate1100111
import H452DeepGate11100111

namespace BB6.H452.DeepGate
open BB6.H452.Backward BB6.H452.GateRightPrefix

def DeepCGate (T : Int → Bool) : Prop :=
  (LeftPrefixOdd (readsLeft T) [true,true,false,false] ∧ L110010.Allowed T) ∨
  (LeftPrefixOdd (readsLeft T) [true,true,true,false,false] ∧ L1110010.Allowed T)

theorem deepRightNecessary {T : Int → Bool} (hr : Reach ⟨.C,T⟩)
    (left : LeftPrefixOdd (readsLeft T) [true,true,false,false] ∨
            LeftPrefixOdd (readsLeft T) [true,true,true,false,false]) : DeepCGate T := by
  have hc := earlierCRightNecessary hr left
  rcases left with two | three
  · refine Or.inl ⟨two,?_⟩
    obtain ⟨h0,h1,h2,h3,k,run,stop⟩ := two
    have h4 : T (-4) = true := run 0 (by omega)
    cases k with
    | zero => exact L110010.rightNecessary hr hc stop h4 h3 h2 h1 h0
    | succ k =>
      have h5 : T (-5) = true := run 1 (by omega)
      have h6 : T (-6) = true := run 2 (by omega)
      exact L1100111.rightNecessary hr hc h6 h5 h4 h3 h2 h1 h0
  · refine Or.inr ⟨three,?_⟩
    obtain ⟨h0,h1,h2,h3,h4,k,run,stop⟩ := three
    have h5 : T (-5) = true := run 0 (by omega)
    cases k with
    | zero => exact L1110010.rightNecessary hr hc stop h5 h4 h3 h2 h1 h0
    | succ k =>
      have h6 : T (-6) = true := run 1 (by omega)
      have h7 : T (-7) = true := run 2 (by omega)
      exact L11100111.rightNecessary hr hc h7 h6 h5 h4 h3 h2 h1 h0

theorem literal_halt_iff_reachable_deep_c :
    (∃ s, Reach s ∧ step s = none) ↔ ∃ T, Reach ⟨.C,T⟩ ∧ DeepCGate T := by
  rw [literal_halt_iff_reachable_c_pair]
  constructor
  · rintro ⟨T,hr,l⟩
    exact ⟨T,hr,deepRightNecessary hr l⟩
  · rintro ⟨T,hr,l|l⟩
    · exact ⟨T,hr,Or.inl l.1⟩
    · exact ⟨T,hr,Or.inr l.1⟩

#print axioms literal_halt_iff_reachable_deep_c
end BB6.H452.DeepGate
