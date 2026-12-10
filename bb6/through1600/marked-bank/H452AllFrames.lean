import H452CoreFrame
import H452LiteralFrameE
import H452LiteralFrameAB

namespace BB6.H452.Symbolic

theorem literal_addLeftContext (u : SL) (s : SymConfig) (H : 3≤s.L.length) :
    literal (addLeftContext u s) = (literal s).map (addLeftContext u) := by
  obtain ⟨mode,L,R⟩ := s
  change 3≤L.length at H
  cases mode
  · exact literalAR_addLeftContext L u R (by omega)
  · exact literalBR_addLeftContext L u R (by omega)
  · exact literalCL_addLeftContext L u R H
  · exact literalEL_addLeftContext L u R H
  · exact literalFL_addLeftContext L u R H

theorem tickKeepsContext : TickKeepsContext := by
  intro f s t u k H R
  cases f with
  | true => exact core_addLeftContext u R
  | false =>
    have H' : 3≤s.L.length := by omega
    simp only [tick,Bool.false_eq_true,ite_false] at R ⊢
    rw [literal_addLeftContext u s H']
    cases E : literal s with
    | none => simp [E] at R
    | some v =>
      simp only [E,Option.map_some,Option.some.injEq,Prod.mk.injEq] at R
      obtain ⟨rfl,rfl⟩ := R
      rfl

#print axioms literal_addLeftContext
#print axioms tickKeepsContext
end BB6.H452.Symbolic
