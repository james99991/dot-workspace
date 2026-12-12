import H452AtomicDirect
import H452OlderStencil

namespace BB6.H452.OlderSource
open Backward ShortRail MixedTile AtomicCover

def relay (X R : Stream) : Cfg := cfg .C (false ::: false ::: true ::: X) (true ::: false ::: false ::: R)
def fork (Y R : Stream) : Cfg := cfg .C (false ::: false ::: Y) (false ::: true ::: false ::: false ::: false ::: R)

theorem relaySteps (X R : Stream) : walk 3 (relay X R) = some (mixedEntrance X R) := by
  have H1 : step (relay X R) = some (cfg .A (true ::: true ::: false ::: true ::: X) (false ::: false ::: R)) :=
    stepR (by rfl) _ _
  have H2 : step (cfg .A (true ::: true ::: false ::: true ::: X) (false ::: false ::: R)) =
       some (cfg .F (true ::: false ::: true ::: X) (false ::: false ::: false ::: R)) := stepL (by rfl) _ _
  have H3 : step (cfg .F (true ::: false ::: true ::: X) (false ::: false ::: false ::: R)) =
       some (mixedEntrance X R) := stepL (by rfl) _ _
  simp [walk,H1,H2,H3]

theorem forkStep (Y R : Stream) : step (fork Y R) = some (mixedEntrance (false ::: Y) R) :=
  stepR (by rfl) _ _

private theorem fromA {X R : Stream}
    (h : Reach (cfg .A (true ::: true ::: false ::: true ::: X) (false ::: false ::: R))) :
    Reach (relay X R) :=
  AtomicStencil.AL1101R00.reduce _ _ h

def RelayFamily : Prop :=
  ∃ (G : Stream) (U : List TileKind) (X R : Stream),
    Gate G ∧ readWord U G = (true ::: true ::: X) ∧ Reach (relay X R)

def ForkFamily : Prop :=
  ∃ (G : Stream) (U : List TileKind) (R : Stream),
    Gate G ∧ Reach (fork (readWord U G) R)

/-- Stops come from one of two exact earlier C0 tape languages, after removal
of an all-length blank-unreachable branch. -/
theorem haltIffOlderSources :
    (∃ s, Reach s ∧ step s = none) ↔ RelayFamily ∨ ForkFamily := by
  rw [AtomicDirect.haltIffMixedA0]
  constructor
  · rintro ⟨G,U,X,R,g,E,h⟩
    cases U with
    | nil =>
      rcases g with ⟨L,eq,odd⟩|⟨L,eq,odd⟩
      · have HX : X = (false ::: false ::: L) := by
          funext i
          exact (congrFun (E.symm.trans eq) (i+2))
        subst X
        rcases AtomicStencil.AL0100R1000.reduce L R h with j|j
        · exact False.elim (AtomicDirect.noOlderDirect L R odd j)
        · exact Or.inl ⟨G,[],_,R,Or.inl ⟨L,eq,odd⟩,E,fromA j⟩
      · have HX : X = (true ::: false ::: false ::: L) := by
          funext i
          exact (congrFun (E.symm.trans eq) (i+2))
        subst X
        exact Or.inl ⟨G,[],_,R,Or.inr ⟨L,eq,odd⟩,E,fromA (AtomicStencil.AL011R1000.reduce _ _ h)⟩
    | cons k U =>
      cases k with
      | A =>
        have HX : X = (true ::: false ::: readWord U G) := by
          funext i
          exact (congrFun E (i+2)).symm
        subst X
        exact Or.inl ⟨G,.A::U,_,R,g,E,fromA (AtomicStencil.AL011R1000.reduce _ _ h)⟩
      | B =>
        obtain ⟨Y,EY⟩ := wordTwoHead g U
        have HX : X = (false ::: readWord U G) := by
          funext i
          exact (congrFun E (i+2)).symm
        subst X
        have H' : Reach (mixedEntrance (false ::: true ::: true ::: Y) R) := by
          rw [← EY]; exact h
        rcases AtomicStencil.AL0101R1000.reduce _ _ H' with j|j
        · exact Or.inr ⟨G,U,R,g,by rw [EY]; exact j⟩
        · exact Or.inl ⟨G,.B::U,_,R,g,E,by rw [EY]; exact fromA j⟩
  · rintro (⟨G,U,X,R,g,E,h⟩|⟨G,U,R,g,h⟩)
    · exact ⟨G,U,X,R,g,E,walkReach h (relaySteps X R)⟩
    · exact ⟨G,.B::U,_,R,g,rfl,Reach.next h (forkStep _ _)⟩

#print axioms relaySteps
#print axioms forkStep
#print axioms haltIffOlderSources
end BB6.H452.OlderSource
