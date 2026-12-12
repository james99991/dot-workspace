import H452AtomicCover
namespace BB6.H452.AtomicCover
open BB6.H452.Backward BB6.H452.ShortRail BB6.H452.MixedTile BB6.H452.AtomicInverse

def mixedEntrance (X R : Stream) : Cfg :=
  cfg .A (false ::: true ::: X) (true ::: false ::: false ::: false ::: R)

/-- An exact A0 entrance, two defined moves before a mixed C0 source. -/
theorem twoEntrance (X R : Stream) :
    (Reach (shortOrigin (true ::: true ::: X) R) ↔ Reach (mixedEntrance X R)) ∧
    walk 2 (mixedEntrance X R) = some (shortOrigin (true ::: true ::: X) R) := by
  have t1 : step (mixedEntrance X R) =
      some (cfg .B (true ::: true ::: true ::: X) (false ::: false ::: false ::: R)) :=
    stepR (by rfl) _ _
  have t2 : step (cfg .B (true ::: true ::: true ::: X) (false ::: false ::: false ::: R)) =
      some (shortOrigin (true ::: true ::: X) R) := stepR (by rfl) _ _
  have W : walk 2 (mixedEntrance X R)=some (shortOrigin (true ::: true ::: X) R) := by
    simp [walk,t1,t2]
  exact ⟨⟨BB6.H452.AtomicStencil.L0011R00.reduce X R,fun H=> walkReach H W⟩,W⟩

theorem wordTwoHead {G : Stream} (g : Gate G) (U : List TileKind) :
    ∃ X, readWord U G = (true ::: true ::: X) := by
  cases U with
  | nil =>
    rcases g with ⟨L,rfl,_⟩|⟨L,rfl,_⟩
    · exact ⟨false ::: false ::: L,rfl⟩
    · exact ⟨true ::: false ::: false ::: L,rfl⟩
  | cons k U =>
    cases k
    · exact ⟨true ::: false ::: readWord U G,rfl⟩
    · exact ⟨false ::: readWord U G,rfl⟩

def MixedC0 : Prop :=
  ∃ (G : Stream) (U : List TileKind) (R : Stream),
    Gate G ∧ Reach (shortOrigin (readWord U G) R)

def MixedA0 : Prop :=
  ∃ (G : Stream) (U : List TileKind) (X R : Stream),
    Gate G ∧ readWord U G = (true ::: true ::: X) ∧ Reach (mixedEntrance X R)

theorem mixedC0IffA0 : MixedC0 ↔ MixedA0 := by
  constructor
  · rintro ⟨G,U,R,g,r⟩
    obtain ⟨X,E⟩ := wordTwoHead g U
    rw [E] at r
    exact ⟨G,U,X,R,g,E,(twoEntrance X R).1.mp r⟩
  · rintro ⟨G,U,X,R,g,E,r⟩
    exact ⟨G,U,R,g,by rw [E]; exact (twoEntrance X R).1.mpr r⟩

#print axioms mixedC0IffA0
end BB6.H452.AtomicCover
