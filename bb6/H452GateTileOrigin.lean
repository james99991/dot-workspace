import H452ShortOriginTransport
import H452DeepOrigin110010
import H452DeepOrigin1100111
import H452DeepOrigin1110010
import H452DeepOrigin11100111

namespace BB6.H452.GateTileOrigin
open BB6.H452.Backward BB6.H452.ShortOriginTransport BB6.H452.DeepGate.Origin
open BB6.H452.DeepGate.Origin.L111

def AtGateArm (s : Cfg) : Prop :=
  patternHolds L110010.p0 s ∨ patternHolds L1100111.p0 s ∨
  patternHolds L1110010.p0 s ∨ patternHolds L11100111.p0 s

private theorem fromEarlier {s u : Cfg} (hr : Reach u) (mode : u.mode=.C)
    (left : LeftSeven u.tape) (t : walk 7 u = some s) :
    ∃ v, Reach v ∧ CHead v ∧ (∀ i ≥ 1, v.tape i=s.tape (i+7)) ∧ walk 7 v=some s := by
  rcases u with ⟨q,T⟩
  change q=.C at mode
  subst q
  obtain ⟨U,w,shift⟩ := longRun left
  have E : s=⟨.C,U⟩ := Option.some.inj (t.symm.trans w)
  refine ⟨_,hr,⟨rfl,left.1,left.2.1,left.2.2.1⟩,?_,t⟩
  intro i hi
  rw [E]
  exact (shift i hi).symm

theorem gateFirstPeel {s : Cfg} (hr : Reach s) (h : AtGateArm s) :
    ∃ u, Reach u ∧ CHead u ∧ (∀ i ≥ 1, u.tape i=s.tape (i+7)) ∧ walk 7 u=some s := by
  rcases h with h|h|h|h
  · obtain ⟨u,hu,p,t⟩ := L110010.earlierC hr h
    exact fromEarlier hu p.1 ⟨p.2 (0,true) (by decide),p.2 (-1,true) (by decide),
      p.2 (-2,true) (by decide),p.2 (-3,false) (by decide),p.2 (-4,true) (by decide),
      p.2 (-5,true) (by decide),p.2 (-6,false) (by decide)⟩ t
  · obtain ⟨u,hu,p,t⟩ := L1100111.earlierC hr h
    exact fromEarlier hu p.1 ⟨p.2 (0,true) (by decide),p.2 (-1,true) (by decide),
      p.2 (-2,true) (by decide),p.2 (-3,false) (by decide),p.2 (-4,true) (by decide),
      p.2 (-5,true) (by decide),p.2 (-6,false) (by decide)⟩ t
  · obtain ⟨u,hu,p,t⟩ := L1110010.earlierC hr h
    exact fromEarlier hu p.1 ⟨p.2 (0,true) (by decide),p.2 (-1,true) (by decide),
      p.2 (-2,true) (by decide),p.2 (-3,false) (by decide),p.2 (-4,true) (by decide),
      p.2 (-5,true) (by decide),p.2 (-6,false) (by decide)⟩ t
  · obtain ⟨u,hu,p,t⟩ := L11100111.earlierC hr h
    exact fromEarlier hu p.1 ⟨p.2 (0,true) (by decide),p.2 (-1,true) (by decide),
      p.2 (-2,true) (by decide),p.2 (-3,false) (by decide),p.2 (-4,true) (by decide),
      p.2 (-5,true) (by decide),p.2 (-6,false) (by decide)⟩ t

theorem gateRepeatedOrigin (n : Nat) {s : Cfg} (hr : Reach s)
    (arm : AtGateArm s) (tiles : Tiles s.tape (n+1)) :
    (∃ u, Reach u ∧ patternHolds cShort u ∧ u.tape 5=true) ∨
    (∃ u, Reach u ∧ CHead u ∧ ∀ i ≥ 1, u.tape i = s.tape (i+7*((n+1 : Nat) : Int))) := by
  obtain ⟨u,hu,head,shift,_⟩ := gateFirstPeel hr arm
  rcases peelRepeated n hu head (tilesAfterOne tiles shift) with blocked | ⟨v,hv,vhead,E⟩
  · exact Or.inl blocked
  · refine Or.inr ⟨v,hv,vhead,?_⟩
    intro i hi
    rw [E i hi,shift _ (by omega)]
    congr 1 <;> omega
#print axioms gateRepeatedOrigin
end BB6.H452.GateTileOrigin
