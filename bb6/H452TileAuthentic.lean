import H452GateTileOrigin

namespace BB6.H452.TileAuthentic
open BB6.H452.Backward BB6.H452.ShortOriginTransport BB6.H452.GateTileOrigin
open BB6.H452.DeepGate.Origin
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def witness : ExactPat := ⟨.C,[1,3,4,7,8,10,11,12,13,0,-1,-2,-3]⟩
theorem witnessClock : exactTicks 150 ⟨.A,[]⟩ = some witness := by decide
theorem witnessReach : Reach (exactCfg witness) := exactReplayReach witnessClock

theorem witnessAtTile : CHead (exactCfg witness) ∧ Tile (exactCfg witness).tape 0 := by
  constructor
  · exact ⟨rfl,by decide,by decide,by decide⟩
  · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem witnessOutsideGate : ¬AtGateArm (exactCfg witness) := by
  rintro (p|p|p|p)
  · have V := p.2 (-2,false) (by decide)
    have E : (exactCfg witness).tape (-2)=true := by decide
    simp [E] at V
  · have V := p.2 (-2,false) (by decide)
    have E : (exactCfg witness).tape (-2)=true := by decide
    simp [E] at V
  · have V := p.2 (-3,false) (by decide)
    have E : (exactCfg witness).tape (-3)=true := by decide
    simp [E] at V
  · have V := p.2 (-3,false) (by decide)
    have E : (exactCfg witness).tape (-3)=true := by decide
    simp [E] at V

#print axioms witnessReach
#print axioms witnessOutsideGate
end BB6.H452.TileAuthentic
