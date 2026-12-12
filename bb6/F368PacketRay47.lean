import F368RightMarginal

namespace BB6.F368.RightMarginalStopRay
open BB6.F368.TwoSweep
open BB6.F368.AuthenticAllowed (powWord powAppend powReverse)
open BB6.F368.RightMarginal (packetRay)

set_option maxRecDepth 8192

def leftFrame : List Bool := [false,false,false,true,true]
def rightFrame : List Bool := [true,false,true,true,true,false,true,true,false]
def rightOut : List Bool := [true,false,true,false,true,true,true,false,true,false,true,false,true,false]

theorem framedStop47 (L R : Side) :
    zrun 47 (a true (pre leftFrame L) (pre rightFrame R)) =
       some (d1 L (pre rightOut R)) := rfl

private theorem outward (n : Nat) :
    packetRay n = [true,false,true] ++ powWord [true,true,false] n ++
      [true,true,false,true,true,false,true,false,true] := by
  unfold packetRay
  simp only [List.reverse_append,powReverse,List.append_assoc]
  rfl

private theorem corridor (n : Nat) : ∃ rest, packetRay n=rightFrame++rest := by
  rw [outward]
  cases n with
  | zero => exact ⟨[true,false,true],rfl⟩
  | succ n =>
    cases n with
    | zero => exact ⟨[true,true,false,true,false,true],rfl⟩
    | succ k =>
      have E : powWord [true,true,false] (k+2)=
          [true,true,false]++[true,true,false]++powWord [true,true,false] k := by
        rw [←powAppend [true,true,false] (k+1),←powAppend [true,true,false] k]
        simp only [List.append_assoc]
      change ∃ rest, _ ++ powWord [true,true,false] (k+2) ++ _ = rightFrame++rest
      rw [E]
      exact ⟨powWord [true,true,false] k++[true,true,false,true,true,false,true,false,true],rfl⟩

theorem preparedStopRay47 (n : Nat) (L : Side) :
    ∃ R, zrun 47 (a true (pre leftFrame L) (pre (packetRay n) zeroSide)) =
       some (d1 L R) := by
  obtain ⟨rest,H⟩ := corridor n
  rw [H,preAppend]
  exact ⟨_,framedStop47 L (pre rest zeroSide)⟩

theorem preparedStopRay47NotAnchored (n m : Nat) (L : Side) :
    ¬ BB6.F368.RightMarginal.Trail m
      (a true (pre leftFrame L) (pre (packetRay n) zeroSide)) := by
  intro T
  rcases BB6.F368.RightMarginal.noA1PacketRay T n with h|h
  · exact h rfl
  · exact h rfl

#print axioms preparedStopRay47NotAnchored
#print axioms framedStop47
#print axioms preparedStopRay47
end BB6.F368.RightMarginalStopRay
