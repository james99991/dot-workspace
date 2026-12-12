import H452EscapePeel
import H452EscapeCover1
import H452EscapeCover2
namespace BB6.H452.EntrancePeel
open BB6.H452.Backward BB6.H452.ShortRail
open BB6.H452.ShortOriginTransport (Tiles CHeadSeven)
open BB6.H452.CoupledOrigin (LongChain)
open BB6.H452.GateTileOrigin (AtGateArm)

/-- Both right phases of the escape have a zero at the head of the inherited part. -/
theorem suffixZero (i : Nat) (T : Stream) :
    (fun j => blocks S i (B T) (j+3)) =
      (false ::: fun j => blocks S i (B T) (j+4)) := by
  funext j
  cases j with
  | zero => cases i <;> rfl
  | succ j => rfl

theorem noOneShort (i : Nat) (G T : Stream) : ¬ Reach (escape 1 i (GShort G) T) := by
  intro r
  rcases followEscape 0 i (GShort G) T r with A|C
  · have E := suffixZero i T
    exact FollowCover1.nonem1Q0G0 G _ (by simpa only [followA,blocks,GShort,E] using A)
  · have E := suffixZero i T
    exact FollowCover1.nonem1Q2G0 G _ (by simpa only [followC,blocks,P,GShort,E] using C)

theorem noOneLong (i : Nat) (G T : Stream) : ¬ Reach (escape 1 i (GLong G) T) := by
  intro r
  rcases followEscape 0 i (GLong G) T r with A|C
  · have E := suffixZero i T
    exact FollowCover1.nonem1Q0G1 G _ (by simpa only [followA,blocks,GLong,E] using A)
  · have E := suffixZero i T
    exact FollowCover1.nonem1Q2G1 G _ (by simpa only [followC,blocks,P,GLong,E] using C)

theorem noTwoShort (i : Nat) (G T : Stream) : ¬ Reach (escape 2 i (GShort G) T) := by
  intro r
  rcases followEscape 1 i (GShort G) T r with A|C
  · have E := suffixZero i T
    exact FollowCover2.nonem2Q0G0 G _ (by simpa only [followA,blocks,P,GShort,E] using A)
  · have E := suffixZero i T
    exact FollowCover2.nonem2Q2G0 G _ (by simpa only [followC,blocks,P,GShort,E] using C)

theorem noTwoLong (i : Nat) (G T : Stream) : ¬ Reach (escape 2 i (GLong G) T) := by
  intro r
  rcases followEscape 1 i (GLong G) T r with A|C
  · have E := suffixZero i T
    exact FollowCover2.nonem2Q0G1 G _ (by simpa only [followA,blocks,P,GLong,E] using A)
  · have E := suffixZero i T
    exact FollowCover2.nonem2Q2G1 G _ (by simpa only [followC,blocks,P,GLong,E] using C)

theorem noShortAtMostTwo (m i : Nat) (G T : Stream) (lo : 1 ≤ m) (hi : m ≤ 2) :
    ¬ Reach (escape m i (GShort G) T) := by
  have E : m=1 ∨ m=2 := by omega
  rcases E with rfl|rfl
  · exact noOneShort i G T
  · exact noTwoShort i G T

theorem noLongAtMostTwo (m i : Nat) (G T : Stream) (lo : 1 ≤ m) (hi : m ≤ 2) :
    ¬ Reach (escape m i (GLong G) T) := by
  have E : m=1 ∨ m=2 := by omega
  rcases E with rfl|rfl
  · exact noOneLong i G T
  · exact noTwoLong i G T

/-- At these depths both earlier C-escape source languages are excluded
with arbitrary far tails, uniformly in the independent right block count. -/
theorem forcedLongFour (n : Nat) (bound : n ≤ 3) {s : Cfg}
    (r : Reach s) (arm : AtGateArm s) (tiles : Tiles s.tape (n+1)) (G : Stream)
    (shape : (fun i : Nat => s.tape (-(i : Int))) = GShort G ∨
             (fun i : Nat => s.tape (-(i : Int))) = GLong G) :
    ∃ u, Reach u ∧ CHeadSeven u ∧ LongChain (n+1) u s := by
  rcases gateThreeLeadingEscape n r arm tiles G shape with ⟨j,hj,a,ha,E⟩|long
  · rcases shape with sh|sh
    · rw [sh] at E
      exact False.elim (noShortAtMostTwo (j-a) a G _ (by omega) (by omega) E)
    · rw [sh] at E
      exact False.elim (noLongAtMostTwo (j-a) a G _ (by omega) (by omega) E)
  · exact long

/-- With up to three consecutive W blocks, the three-leading-one arm can only
have the full long ancestry. A fourth block would require the next exclusion. -/
theorem forcedLongThree (n : Nat) (bound : n ≤ 2) {s : Cfg}
    (r : Reach s) (arm : AtGateArm s) (tiles : Tiles s.tape (n+1)) (G : Stream)
    (shape : (fun i : Nat => s.tape (-(i : Int))) = GShort G ∨
             (fun i : Nat => s.tape (-(i : Int))) = GLong G) :
    ∃ u, Reach u ∧ CHeadSeven u ∧ LongChain (n+1) u s := by
  rcases gateThreeLeadingEscape n r arm tiles G shape with ⟨j,hj,a,ha,E⟩|long
  · have m : j-a=1 := by omega
    rw [m] at E
    rcases shape with sh|sh
    · rw [sh] at E
      exact False.elim (noOneShort a G _ E)
    · rw [sh] at E
      exact False.elim (noOneLong a G _ E)
  · exact long

#print axioms suffixZero
#print axioms forcedLongFour
end BB6.H452.EntrancePeel
