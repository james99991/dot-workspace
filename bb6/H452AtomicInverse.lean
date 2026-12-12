import H452AtomicStencil
import H452MixedTileSteps
namespace BB6.H452.AtomicInverse
open BB6.H452.Backward BB6.H452.ShortRail BB6.H452.MixedTile
open BB6.H452.AtomicStencil

theorem splitStream (R : Stream) : R = (R 0 ::: cut R) := by
  funext n
  cases n <;> rfl

inductive RightForm : Stream → Type where
  | z (R : Stream) : RightForm (false ::: R)
  | r11 (R : Stream) : RightForm (true ::: true ::: R)
  | r1000 (R : Stream) : RightForm (true ::: false ::: false ::: false ::: R)
  | r10010 (R : Stream) : RightForm (true ::: false ::: false ::: true ::: false ::: R)
  | r10011 (R : Stream) : RightForm (true ::: false ::: false ::: true ::: true ::: R)
  | r1010 (R : Stream) : RightForm (true ::: false ::: true ::: false ::: R)
  | r1011 (R : Stream) : RightForm (true ::: false ::: true ::: true ::: R)

def rightForm (r : Stream) : RightForm r := by
  have E := splitStream r
  cases h0 : r 0 <;> rw [h0] at E
  · exact E.symm ▸ RightForm.z _
  · have E1 := splitStream (cut r)
    cases h1 : cut r 0 <;> rw [h1] at E1
    · have E2 := splitStream (cut (cut r))
      cases h2 : cut (cut r) 0 <;> rw [h2] at E2
      · have E3 := splitStream (cut (cut (cut r)))
        cases h3 : cut (cut (cut r)) 0 <;> rw [h3] at E3
        · rw [E1,E2,E3] at E
          exact E.symm ▸ RightForm.r1000 _
        · have E4 := splitStream (cut (cut (cut (cut r))))
          cases h4 : cut (cut (cut (cut r))) 0 <;> rw [h4] at E4
          · rw [E1,E2,E3,E4] at E
            exact E.symm ▸ RightForm.r10010 _
          · rw [E1,E2,E3,E4] at E
            exact E.symm ▸ RightForm.r10011 _
      · have E3 := splitStream (cut (cut (cut r)))
        cases h3 : cut (cut (cut r)) 0 <;> rw [h3] at E3
        · rw [E1,E2,E3] at E
          exact E.symm ▸ RightForm.r1010 _
        · rw [E1,E2,E3] at E
          exact E.symm ▸ RightForm.r1011 _
    · rw [E1] at E
      exact E.symm ▸ RightForm.r11 _

def c11 (b : Bool) (L R : Stream) : Cfg := cfg .C (true ::: true ::: b ::: L) R
def shortOrigin (L S : Stream) : Cfg := cfg .C (false ::: false ::: L) (false ::: false ::: S)

inductive AtomSource (b : Bool) (L : Stream) : Stream → Prop where
  | short (S : Stream) (H : b=false) (r : Reach (shortOrigin L S)) : AtomSource b L (true ::: S)
  | long (k : TileKind) (Z : Stream)
      (r : Reach (cfg .C (readTile k (true ::: true ::: b ::: L)) (true ::: Z))) :
      AtomSource b L (writeTile k (true ::: Z))

theorem inverse (b : Bool) (L R : Stream) (r : Reach (c11 b L R)) :
    AtomSource b L R := by
  cases rightForm R with
  | z S =>
    cases b
    · exact False.elim (L110R0.forbid L S r)
    · exact False.elim (L111R0.forbid L S r)
  | r11 S =>
    cases b
    · exact .short _ rfl (L110R11.reduce L S r)
    · exact False.elim (L111R11.forbid L S r)
  | r1000 S =>
    cases b
    · exact .short _ rfl (L110R1000.reduce L S r)
    · exact False.elim (L111R1000.forbid L S r)
  | r10010 S =>
    cases b
    · exact .short _ rfl (L110R10010.reduce L S r)
    · exact False.elim (L111R10010.forbid L S r)
  | r10011 S =>
    cases b
    · rcases L110R10011.reduce L S r with short|long
      · exact .short _ rfl short
      · exact .long .A S long
    · exact .long .A S (L111R10011.reduce L S r)
  | r1010 S =>
    cases b
    · exact .short _ rfl (L110R1010.reduce L S r)
    · exact False.elim (L111R1010.forbid L S r)
  | r1011 S =>
    cases b
    · rcases L110R1011.reduce L S r with short|long
      · exact .short _ rfl short
      · exact .long .B S long
    · exact .long .B S (L111R1011.reduce L S r)

#print axioms inverse
end BB6.H452.AtomicInverse
