import H452ForkAA
import H452ForkBBLong

namespace BB6.H452.ForkBBLongBridge
open BB6.H452.Backward BB6.H452.ShortRail BB6.H452.MixedTile
open BB6.H452.AtomicCover BB6.H452.ForkPump BB6.H452.ForkAA
open BB6.H452.AtomicInverse (splitStream)

private theorem oddCaps (L : Stream) (H : LeftPrefixOdd L []) :
    (∃ T, L=(true ::: false ::: T)) ∨ (∃ T, L=(true ::: true ::: true ::: T)) := by
  obtain ⟨k,ones,zero⟩ := H
  have E := splitStream L
  have E1 := splitStream (cut L)
  have E2 := splitStream (cut (cut L))
  have b0 : L 0=true := ones 0 (by omega)
  cases k with
  | zero =>
    have b1 : cut L 0=false := zero
    rw [b0,E1,b1] at E
    exact Or.inl ⟨_,E⟩
  | succ k =>
    have b1 : cut L 0=true := ones 1 (by omega)
    have b2 : cut (cut L) 0=true := ones 2 (by omega)
    rw [b0,E1,b1,E2,b2] at E
    exact Or.inr ⟨_,E⟩

def bLeft (three : Bool) (L : Stream) : Stream :=
  false ::: false ::: true ::: false :::
    readWord (List.replicate (if three then 4 else 3) TileKind.B) (gate3 L)

private theorem samePowers (w : List Bool) (n : Nat) :
    ForkAATerminal.powers w n = ForkBBLong.powers w n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ForkAATerminal.powers,ForkBBLong.powers,ih]

private theorem samePaste (w : List Bool) (R : Stream) :
    ForkAATerminal.paste w R = ForkBBLong.paste w R := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [ForkAATerminal.paste,ForkBBLong.paste,ih]

private theorem sameRight (n : Nat) :
    ForkAATerminal.rightWord n = ForkBBLong.rightWord n := by
  simp only [ForkAATerminal.rightWord,ForkBBLong.rightWord,samePowers]

theorem noBAtRail (j : Nat) (three : Bool) (L R : Stream) (h : LeftPrefixOdd L []) :
    ¬ Reach (cfg .C (bLeft three L) (rail (2*j+1) R)) := by
  intro H
  rw [railAtTerminal,sameRight,samePaste] at H
  rcases oddCaps L h with ⟨T,rfl⟩|⟨T,rfl⟩
  · cases three
    · exact ForkBBLong.noTerminal j false false T R H
    · exact ForkBBLong.noTerminal j true false T R H
  · cases three
    · exact ForkBBLong.noTerminal j false true T R H
    · exact ForkBBLong.noTerminal j true true T R H

theorem noPositiveFourOrFiveB (n : Nat) (three : Bool) (L R : Stream) (h : LeftPrefixOdd L []) :
    ¬ Reach (forkExit (n+1)
      (false ::: readWord (List.replicate (if three then 4 else 3) TileKind.B) (gate3 L)) R) := by
  intro H
  have e : ∃ T, bank (n+1) R=triple (triple T) := by cases n <;> exact ⟨_,rfl⟩
  obtain ⟨T,E⟩ := e
  change Reach (cfg .C (bLeft three L) (true ::: false ::: bank (n+1) R)) at H
  rw [E] at H
  exact noBAtRail 0 three L T h H

#print axioms noBAtRail
#print axioms noPositiveFourOrFiveB
end BB6.H452.ForkBBLongBridge
