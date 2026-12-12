import H452EntrancePeel
import H452EntrancePeel0111
namespace BB6.H452.EntrancePeel
open BB6.H452.Backward BB6.H452.ShortRail

def followA (m i : Nat) (G T : Stream) : Cfg :=
  cfg .A (false ::: true ::: true ::: false ::: true ::: true ::: false ::: blocks P m G)
    (true ::: false ::: false ::: true ::: true ::: false ::: true ::: true ::: true :::
      fun j => blocks S i (B T) (j+3))

def followC (m i : Nat) (G T : Stream) : Cfg :=
  cfg .C (true ::: true ::: true ::: true ::: blocks P (m+1) G)
    (true ::: false ::: true ::: true ::: true ::: fun j => blocks S i (B T) (j+3))

/-- If the corridor takes its C escape, tracing backward another five or seven
moves gives two exact earlier tapes. This does not exclude either tape. -/
theorem followEscape (m i : Nat) (G T : Stream) (H : Reach (escape (m+1) i G T)) :
    Reach (followA m i G T) ∨ Reach (followC m i G T) :=
  R0111.reduce (blocks P m G) (fun j => blocks S i (B T) (j+3)) H

#print axioms followEscape
end BB6.H452.EntrancePeel
