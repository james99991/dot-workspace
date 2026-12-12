import H452EntrancePeel1010000
import H452EntrancePeel101010010
import H452EntrancePeelbase
import H452CoupledOrigin
namespace BB6.H452.EntrancePeel
open BB6.H452.Backward BB6.H452.ShortRail

def lead (X : Stream) : Stream := false ::: true ::: false ::: true ::: true ::: false ::: X
def P (X : Stream) : Stream := true ::: true ::: true ::: false ::: true ::: true ::: false ::: X
def S (X : Stream) : Stream := true ::: false ::: true ::: false ::: true ::: false ::: false ::: X
def B (X : Stream) : Stream := true ::: false ::: true ::: false ::: false ::: false ::: false ::: true ::: X
def Cleft (X : Stream) : Stream := true ::: false ::: true ::: true ::: false ::: X
def Cright (X : Stream) : Stream := false ::: true ::: true ::: true ::: fun j => X (j+3)

def blocks (f : Stream → Stream) : Nat → Stream → Stream
  | 0, R => R
  | n+1, R => f (blocks f n R)

def corridor (k i : Nat) (G T : Stream) : Cfg :=
  cfg .A (lead (blocks P k G)) (blocks S i (B T))

def escape (remaining i : Nat) (G T : Stream) : Cfg :=
  cfg .C (Cleft (blocks P remaining G)) (Cright (blocks S i (B T)))

theorem oneBlock (k i : Nat) (G T : Stream) (H : Reach (corridor (k+1) i G T)) :
    Reach (corridor k (i+1) G T) ∨ Reach (escape (k+1) i G T) := by
  rcases i with _|_|i
  · exact R1010000.reduce (blocks P k G) (true ::: T) H
  · exact R101010010.reduce (blocks P k G) (true ::: false ::: false ::: false ::: false ::: true ::: T) H
  · exact R101010010.reduce (blocks P k G) (true ::: false ::: true ::: false ::: false ::: blocks S i (B T)) H

theorem peelAll (k i : Nat) (G T : Stream) (H : Reach (corridor k i G T)) :
    Reach (corridor 0 (i+k) G T) ∨
      ∃ j, j<k ∧ Reach (escape (k-j) (i+j) G T) := by
  induction k generalizing i with
  | zero => exact Or.inl H
  | succ k ih =>
    rcases oneBlock k i G T H with H|E
    · rcases ih (i+1) H with F|⟨j,hj,hE⟩
      · exact Or.inl (by simpa only [show i+1+k=i+(k+1) by omega] using F)
      · exact Or.inr ⟨j+1,by omega,by simpa only
          [show k + 1 - (j + 1) = k - j by omega, show i + (j + 1) = i + 1 + j by omega] using hE⟩
    · exact Or.inr ⟨0,by omega,E⟩

def GShort (T : Stream) : Stream := true ::: true ::: true ::: false ::: false ::: true ::: false ::: T
def GLong (T : Stream) : Stream := true ::: true ::: true ::: false ::: false ::: true ::: true ::: true ::: T

theorem noBaseShort (i : Nat) (G T : Stream) : ¬ Reach (corridor 0 i (GShort G) T) := by
  rcases i with _|_|i
  · exact Base.none1110010R1010000 G (true ::: T)
  · exact Base.none1110010R101010010 G (true ::: false ::: false ::: false ::: false ::: true ::: T)
  · exact Base.none1110010R101010010 G (true ::: false ::: true ::: false ::: false ::: blocks S i (B T))

theorem noBaseLong (i : Nat) (G T : Stream) : ¬ Reach (corridor 0 i (GLong G) T) := by
  rcases i with _|_|i
  · exact Base.none11100111R1010000 G (true ::: T)
  · exact Base.none11100111R101010010 G (true ::: false ::: false ::: false ::: false ::: true ::: T)
  · exact Base.none11100111R101010010 G (true ::: false ::: true ::: false ::: false ::: blocks S i (B T))

/-- The three-leading-ones A0 branches cannot peel to the base at any scale.
A reachable member requires a reachable C1 escape; we do not exclude that escape here. -/
theorem threeLeadingEscape (k i : Nat) (G T : Stream) (g : Stream)
    (shape : g = GShort G ∨ g = GLong G) (H : Reach (corridor k i g T)) :
    ∃ j, j<k ∧ Reach (escape (k-j) (i+j) g T) := by
  rcases peelAll k i g T H with F|E
  · rcases shape with rfl|rfl
    · exact False.elim (noBaseShort (i+k) G T F)
    · exact False.elim (noBaseLong (i+k) G T F)
  · exact E

open BB6.H452.ShortOriginTransport (LeftSeven Tile Tiles CHeadSeven)
open BB6.H452.CoupledOrigin (EntrancePrefix LongChain)
open BB6.H452.GateTileOrigin (AtGateArm)

private theorem fromSeven (U : Stream) (h : LeftSeven (fun i => U (-i).toNat)) :
    U = P (fun i => U (i+7)) := by
  funext i
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  rcases i with _|_|_|_|_|_|_|i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · rfl

private theorem leftBlocksEq (n : Nat) (U G : Stream)
    (each : ∀ k : Nat, k<n → LeftSeven (fun i => U (7*k+(-i).toNat)))
    (tail : ∀ i : Nat, U (7*n+i) = G i) : U = blocks P n G := by
  induction n generalizing U with
  | zero => funext i; simpa [blocks] using tail i
  | succ n ih =>
    have h := fromSeven U (by simpa using each 0 (by omega))
    let V : Stream := fun i => U (i+7)
    have hV : V = blocks P n G := by
      apply ih V
      · intro k hk
        have E (i : Int) : V (7*k+(-i).toNat) = U (7*(k+1)+(-i).toNat) := by
          unfold V
          congr 1 <;> omega
        simpa only [E] using each (k+1) (by omega)
      · intro i
        have E : 7*n+i+7=7*(n+1)+i := by omega
        simpa only [V,E] using tail i
    exact h.trans (congrArg P hV)

private theorem prefixEq (j : Nat) (L G : Stream) (p : EntrancePrefix L (j+1))
    (endL : ∀ i : Nat, L (7*(j+1)-4+i)=G i) :
    L = (true ::: true ::: false ::: blocks P j G) := by
  let U : Stream := fun i => L (3+i)
  have EU : U = blocks P j G := by
    apply leftBlocksEq j U G
    · intro k hk
      simpa only [U,Nat.add_assoc] using p.2.2.2 k (by omega)
    · intro i
      have E : 3+(7*j+i)=7*(j+1)-4+i := by omega
      simpa only [U,E] using endL i
  rw [← EU]
  funext i
  rcases i with _|_|_|i
  · exact p.1
  · exact p.2.1
  · exact p.2.2.1
  · change L (i+3)=L (3+i)
    rw [Nat.add_comm]

/-- Compose the coupled halt-to-rail theorem with the base exclusions.
For either three-leading-one gate, a short ancestry must exit the new
corridor at C1, while the other ancestry peels all long blocks. -/
theorem gateThreeLeadingEscape (n : Nat) {s : Cfg} (r : Reach s) (arm : AtGateArm s)
    (tiles : Tiles s.tape (n+1)) (G : Stream)
    (shape : (fun i : Nat => s.tape (-(i : Int))) = GShort G ∨
             (fun i : Nat => s.tape (-(i : Int))) = GLong G) :
    (∃ j, j<n ∧ ∃ a : Nat, a<j ∧
        Reach (escape (j-a) a (fun i : Nat => s.tape (-(i : Int)))
          (fun i : Nat => s.tape ((i : Int)+8+7*((j+1 : Nat) : Int))))) ∨
      (∃ u, Reach u ∧ CHeadSeven u ∧ LongChain (n+1) u s) := by
  rcases BB6.H452.CoupledOrigin.coupledRailOrigin n r arm tiles with ⟨j,hj,Hj,L,R,reach,p,lt,rt,w⟩|h
  · cases j with
    | zero => omega
    | succ j =>
      let Z : Stream := fun i => s.tape (-(i : Int))
      let U : Stream := fun i => s.tape ((i : Int)+8+7*((j+1 : Nat) : Int))
      have El := prefixEq j L Z p lt
      have Er : R = (true ::: U) := by
        funext i
        cases i with
        | zero =>
          rw [rt 0]
          have known := (tiles (j+1) Hj).2.2.2.2.2.2
          change s.tape (7*((j+1 : Nat) : Int)+7)=true at known
          simpa [Int.add_comm] using known
        | succ i =>
          rw [rt (i+1)]
          change s.tape (((i+1 : Nat) : Int)+7+7*((j+1 : Nat) : Int))=U i
          unfold U
          congr 1 <;> omega
      have E : BB6.H452.ShortRail.rail 1 1 L R = corridor j 0 Z U := by
        rw [El,Er]
        rfl
      have Q := threeLeadingEscape j 0 G U Z shape (E ▸ reach)
      obtain ⟨a,ha,ra⟩ := Q
      exact Or.inl ⟨j,by omega,a,ha,by simpa only [Nat.zero_add] using ra⟩
  · exact Or.inr h

#print axioms gateThreeLeadingEscape

#print axioms peelAll
#print axioms threeLeadingEscape
end BB6.H452.EntrancePeel
