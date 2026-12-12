import H452OlderSource
import H452ForkPumpStencil

namespace BB6.H452.ForkPump
open Backward ShortRail MixedTile AtomicCover OlderSource AtomicInverse

def put100 (R : Stream) : Stream := true ::: false ::: false ::: R
def bank : Nat → Stream → Stream
  | 0,R => put100 (false ::: R)
  | n+1,R => put100 (bank n R)

def forkAt (n : Nat) (W R : Stream) : Cfg := cfg .C (false ::: false ::: W) (false ::: bank n R)
def forkExit (n : Nat) (X R : Stream) : Cfg :=
  cfg .C (false ::: false ::: true ::: X) (true ::: false ::: bank n R)

private theorem forkPred (X T : Stream) (H : Reach (cfg .C (false ::: false ::: true ::: true ::: X)
    (false ::: put100 T))) :
    Reach (cfg .C (false ::: false ::: true ::: X) (true ::: false ::: put100 T)) ∨
    ∃ Y, X=(false ::: Y) ∧ Reach (cfg .C (false ::: false ::: Y)
      (false ::: put100 (put100 T))) := by
  rcases h : X 0 with _|_
  · have E := splitStream X
    rw [h] at E
    rw [E] at H ⊢
    rcases AtomicStencil.L00110R0100.reduce (cut X) T H with s|l
    · exact Or.inr ⟨_,rfl,s⟩
    · exact Or.inl l
  · have E := splitStream X
    rw [h] at E
    rw [E] at H ⊢
    exact Or.inl (AtomicStencil.L00111R0100.reduce (cut X) T H)

theorem forkSplit (n : Nat) (X R : Stream) (H : Reach (forkAt n (true ::: true ::: X) R)) :
    Reach (forkExit n X R) ∨ ∃ Y, X=(false ::: Y) ∧ Reach (forkAt (n+1) Y R) := by
  cases n with
  | zero => exact forkPred X (false ::: R) H
  | succ n => exact forkPred X (bank n R) H

theorem shortSteps (n : Nat) (Y R : Stream) :
    walk 3 (forkAt (n+1) Y R) = some (forkAt n (readTile .B Y) R) := by
  let P := bank n R
  let K := cfg .A (false ::: true ::: false ::: Y) (put100 P)
  let J := cfg .B (true ::: true ::: true ::: false ::: Y) (false ::: false ::: P)
  have w1 : step (forkAt (n+1) Y R)=some K := stepR (by rfl) _ _
  have w2 : step K=some J := stepR (by rfl) _ _
  have w3 : step J=some (forkAt n (readTile .B Y) R) := stepR (by rfl) _ _
  simp [walk,w1,w2,w3]

theorem longSteps (n : Nat) (X R : Stream) :
    walk 5 (forkExit n X R) = some (forkAt n (true ::: true ::: X) R) := by
  let P := bank n R
  let W := cfg .A (true ::: true ::: false ::: true ::: X) (false ::: P)
  let Z := cfg .F (true ::: false ::: true ::: X) (false ::: false ::: P)
  let K := cfg .A (false ::: true ::: X) (true ::: false ::: false ::: P)
  let J := cfg .B (true ::: true ::: true ::: X) (false ::: false ::: P)
  have w1 : step (forkExit n X R) = some W := stepR (by rfl) _ _
  have w2 : step W=some Z := stepL (by rfl) _ _
  have w3 : step Z=some K := stepL (by rfl) _ _
  have w4 : step K=some J := stepR (by rfl) _ _
  have w5 : step J=some (forkAt n (true ::: true ::: X) R) := stepR (by rfl) _ _
  simp [walk,w1,w2,w3,w4,w5]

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

private theorem noShortGate2 (L R : Stream) (n : Nat) (odd : LeftPrefixOdd L []) :
    ¬ Reach (forkAt (n+1) (false ::: L) R) := by
  have core (T : Stream) : ¬ Reach (cfg .C (false ::: false ::: false ::: L)
      (false ::: put100 (put100 T))) := by
    rcases oddCaps L odd with ⟨V,rfl⟩|⟨V,rfl⟩
    · exact AtomicStencil.L00010R0100100.forbid V T
    · exact AtomicStencil.L000111R0100100.forbid V T
  cases n with
  | zero => exact core (false ::: R)
  | succ n => exact core (bank n R)

theorem noPositiveGate (G R : Stream) (n : Nat) (g : Gate G) :
    ¬ Reach (forkAt (n+1) G R) := by
  have core (T : Stream) : ¬ Reach (cfg .C (false ::: false ::: G)
      (false ::: put100 (put100 T))) := by
    rcases g with ⟨L,rfl,odd⟩|⟨L,rfl,odd⟩
    · rcases oddCaps L odd with ⟨V,rfl⟩|⟨V,rfl⟩
      · exact AtomicStencil.L00110010R0100100.forbid V T
      · exact AtomicStencil.L001100111R0100100.forbid V T
    · rcases oddCaps L odd with ⟨V,rfl⟩|⟨V,rfl⟩
      · exact AtomicStencil.L001110010R0100100.forbid V T
      · exact AtomicStencil.L0011100111R0100100.forbid V T
  cases n with
  | zero => exact core (false ::: R)
  | succ n => exact core (bank n R)

def ForkExits : Prop :=
  ∃ (n : Nat) (G : Stream) (U : List TileKind) (X R : Stream),
    Gate G ∧ (n=0 ∨ U≠[]) ∧ readWord U G = (true ::: true ::: X) ∧ Reach (forkExit n X R)

theorem exitReached (G R : Stream) (g : Gate G) (U : List TileKind) (n : Nat)
    (h : Reach (forkAt n (readWord U G) R)) : ForkExits := by
  induction U generalizing n with
  | nil =>
    cases n with
    | succ n => exact False.elim (noPositiveGate G R n g h)
    | zero =>
      rcases g with ⟨L,rfl,odd⟩|⟨L,rfl,odd⟩
      · rcases forkSplit 0 (false ::: false ::: L) R h with long|⟨Y,E,s⟩
        · exact ⟨0,gate2 L,[],_,R,Or.inl ⟨L,rfl,odd⟩,Or.inl rfl,rfl,long⟩
        · have HY : Y=(false ::: L) := by
            funext i; exact (congrFun E (i+1)).symm
          subst Y
          exact False.elim (noShortGate2 L R 0 odd s)
      · rcases forkSplit 0 (true ::: false ::: false ::: L) R h with long|⟨_,E,_⟩
        · exact ⟨0,gate3 L,[],_,R,Or.inr ⟨L,rfl,odd⟩,Or.inl rfl,rfl,long⟩
        · have B := congrFun E 0
          cases B
  | cons k U ih =>
    cases k with
    | A =>
      rcases forkSplit n (true ::: false ::: readWord U G) R h with long|⟨_,E,_⟩
      · exact ⟨n,G,.A::U,_,R,g,Or.inr (by simp),rfl,long⟩
      · have B := congrFun E 0
        cases B
    | B =>
      rcases forkSplit n (false ::: readWord U G) R h with long|⟨Y,E,s⟩
      · exact ⟨n,G,.B::U,_,R,g,Or.inr (by simp),rfl,long⟩
      · have HY : Y=readWord U G := by
          funext i; exact (congrFun E (i+1)).symm
        subst Y
        exact ih (n+1) s

private theorem repSnoc (n : Nat) :
    List.replicate (n+1) TileKind.B = List.replicate n TileKind.B ++ [.B] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      _ = TileKind.B :: List.replicate (n+1) TileKind.B := by rw [List.replicate_succ]
      _ = TileKind.B :: (List.replicate n TileKind.B ++ [.B]) := congrArg (TileKind.B :: ·) ih
      _ = (TileKind.B :: List.replicate n TileKind.B) ++ [.B] := rfl
      _ = _ := congrArg (· ++ [TileKind.B]) (List.replicate_succ (n:=n) (a:=TileKind.B)).symm

private theorem toRoot (n : Nat) (U : List TileKind) (G R : Stream)
    (h : Reach (forkAt n (readWord U G) R)) :
    Reach (forkAt 0 (readWord (List.replicate n TileKind.B ++ U) G) R) := by
  induction n generalizing U with
  | zero => exact h
  | succ n ih =>
    have step := walkReach h (shortSteps n (readWord U G) R)
    have T := ih (.B::U) step
    simpa [repSnoc,List.append_assoc] using T

theorem forkIffExit : ForkFamily ↔ ForkExits := by
  constructor
  · rintro ⟨G,U,R,g,h⟩
    exact exitReached G R g U 0 h
  · rintro ⟨n,G,U,X,R,g,_,E,h⟩
    have H := walkReach h (longSteps n X R)
    rw [←E] at H
    exact ⟨G, List.replicate n TileKind.B ++ U,R,g,toRoot n U G R H⟩

theorem haltIffRelayOrExit :
    (∃ s, Reach s ∧ step s=none) ↔ RelayFamily ∨ ForkExits :=
  haltIffOlderSources.trans (or_congr Iff.rfl forkIffExit)

#print axioms noPositiveGate
#print axioms forkIffExit
#print axioms haltIffRelayOrExit
end BB6.H452.ForkPump
