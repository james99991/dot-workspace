import H452ForkAAStencil
import H452ForkAATerminal
import H452ForkPump

namespace BB6.H452.ForkAA
open Backward ShortRail MixedTile AtomicCover ForkAAStencil ForkPump AtomicInverse
open ForkAATerminal (paste leftWord rightWord)

def pair (R : Stream) : Stream := true ::: false ::: R
def four (R : Stream) : Stream := pair (pair R)
def triple (R : Stream) : Stream := true ::: false ::: false ::: R

def rail : Nat → Stream → Stream
  | 0,R => triple (triple R)
  | n+1,R => pair (rail n R)

theorem railFirst (n : Nat) (R : Stream) :
    ∃ T, rail n R = (true ::: T) := by
  cases n
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

private theorem railFour (n : Nat) (R : Stream) :
    ∃ T, rail (n+1) R=four T ∧ rail (n+1+2) R=four (four T) := by
  cases n <;> exact ⟨_,rfl,rfl⟩

theorem noRailA (n : Nat) (L R : Stream) :
    ¬ Reach (cfg .A (true ::: true ::: true ::: true ::: L) (rail n R)) := by
  induction n generalizing L with
  | zero => exact EndA.forbid L R
  | succ n ih =>
    intro h
    rcases fromA.reduce (true ::: true ::: L) (rail n R) h with bad|older
    · cases n with
      | zero => exact LoopOne.forbid (true ::: L) R bad
      | succ n =>
        obtain ⟨T,E⟩ := railFirst n R
        change Reach (cfg .C (false ::: true ::: true ::: L)
          (true ::: true ::: false ::: true ::: false ::: rail n R)) at bad
        rw [E] at bad
        exact LoopMany.forbid (true ::: L) T bad
    · exact ih (true ::: true ::: L) older

private theorem noAltFAA (n : Nat) (L R : Stream) :
    ¬ Reach (cfg .F (true ::: false ::: true ::: false ::: true ::: true ::: true ::: false ::: L)
      (false ::: rail (n+1) R)) := by
  intro h
  have H := fromF.reduce (false ::: true ::: false ::: true ::: true ::: true ::: false ::: L)
    (rail (n+1) R) h
  rcases fromA.reduce _ (rail n R) H with bad|older
  · obtain ⟨T,E⟩ := railFirst n R
    rw [E] at bad
    exact FirstAA.forbid L T bad
  · exact noRailA n _ R older

private theorem noAltFBA (n : Nat) (L R : Stream) :
    ¬ Reach (cfg .F (true ::: false ::: false ::: true ::: true ::: true ::: L)
      (false ::: rail (n+1) R)) := by
  intro h
  have H := fromF.reduce (false ::: false ::: true ::: true ::: true ::: L)
    (rail (n+1) R) h
  rcases fromA.reduce _ (rail n R) H with bad|older
  · obtain ⟨T,E⟩ := railFirst n R
    rw [E] at bad
    exact FirstBA.forbid L T bad
  · exact noRailA n _ R older

def cAt (n : Nat) (L R : Stream) : Cfg :=
    cfg .C (false ::: false ::: true ::: true ::: false ::: L) (rail (n+1) R)

private theorem aaWalkRaw (L T : Stream) :
    walk 8 (cfg .C (false ::: false ::: true ::: true ::: false ::: L) (true ::: false ::: true ::: false ::: true ::: false ::: true ::: false ::: T)) =
      some (cfg .C (false ::: false ::: true ::: true ::: false ::: true ::: true ::: true ::: false ::: L) (true ::: false ::: true ::: false ::: T)) := by
  let p0 := cfg .C (false ::: false ::: true ::: true ::: false ::: L) (true ::: false ::: true ::: false ::: true ::: false ::: true ::: false ::: T)
  let p1 := cfg .A (true ::: true ::: false ::: true ::: true ::: false ::: L) (false ::: true ::: false ::: true ::: false ::: true ::: false ::: T)
  let p2 := cfg .F (true ::: false ::: true ::: true ::: false ::: L) (false ::: false ::: true ::: false ::: true ::: false ::: true ::: false ::: T)
  let p3 := cfg .A (false ::: true ::: true ::: false ::: L) (true ::: false ::: false ::: true ::: false ::: true ::: false ::: true ::: false ::: T)
  let p4 := cfg .B (true ::: true ::: true ::: true ::: false ::: L) (false ::: false ::: true ::: false ::: true ::: false ::: true ::: false ::: T)
  let p5 := cfg .C (false ::: false ::: true ::: true ::: true ::: false ::: L) (false ::: true ::: false ::: true ::: false ::: true ::: false ::: T)
  let p6 := cfg .A (false ::: true ::: false ::: true ::: true ::: true ::: false ::: L) (true ::: false ::: true ::: false ::: true ::: false ::: T)
  let p7 := cfg .B (true ::: true ::: true ::: false ::: true ::: true ::: true ::: false ::: L) (false ::: true ::: false ::: true ::: false ::: T)
  let p8 := cfg .C (false ::: false ::: true ::: true ::: false ::: true ::: true ::: true ::: false ::: L) (true ::: false ::: true ::: false ::: T)
  have h0 : step p0=some p1 := stepR (by rfl) _ _
  have h1 : step p1=some p2 := stepL (by rfl) _ _
  have h2 : step p2=some p3 := stepL (by rfl) _ _
  have h3 : step p3=some p4 := stepR (by rfl) _ _
  have h4 : step p4=some p5 := stepR (by rfl) _ _
  have h5 : step p5=some p6 := stepR (by rfl) _ _
  have h6 : step p6=some p7 := stepR (by rfl) _ _
  have h7 : step p7=some p8 := stepR (by rfl) _ _
  change walk 8 p0 = some p8
  simp [walk,h0,h1,h2,h3,h4,h5,h6,h7]

theorem aaWalk (n : Nat) (L R : Stream) :
    walk 8 (cAt (n+2) L R) = some (cAt n (readTile .A L) R) := by
  obtain ⟨T,E,D⟩ := railFour n R
  simp only [cAt,show n+2+1=n+1+2 by omega,D,E]
  exact aaWalkRaw L T

theorem peelAA (n : Nat) (L R : Stream) (H : Reach (cAt n (readTile .A L) R)) :
    Reach (cAt (n+2) L R) := by
  obtain ⟨T,E,D⟩ := railFour n R
  change Reach (cfg .C (false ::: false ::: true ::: true ::: false ::: readTile .A L) (rail (n+1) R)) at H
  rw [E] at H
  rcases AA.reduce L T H with older|other
  · change Reach (cfg .C (false ::: false ::: true ::: true ::: false ::: L) (rail (n+1+2) R))
    rw [D]
    exact older
  · apply False.elim (noAltFAA n L R _)
    rw [E]
    exact other

theorem noBA (n : Nat) (L R : Stream) :
    ¬ Reach (cfg .C (false ::: false ::: true ::: false ::: true ::: true ::: true ::: L)
      (rail (n+1) R)) := by
  intro h
  obtain ⟨T,E,D⟩ := railFour n R
  rw [E] at h
  have k := BA.reduce L T h
  apply noAltFBA n L R
  rw [E]
  exact k

theorem peelAllA (m n : Nat) (L R : Stream)
    (H : Reach (cAt n (readWord (List.replicate m TileKind.A) L) R)) :
    Reach (cAt (n+2*m) L R) := by
  induction m generalizing n with
  | zero => simpa [readWord] using H
  | succ m ih =>
    rw [List.replicate_succ] at H
    exact (show n+2+2*m=n+2*(m+1) by omega) ▸ ih (n+2) (peelAA n _ R H)

private theorem pushPaste (x y : List Bool) (R : Stream) : paste (x++y) R = paste x (paste y R) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp only [paste,List.cons_append,ih]

private theorem powersFront (v : List Bool) (n : Nat) :
    ForkAATerminal.powers v (n+1) = v ++ ForkAATerminal.powers v n := by
  induction n with
  | zero => simp [ForkAATerminal.powers]
  | succ n ih =>
    change ForkAATerminal.powers v (n+1) ++ v = v ++ (ForkAATerminal.powers v n ++ v)
    rw [ih,List.append_assoc]

theorem railAtTerminal (m : Nat) (R : Stream) :
    rail (2*m+1) R=paste (rightWord m) R := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : 2*(m+1)+1=(2*m+1)+2 := by omega
    rw [e]
    change four (rail (2*m+1) R)=_
    rw [ih]
    unfold rightWord
    rw [powersFront,List.append_assoc]
    simp only [pushPaste]
    rfl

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

theorem noPureAGate (m : Nat) (L R : Stream) (h : LeftPrefixOdd L []) :
    ¬ Reach (cAt 0 (readWord (List.replicate m TileKind.A) (gate3 L)) R) := by
  intro H
  have t := peelAllA m 0 (gate3 L) R H
  rw [Nat.zero_add] at t
  change Reach (cAt (2*m) (readTile .A (false ::: L)) R) at t
  have u := peelAA (2*m) (false ::: L) R t
  have v : Reach (cfg .C
      (false ::: false ::: true ::: true ::: false ::: false ::: L)
      (rail (2*(m+1)+1) R)) := by
    have e : 2*(m+1)+1=2*m+2+1 := by omega
    rw [e]
    exact u
  rw [railAtTerminal] at v
  rcases oddCaps L h with ⟨T,rfl⟩|⟨T,rfl⟩
  · exact ForkAATerminal.noTerminal (m+1) false T R v
  · exact ForkAATerminal.noTerminal (m+1) true T R v

/-- Positive banks place the first two 100 blocks as the rail's suffix;
the tail contains the rest of the original bank and original arbitrary R. -/
private theorem bankTail (n : Nat) (R : Stream) :
    ∃ T, bank (n+1) R=triple (triple T) := by
  cases n <;> exact ⟨_,rfl⟩

theorem noPositivePureA (m n : Nat) (L R : Stream) (h : LeftPrefixOdd L []) :
    ¬ Reach (forkExit (n+1)
      (true ::: false ::: readWord (List.replicate m TileKind.A) (gate3 L)) R) := by
  intro H
  obtain ⟨T,E⟩ := bankTail n R
  change Reach (cfg .C (false ::: false ::: true ::: true ::: false :::
      readWord (List.replicate m TileKind.A) (gate3 L)) (true ::: false ::: bank (n+1) R)) at H
  rw [E] at H
  exact noPureAGate m L T h H

theorem noPositiveBThenAOrGate3 (n : Nat) (L R : Stream) :
    ¬ Reach (forkExit (n+1) (false ::: true ::: true ::: true ::: L) R) := by
  intro H
  obtain ⟨T,E⟩ := bankTail n R
  change Reach (cfg .C (false ::: false ::: true ::: false ::: true ::: true ::: true ::: L)
      (true ::: false ::: bank (n+1) R)) at H
  rw [E] at H
  exact noBA 0 L T H

def RailRestrictions (n : Nat) (X : Stream) : Prop :=
  ∀ k, n=k+1 →
    (∀ L : Stream, X ≠ (false ::: true ::: true ::: true ::: L)) ∧
    (∀ (m : Nat) (L : Stream), LeftPrefixOdd L [] →
      X ≠ (true ::: false ::: readWord (List.replicate m TileKind.A) (gate3 L)))

theorem reachesRestricted (n : Nat) (X R : Stream) (H : Reach (forkExit n X R)) :
    RailRestrictions n X := by
  intro k E
  subst n
  constructor
  · intro L P
    rw [P] at H
    exact noPositiveBThenAOrGate3 k L R H
  · intro m L odd P
    rw [P] at H
    exact noPositivePureA m k L R odd H

def RestrictedForkExits : Prop :=
  ∃ (n : Nat) (G : Stream) (U : List TileKind) (X R : Stream),
    Gate G ∧ (n=0 ∨ U≠[]) ∧ readWord U G = (true ::: true ::: X) ∧
    RailRestrictions n X ∧ Reach (forkExit n X R)

theorem haltIffRestrictedFork :
    (∃ s, Reach s ∧ step s=none) ↔ OlderSource.RelayFamily ∨ RestrictedForkExits := by
  rw [haltIffRelayOrExit]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨n,G,U,X,R,g,p,E,h⟩
    exact ⟨n,G,U,X,R,g,p,E,reachesRestricted n X R h,h⟩
  · rintro ⟨n,G,U,X,R,g,p,E,_,h⟩
    exact ⟨n,G,U,X,R,g,p,E,h⟩

#print axioms haltIffRestrictedFork
#print axioms aaWalk
#print axioms peelAA
#print axioms peelAllA
#print axioms noPositivePureA
#print axioms noPositiveBThenAOrGate3
end BB6.H452.ForkAA
