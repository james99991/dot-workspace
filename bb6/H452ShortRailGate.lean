import H452ShortRail
import H452GateTileOrigin

namespace BB6.H452.ShortRail
open BB6.H452.Backward
open BB6.H452.DeepGate.Origin.L111 (cShort)

private theorem bounded (s : Cfg) (r : Reach s) :
    ∃ n : Nat, ∀ i : Int, i < -(n : Int) ∨ (n : Int) < i → s.tape i=false := by
  induction r with
  | initial => exact ⟨0,fun _ _ => rfl⟩
  | @next s t r p ih =>
    obtain ⟨n,hn⟩ := ih
    rcases s with ⟨q,T⟩
    cases iv : instruction q (T 0) with
    | none => simp [step,iv] at p
    | some v =>
      obtain ⟨w,d,q'⟩ := v
      have hd : d=1 ∨ d=-1 := by cases q <;> cases bits : T 0 <;> simp [instruction,bits] at iv <;> omega
      simp only [step,iv,Option.map_some,Option.some.injEq] at p
      subst t
      refine ⟨n+1,fun i hi => ?_⟩
      change moved d w T i=false
      have ecc : i+d < -(n : Int) ∨ (n : Int) < i+d := by
        rcases hd with hd|hd <;> rcases hi with hi|hi <;> omega
      have en : i+d ≠ 0 := by rcases ecc with e|e <;> omega
      exact ite_eq_right en |>.trans (hn _ ecc)

private theorem streamSplit (x : Stream) (k : Nat) (zero : x k=false) :
    ∃ j L, x = ones j (false ::: L) := by
  induction k generalizing x with
  | zero =>
    exact ⟨0,cut x,by funext i; cases i with | zero => exact zero | succ _ => rfl⟩
  | succ k ih =>
    by_cases h : x 0=false
    · exact ⟨0,cut x,by funext i; cases i with | zero => exact h | succ _ => rfl⟩
    · obtain ⟨j,L,e⟩ := ih (cut x) zero
      have A : x 0 = true := by cases h' : x 0 <;> simp_all
      refine ⟨j+1,L,?_⟩
      calc
        x = (true ::: cut x) := by funext i; cases i with | zero => exact A | succ _ => rfl
        _ = _ := by rw [e]; rfl

theorem canonicalShort {s : Cfg} (r : Reach s) (h : patternHolds cShort s)
    (one : s.tape 5=true) :
    ∃ k L R, R 0=true ∧ s = target (k+3) L R := by
  obtain ⟨n,hn⟩ := bounded s r
  let U : Stream := fun i => s.tape (-(i : Int)-5)
  let R : Stream := fun i => s.tape ((i : Int)+5)
  have Z : U n=false := hn _ (Or.inl (by omega))
  obtain ⟨k,L,e⟩ := streamSplit U n Z
  refine ⟨k,L,R,one,?_⟩
  have E : s.tape = (target (k+3) L R).tape := by
    funext i
    have H (j : Int) (b : Bool) (atC : (j,b) ∈ cShort.cells) : s.tape j=b :=
      h.2 _ atC
    change s.tape i = tape (false ::: false ::: true ::: true ::: true ::: ones k (false ::: L)) (zeros4 R) i
    rw [← e]
    by_cases hl : i≤0
    · simp only [tape,hl,ite_true]
      by_cases hh : i ≤ -5
      · obtain ⟨j,hj⟩ : ∃ j : Nat, (-i).toNat = j+5 := ⟨(-i).toNat-5,by omega⟩
        have eq : -(j : Int)-5=i := by omega
        simp [hj,put,U,eq]
      · have j : i=0 ∨ i= -1 ∨ i= -2 ∨ i= -3 ∨ i= -4 := by omega
        rcases j with rfl|rfl|rfl|rfl|rfl <;> first | exact H _ false (by decide) | exact H _ true (by decide)
    · simp only [tape,hl,ite_false]
      by_cases hr : 5 ≤ i
      · obtain ⟨j,hj⟩ : ∃ j : Nat, (i-1).toNat = j+4 := ⟨(i-1).toNat-4,by omega⟩
        have eq : (j : Int)+5=i := by omega
        simp [hj,put,zeros4,R,eq]
      · have j : i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
        rcases j with rfl|rfl|rfl|rfl <;> first | exact H _ false (by decide) | exact H _ true (by decide)
  cases s with
  | mk q T =>
    have hq : q=.C := h.1
    subst q
    exact congrArg (Cfg.mk .C) E

theorem shortObstructionRail {s : Cfg} (r : Reach s) (h : patternHolds cShort s)
    (one : s.tape 5 = true) :
    ∃ k L R, R 0=true ∧ Reach (rail 1 (k+1) L R) ∧
      walk (5*(k+1)+2) (rail 1 (k+1) L R) = some s := by
  obtain ⟨k,L,R,hR,E⟩ := canonicalShort r h one
  subst s
  exact ⟨k,L,R,hR,(shortRail k L R).1.mp r,(shortRail k L R).2⟩

/-- The non-long branch of the repeated halt-origin proof needs a reachable
A0 with one left 1 and a nonempty right runway before the inherited marker. -/
theorem gateRepeatedRailOrigin (n : Nat) {s : Cfg} (r : Reach s)
    (arm : BB6.H452.GateTileOrigin.AtGateArm s)
    (tiles : BB6.H452.ShortOriginTransport.Tiles s.tape (n+1)) :
    (∃ k L R, R 0=true ∧ Reach (rail 1 (k+1) L R)) ∨
    (∃ u, Reach u ∧ BB6.H452.ShortOriginTransport.CHead u ∧
      ∀ i ≥ 1, u.tape i=s.tape (i+7*((n+1 : Nat) : Int))) := by
  rcases BB6.H452.GateTileOrigin.gateRepeatedOrigin n r arm tiles with ⟨u,hu,hp,hc⟩|h
  · obtain ⟨k,L,R,hR,hr,_⟩ := shortObstructionRail hu hp hc
    exact Or.inl ⟨k,L,R,hR,hr⟩
  · exact Or.inr h

/-- After a forced long tile the short branch has exactly three left ones.
The inherited left tail begins 110, so only one fixed entrance cylinder remains
as the possible short obstruction, independent of the number of repeated tiles. -/
theorem gateRepeatedFixedRail (n : Nat) {s : Cfg} (r : Reach s)
    (arm : BB6.H452.GateTileOrigin.AtGateArm s)
    (tiles : BB6.H452.ShortOriginTransport.Tiles s.tape (n+1)) :
    (∃ L R, L 0=true ∧ L 1=true ∧ L 2=false ∧ R 0=true ∧ Reach (rail 1 1 L R)) ∨
    (∃ u, Reach u ∧ BB6.H452.ShortOriginTransport.CHeadSeven u ∧
      ∀ i ≥ 1, u.tape i=s.tape (i+7*((n+1 : Nat) : Int))) := by
  rcases BB6.H452.GateTileOrigin.gateRepeatedOriginSeven n r arm tiles with
    ⟨u,hu,hp,hc,h5,h6,h7,h8⟩|h
  · obtain ⟨k,L,R,hR,E⟩ := canonicalShort hu hp hc
    cases k with
    | zero =>
      rw [E] at h6 h7 h8 hu
      exact Or.inl ⟨L,R,h6,h7,h8,hR,(shortRail 0 L R).1.mp hu⟩
    | succ k =>
      rw [E] at h5
      change true=false at h5
      cases h5
  · exact Or.inr h

#print axioms gateRepeatedFixedRail

#print axioms shortObstructionRail
#print axioms gateRepeatedRailOrigin
end BB6.H452.ShortRail
