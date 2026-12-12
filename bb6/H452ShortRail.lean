import H452ShortRailStencils
namespace BB6.H452.ShortRail
open BB6.H452.Backward

def ones : Nat → Stream → Stream
  | 0, R => R
  | n+1, R => true ::: ones n R

def zeros4 (R : Stream) : Stream := false ::: false ::: false ::: false ::: R

def rail (k n : Nat) (L R : Stream) : Cfg :=
  cfg .A (false ::: ones k (false ::: L)) (true ::: false ::: ones n (zeros4 R))

def target (k : Nat) (L R : Stream) : Cfg :=
  cfg .C (false ::: false ::: ones k (false ::: L)) (zeros4 R)

section Tile
variable (L S : Stream)
private def x5 := cfg .A (false ::: L) (true ::: false ::: true ::: S)
private def x4 := cfg .B (true ::: true ::: L) (false ::: true ::: S)
private def x3 := cfg .C (false ::: false ::: true ::: L) (true ::: S)
private def x2 := cfg .A (true ::: true ::: false ::: true ::: L) S
private def x1 := cfg .F (true ::: false ::: true ::: L) (false ::: S)
private def x0 := cfg .A (false ::: true ::: L) (true ::: false ::: S)

private theorem t5 : step (x5 L S)=some (x4 L S) := stepR (by rfl) _ _
private theorem t4 : step (x4 L S)=some (x3 L S) := stepR (by rfl) _ _
private theorem t3 : step (x3 L S)=some (x2 L S) := stepR (by rfl) _ _
private theorem t2 : step (x2 L S)=some (x1 L S) := stepL (by rfl) _ _
private theorem t1 : step (x1 L S)=some (x0 L S) := stepL (by rfl) _ _

theorem railStep (k n : Nat) (L R : Stream) : walk 5 (rail k (n+1) L R)=some (rail (k+1) n L R) := by
  let P := ones k (false ::: L)
  let Q := ones n (zeros4 R)
  change walk 5 (x5 P Q)=some (x0 P Q)
  simp [walk,t5,t4,t3,t2,t1]

set_option maxHeartbeats 0 in
theorem railPred (k n : Nat) (L R : Stream) (reach : Reach (rail (k+2) n L R)) :
    Reach (rail (k+1) (n+1) L R) := by
  let P := true ::: ones k (false ::: L)
  let Q := ones n (zeros4 R)
  change Reach (x0 P Q) at reach
  change Reach (x5 P Q)
  have pick (p : Pat)
    (w : patternHolds p (x0 P Q))
    (rw : Reach (x0 P Q) → patternHolds p (x0 P Q) →
      step (x1 P Q) = some (x0 P Q) → (x1 P Q).mode = .F ∧ (x1 P Q).tape 0 = true →
      step (x2 P Q) = some (x1 P Q) → (x2 P Q).mode = .A ∧ (x2 P Q).tape 0 = true →
      step (x3 P Q) = some (x2 P Q) → (x3 P Q).mode = .C ∧ (x3 P Q).tape 0 = false →
      step (x4 P Q) = some (x3 P Q) → (x4 P Q).mode = .B ∧ (x4 P Q).tape 0 = true →
      step (x5 P Q) = some (x4 P Q) → (x5 P Q).mode = .A ∧ (x5 P Q).tape 0 = false →
      Reach (x5 P Q)) : Reach (x5 P Q) :=
    rw reach w (t1 P Q) ⟨rfl,rfl⟩ (t2 P Q) ⟨rfl,rfl⟩ (t3 P Q) ⟨rfl,rfl⟩
      (t4 P Q) ⟨rfl,rfl⟩ (t5 P Q) ⟨rfl,rfl⟩
  rcases n with _|_|_|n
  · exact pick Stencil.zero.p0 (by
      simp only [patternHolds,Stencil.zero.p0,List.mem_cons,List.mem_nil_iff,or_false]; constructor
      · rfl
      · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) Stencil.zero.rewind
  · exact pick Stencil.one.p0 (by
      simp only [patternHolds,Stencil.one.p0,List.mem_cons,List.mem_nil_iff,or_false]; constructor
      · rfl
      · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) Stencil.one.rewind
  · exact pick Stencil.two.p0 (by
      simp only [patternHolds,Stencil.two.p0,List.mem_cons,List.mem_nil_iff,or_false]; constructor
      · rfl
      · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) Stencil.two.rewind
  · exact pick Stencil.large.p0 (by
      simp only [patternHolds,Stencil.large.p0,List.mem_cons,List.mem_nil_iff,or_false]; constructor
      · rfl
      · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) Stencil.large.rewind
end Tile

section Ending
variable (L S : Stream)
private def y2 := cfg .A (false ::: L) (true ::: false ::: S)
private def y1 := cfg .B (true ::: true ::: L) (false ::: S)
private def y0 := cfg .C (false ::: false ::: true ::: L) S
private theorem v2 : step (y2 L S)=some (y1 L S) := stepR (by rfl) _ _
private theorem v1 : step (y1 L S)=some (y0 L S) := stepR (by rfl) _ _

theorem finalStep (k : Nat) (L R : Stream) : walk 2 (rail k 0 L R)=some (target (k+1) L R) := by
  let P := ones k (false ::: L)
  let Q := zeros4 R
  change walk 2 (y2 P Q)=some (y0 P Q)
  simp [walk,v2,v1]

theorem finalPred (k : Nat) (L R : Stream) (reach : Reach (target (k+3) L R)) :
    Reach (rail (k+2) 0 L R) := by
  let P := ones (k+2) (false ::: L)
  let Q := zeros4 R
  change Reach (y0 P Q) at reach
  change Reach (y2 P Q)
  apply Stencil.short.rewind reach _ (v1 P Q) ⟨rfl,rfl⟩ (v2 P Q) ⟨rfl,rfl⟩
  simp only [patternHolds,Stencil.short.p0,List.mem_cons,List.mem_nil_iff,or_false]
  constructor
  · rfl
  · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
end Ending

theorem railAllPred (k n : Nat) (L R : Stream) (reach : Reach (rail (k+1) n L R)) :
    Reach (rail 1 (n+k) L R) := by
  induction k generalizing n with
  | zero => exact reach
  | succ k ih =>
    have r := railPred k n L R reach
    simpa [show n+1+k=n+(k+1) by omega] using ih (n+1) r

theorem railAllStep (k n : Nat) (L R : Stream) :
    walk (5*k) (rail 1 (n+k) L R) = some (rail (k+1) n L R) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have w := walkJoin (ih (n+1)) (railStep (k+1) n L R)
    rwa [show n+1+k=n+(k+1) by omega, show 5*k+5=5*(k+1) by omega] at w

/-- All short-arm corridors with at least three left ones have a canonical entrance.
The tape tails are arbitrary and preserved, and k+1 is the initial runway length. -/
theorem shortRail (k : Nat) (L R : Stream) :
    (Reach (target (k+3) L R) ↔ Reach (rail 1 (k+1) L R)) ∧
    walk (5*(k+1)+2) (rail 1 (k+1) L R) = some (target (k+3) L R) := by
  have w := walkJoin (railAllStep (k+1) 0 L R) (finalStep (k+2) L R)
  simp only [Nat.zero_add] at w
  exact ⟨⟨fun h => by simpa using railAllPred (k+1) 0 L R (finalPred k L R h),
    fun h => walkReach h w⟩, w⟩

#print axioms shortRail
end BB6.H452.ShortRail
