import H452SymbolicFrameProof
import H452Normalize33Monotone
namespace BB6.H452.Symbolic
set_option maxHeartbeats 150000
set_option maxRecDepth 1024

def canonicalRail (env : Nat → Nat) (r : Rail) : Nat := r.1/2+bonus env r.2/2

def canonicalLeftWords (W : List Nat) (T : List (TokL × Nat)) :=
  W.foldr (fun d V => (.Z,1)::(.W,2*d+1)::V) T

/-- The suffix's arbitrary symbolic even offsets preserve canonical parity. -/
theorem canonicalRailCount (env : Nat → Nat) (r : Rail)
    (O : r.1%2=1) :
    2*canonicalRail env r+1 = r.1+bonus env r.2 := by
  have B := bonus_even env r.2
  unfold canonicalRail
  omega

theorem canonicalTailRead (env : Nat → Nat) (R : List Rail)
    (O : ∀ r∈R, r.1%2=1) :
    evalL env ((.Z,1,[])::symbolicStack R [(.W,1,[]),(.O,1,[])]) =
      canonicalLeftWords (R.map (canonicalRail env)++[0]) [(.O,1)] := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    obtain ⟨b,t⟩ := r
    have H := canonicalRailCount env (b,t) (O _ (by simp))
    have K := ih (fun q Q => O q (by simp [Q]))
    change (.Z,1)::(.W,b+bonus env t)::evalL env ((.Z,1,[])::symbolicStack R [(.W,1,[]),(.O,1,[])]) =
      (.Z,1)::(.W,2*canonicalRail env (b,t)+1)::canonicalLeftWords (R.map (canonicalRail env)++[0]) [(.O,1)]
    rw [H,K]

theorem canonicalLower (env : Nat → Nat) (R : List Rail) :
    H452RailLower (R.map (fun v => v.1/2)) (R.map (canonicalRail env)) := by
  induction R with
  | nil => exact .nil
  | cons r R ih =>
    exact .cons (Nat.le_add_right ..) ih

theorem canonicalRightOffset (env : Nat → Nat) (R : List Rail) :
    H452RailEvenOffset (bases R) (R.map (fun v => v.1+bonus env v.2)) := by
  induction R with
  | nil => exact .nil
  | cons r R ih =>
    have E := bonus_even env r.2
    have K : r.1+bonus env r.2=r.1+2*(bonus env r.2/2) := by omega
    change H452RailEvenOffset (r.1::bases R) ((r.1+bonus env r.2)::R.map (fun v => v.1+bonus env v.2))
    rw [K]
    exact .cons ih

#print axioms canonicalTailRead
#print axioms canonicalLower
#print axioms canonicalRightOffset
end BB6.H452.Symbolic
