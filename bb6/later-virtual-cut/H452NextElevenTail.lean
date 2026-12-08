import ThinNextTall
namespace BB6.H452
set_option maxHeartbeats 1500000

/-- After taking off the F4 prefix, the left deposit rows are rotated
by half a row. This is exactly the orientation for the 11-macro sweep. -/
theorem h452TallRunElevenShape (k a b : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : h452NormalizeTallRunBudget k a R) :
    ∃ W : List Nat, W.length=k ∧
      (.Z,0)::(.W,0)::(h452NormalizeTallRun k a b R T).2.2.2.1 =
      h452NormalizeElevenLeft W ((.Z,0)::(.W,0)::T) := by
  induction k generalizing a b R T with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ k ih =>
    cases R with
    | nil => exact False.elim B
    | cons p R =>
      cases R with
      | nil => exact False.elim B
      | cons q R =>
        have N := B.2.2.2.2.2.2.2
        obtain ⟨W,L,E⟩ := ih ((p-21)/2) (a-1) (clockSweep 48 (q::R)) (h452NormalizeTallDeposit b T) N
        refine ⟨W++[b+2],by simp [L],?_⟩
        simp only [h452NormalizeTallRun]
        rw [E]
        simp only [h452NormalizeElevenLeft,List.foldr_append,List.foldr_cons,List.foldr_nil,h452NormalizeTallDeposit]
        congr 1

theorem h452ElevenTailAppendOne (W : List Nat) (b : Nat) (T : List (TokL × Nat)) :
    h452NormalizeElevenLeft W ((.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+2)::T)=
      h452NormalizeElevenLeft (W++[b]) T := by
  simp [h452NormalizeElevenLeft,List.foldr_append]

def H452ElevenTail (w : Nat) (T : List (TokL × Nat)) : Prop :=
  ∃ (i : Nat) (W : List Nat) (U : List (TokL × Nat)),
    w=2*i+2 ∧ W.length=345 ∧ T=h452NormalizeElevenLeft W U

#print axioms h452TallRunElevenShape
end BB6.H452
