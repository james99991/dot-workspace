import H452TaggedMinimumBank
import H452SymbolicContextReplay
namespace BB6.H452.Symbolic
set_option maxHeartbeats 1500000

def literalsOnlyL (L : List (TokL × Nat)) : SL :=
  L.map fun (k,w) => (k,w,[])

@[simp] theorem evalLiteralContext (env : Nat → Nat) (L : List (TokL × Nat)) :
    evalL env (literalsOnlyL L)=L := by
  induction L with
  | nil => rfl
  | cons h T ih =>
    obtain ⟨k,w⟩ := h
    cases k <;> simp only [literalsOnlyL,List.map_cons,evalL,bonus_nil,Nat.add_zero] at ih ⊢
    all_goals rw [ih]

def AllTagsBelow {T : Type} (off : Nat) (L : List (Cell T)) : Prop :=
  ∀ c ∈ L, ∀ j ∈ c.2.2, j<off

private theorem bonusAgreeBelow {off : Nat} {e g : Nat → Nat}
    (E : ∀ i, i<off → g i=e i) (T : List Nat) (B : ∀ k ∈ T,k<off) :
    bonus g T=bonus e T := by
  induction T with
  | nil => rfl
  | cons k T ih =>
    change 2*g k+bonus g T=2*e k+bonus e T
    rw [E k (B k (by simp)),ih (fun q Q => B q (List.mem_cons_of_mem k Q))]

private theorem evalLAgreeBelow {off : Nat} {env env' : Nat → Nat}
    (E : ∀ i, i<off → env' i=env i) (L : SL) (B : AllTagsBelow off L) :
    evalL env' L=evalL env L := by
  induction L with
  | nil => rfl
  | cons h L ih =>
    obtain ⟨k,w,ts⟩ := h
    have H := bonusAgreeBelow E ts (B (k,w,ts) (by simp))
    have R := ih (fun c C j J => B c (List.mem_cons_of_mem _ C) j J)
    cases k <;> simp only [evalL,List.map_cons] at R ⊢
    all_goals simp only [H,R]

private theorem evalRAgreeBelow {off : Nat} {env env' : Nat → Nat}
    (E : ∀ i, i<off → env' i=env i) (L : SR) (B : AllTagsBelow off L) :
    evalR env' L=evalR env L := by
  induction L with
  | nil => rfl
  | cons h L ih =>
    obtain ⟨k,w,ts⟩ := h
    have H := bonusAgreeBelow E ts (B (k,w,ts) (by simp))
    have R := ih (fun c C j J => B c (List.mem_cons_of_mem _ C) j J)
    cases k <;> simp only [evalR,List.map_cons] at R ⊢
    all_goals simp only [H,R]

/-- Add an arbitrary actual left suffix and replace the minimum right
bank by any bank satisfying its scalar budget. The chosen environment
does not alter the exposed prefixes. -/
theorem h452LinkTaggedGapInput (env : Nat → Nat) (s : SymConfig) (off f : Nat)
    (L : List (TokL × Nat)) (R : List Nat)
    (P : AllTagsBelow off s.L) (Q : AllTagsBelow off s.R)
    (B : ClockBudget f R) (F : f%2=0) :
    ∃ env', interp env' (addLeftContext (literalsOnlyL L)
      ⟨s.mode,s.L,s.R++packRails (minBudgetRails f R.length off)⟩) =
      ⟨s.mode,evalL env s.L++L,evalR env s.R++corePack R⟩ := by
  obtain ⟨env',E,H⟩ := h452InterpretTaggedMinimumBank env f off R B F
  refine ⟨env',?_⟩
  have HL := evalLAgreeBelow E s.L P
  have HR := evalRAgreeBelow E s.R Q
  simp only [interp,addLeftContext]
  have C : evalL env' (s.L++literalsOnlyL L)=evalL env s.L++L := by
    unfold evalL at ⊢
    rw [List.map_append]
    change evalL env' s.L ++ evalL env' (literalsOnlyL L)=_
    rw [HL,evalLiteralContext]
    rfl
  have D : evalR env' (s.R++packRails (minBudgetRails f R.length off))=
      evalR env s.R++corePack R := by
    unfold evalR at ⊢
    rw [List.map_append]
    change evalR env' s.R ++ evalR env' (packRails (minBudgetRails f R.length off))=_
    rw [HR,H]
    rfl
  rw [C,D]

#print axioms h452LinkTaggedGapInput
end BB6.H452.Symbolic
