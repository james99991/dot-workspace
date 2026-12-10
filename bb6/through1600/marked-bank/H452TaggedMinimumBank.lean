import H452SymbolicCore
import H452CanonExactGate
namespace BB6.H452.Symbolic
set_option maxHeartbeats 1500000

def minBudgetWidth (f n i : Nat) : Nat := 1+(if i+1=n then 0 else f*4^i)

def minBudgetRails (f n off : Nat) : List Rail :=
  (List.range n).map fun i => (minBudgetWidth f n i,[off+i])

private theorem budgetOddAt (f : Nat) (R : List Nat) (B : ClockBudget f R)
    (i : Nat) (I : i<R.length) : R[i]%2=1 := by
  induction R generalizing f i with
  | nil => exact False.elim B
  | cons h R ih =>
    cases R with
    | nil =>
      have Z : i=0 := by simp at I; omega
      subst i
      exact B
    | cons w T =>
      cases i with
      | zero => exact B.1
      | succ i =>
        exact ih (4*f) B.2.2 i (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using I)

private theorem minBudgetFit (f : Nat) (R : List Nat) (B : ClockBudget f R)
    (E : f%2=0) (i : Nat) (I : i<R.length) :
    let a := minBudgetWidth f R.length i
    a+2*((R[i]-a)/2)=R[i] := by
  have P := budgetOddAt f R B i I
  unfold minBudgetWidth
  by_cases J : i+1=R.length
  · simp only [J, ite_true,Nat.add_zero]
    omega
  · simp only [J, ite_false]
    have K := h452ClockBudgetInteriorAt f R B i (by omega)
    have H : (f*4^i)%2=0 := by
      rw [Nat.mul_mod,E,Nat.zero_mul,Nat.zero_mod]
    omega

/-- Fill the fresh deep tags from an arbitrary actual bank satisfying
the scalar budget. Every environment slot below the fresh offset
is preserved so the exposed symbols can use it unchanged. -/
theorem h452InterpretTaggedMinimumBank (env : Nat → Nat) (f off : Nat)
    (R : List Nat) (B : ClockBudget f R) (E : f%2=0) :
    ∃ env' : Nat → Nat, (∀ i, i<off → env' i=env i) ∧
      evalR env' (packRails (minBudgetRails f R.length off)) = corePack R := by
  let env' := fun i => if i<off then env i else
    ((R[i-off]?).getD 0-minBudgetWidth f R.length (i-off))/2
  refine ⟨env',fun i I => by simp [env',I],?_⟩
  rw [evalPack]
  congr 1
  apply List.ext_getElem
  · simp [minBudgetRails,bases,offsets]
  · intro i P Q
    have I : i<R.length := Q
    have O : ¬off+i<off := by omega
    simp only [List.getElem_zipWith,bases,offsets,minBudgetRails,List.getElem_map,List.getElem_range,
      bonus, List.foldr_cons,List.foldr_nil,Nat.add_zero,env',O,ite_false,Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem I,Option.getD_some]
    exact minBudgetFit f R B E i I

#print axioms h452InterpretTaggedMinimumBank
end BB6.H452.Symbolic
