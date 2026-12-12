import F368FiniteProduct

/- The product verifier may stop exploring a row only when the
input DFA is already in a checked rejecting sink. This removes
junk continuations during finite checking, not any accepted word. -/
namespace BB6.F368.PrunedProduct
open BB6.F368.FiniteProduct

def prunedRow (input output : DFA) (m : Model) (rows : Array Row) (i : Nat) : Bool :=
  if (rowAt rows i).pos.inner=1 then true else rowCheck input output m rows i

def prunedCheck (input output : DFA) (m : Model) (rows : Array Row) (roots : List Nat) : Bool :=
  zipped rows m.entries roots (start output) &&
    (List.range rows.size).all (prunedRow input output m rows)

private theorem readSink (input : DFA) (sink : ∀ b∈[0,1,2], input.next 1 b=1)
    (w : List Nat) (alpha : ∀ b∈w,b∈[0,1,2]) : input.read 1 w=1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change input.read (input.next 1 b) w=1
    rw [sink b (alpha b (by simp))]
    exact ih fun c C => alpha c (by simp [C])

private theorem pFollows (input output : DFA) (m : Model) (rows : Array Row)
    (checks : ∀ i, i<rows.size → prunedRow input output m rows i=true)
    (sink : ∀ b∈[0,1,2], input.next 1 b=1) (reject : input.accept 1=false)
    {s t : Nat} {ins outs : List Nat} (path : Follows m s ins outs t)
    {p q : Nat} (atRow : ∃ j, j<rows.size ∧ (rowAt rows j).pos=⟨s,p,q⟩)
    (valid : ∀ b∈ins,b∈[0,1,2]) (accepted : input.accept (input.read p ins)=true) :
    ∃ j, j<rows.size ∧ (rowAt rows j).pos=⟨t,input.read p ins,output.read q outs⟩ := by
  induction path generalizing p q with
  | nil => exact atRow
  | @cons s t e ins outs mem tail ih =>
    obtain ⟨j,J,E⟩ := atRow
    have H : p≠1 := by
      intro N
      rw [N,readSink input sink _ valid,reject] at accepted
      contradiction
    have C := checks j J
    unfold prunedRow at C
    rw [E] at C
    have X : (if p=1 then true else rowCheck input output m rows j)=true := C
    rw [ite_eq_right H] at X
    have R := (Bool.and_eq_true_iff.mp X).2
    change zipped rows (m.edges.getD (rowAt rows j).pos.scan []) (rowAt rows j).links
      (move input output (rowAt rows j).pos)=true at R
    rw [E] at R
    obtain ⟨k,K,L⟩ := checkedPositions R mem
    have D := ih ⟨k,K,L⟩ (fun b B => valid b (by simp [B])) accepted
    simpa only [DFA.read,List.foldl_cons,List.foldl_append] using D

theorem prunedModelExclusion {input output : DFA} {m : Model} {rows : Array Row}
    {roots : List Nat} (h : prunedCheck input output m rows roots=true)
    (sink : ∀ b∈[0,1,2], input.next 1 b=1) (reject : input.accept 1=false)
    {s : Nat} {before ins outs after : List Nat} {t : Nat}
    (entry : (s,before)∈m.entries) (path : Follows m s ins outs t)
    (exit : m.exits.getD t none=some after)
    (valid : ∀ b∈ins,b∈[0,1,2]) (accepted : input.accept (input.read 0 ins)=true) :
    output.accept (output.read 0 (before++outs++after))=false := by
  have C := Bool.and_eq_true_iff.mp h
  have checks : ∀ i, i<rows.size → prunedRow input output m rows i=true :=
    fun i I => List.all_eq_true.mp C.2 i (List.mem_range.mpr I)
  obtain ⟨j,J,E⟩ := pFollows input output m rows checks sink reject path
    (checkedPositions C.1 entry) valid accepted
  have A : input.read 0 ins≠1 := by intro H; rw [H,reject] at accepted; contradiction
  have C' := checks j J
  unfold prunedRow at C'
  rw [E] at C'
  have X : (if input.read 0 ins=1 then true else rowCheck input output m rows j)=true := C'
  rw [ite_eq_right A] at X
  have R := (Bool.and_eq_true_iff.mp X).1
  change finalCheck input output m (rowAt rows j).pos=true at R
  rw [E] at R
  unfold finalCheck at R
  dsimp only at R
  rw [exit,accepted] at R
  simp only [Bool.true_and] at R
  have B : ∀ b : Bool, (!b)=true → b=false := by decide
  simpa only [DFA.read,List.foldl_append] using B _ R

#print axioms prunedModelExclusion
end BB6.F368.PrunedProduct
