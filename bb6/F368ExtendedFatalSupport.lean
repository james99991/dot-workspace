import F368FiniteProduct

namespace BB6.F368.ExtendedFatalSupport
open BB6.F368.FiniteProduct

def agreeAdvance (d a b : DFA) (p : Position) (x : Nat) : Position :=
  ⟨d.next p.scan x,a.next p.inner x,b.next p.outer x⟩

def agreeRow (d a b : DFA) (rows : Array Row) (i : Nat) : Bool :=
  let r := rowAt rows i
  decide (d.accept r.pos.scan=(a.accept r.pos.inner && !b.accept r.pos.outer)) &&
    zipped rows ([0,1,2] : List Nat) r.links (agreeAdvance d a b r.pos)

theorem agreeRead {d a b : DFA} {rows : Array Row}
    (checked : (List.range rows.size).all (agreeRow d a b rows)=true)
    {w : List Nat} {s t u : Nat}
    (start : ∃ i, i<rows.size ∧ (rowAt rows i).pos=⟨s,t,u⟩)
    (alpha : ∀ x∈w,x∈[0,1,2]) :
    d.accept (d.read s w)=(a.accept (a.read t w) && !b.accept (b.read u w)) := by
  induction w generalizing s t u with
  | nil =>
    obtain ⟨i,hi,H⟩ := start
    have C := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
    have E := (Bool.and_eq_true_iff.mp C).1
    rw [H] at E
    exact of_decide_eq_true E
  | cons x w ih =>
    obtain ⟨i,hi,H⟩ := start
    have C := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
    have E := (Bool.and_eq_true_iff.mp C).2
    rw [H] at E
    have K := checkedPositions E (alpha x (by simp))
    exact ih K (fun y Y => alpha y (by simp [Y]))

end BB6.F368.ExtendedFatalSupport
