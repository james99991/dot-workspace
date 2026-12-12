import H452DeepGateSupport

namespace BB6.H452.CompressedBackward
open BB6.H452.Backward BB6.H452.DeepGate

/-- All configurations matching the first cylinder also match the second. -/
def covers (src dst : Pat) : Bool :=
  decide (src.mode = dst.mode) && dst.cells.all (fun x => decide (x ∈ src.cells))

theorem coverSound {p q : Pat} {s : Cfg} (e : covers p q=true)
    (hit : patternHolds p s) : patternHolds q s := by
  simp only [covers,Bool.and_eq_true] at e
  obtain ⟨eq,cc⟩ := e
  have E : p.mode=q.mode := of_decide_eq_true eq
  refine ⟨hit.1.trans E,?_⟩
  intro x hx
  exact hit.2 x (of_decide_eq_true (List.all_eq_true.mp cc x hx))

def checkRow (tab : Pats) (es : Edges) (n i : Nat) : Bool :=
  let p := patAt tab i
  let row := rowAt es i
  rejectsBlank p && row.all (· < n) &&
    (back p).all (fun source => row.any (fun j => covers source (patAt tab j)))

theorem exclusion (tab : Pats) (es : Edges) (n : Nat)
    (ok : (List.range' 0 n).all (checkRow tab es n) = true)
    {s : Cfg} (hr : Reach s) : ∀ i < n, ¬ patternHolds (patAt tab i) s := by
  have K : ∀ i < n, checkRow tab es n i = true := by
    intro i hi
    apply List.all_eq_true.mp ok
    simp [hi]
  induction hr with
  | initial =>
    intro i hi p
    have H := K i hi
    simp only [checkRow, Bool.and_eq_true] at H
    rcases H with ⟨⟨H,_⟩,_⟩
    have hm : (patAt tab i).mode = .A := p.1.symm
    have ha : (patAt tab i).cells.any (fun x => x.2) = true := by
      simpa [rejectsBlank,hm] using H
    obtain ⟨x,hx,hb⟩ := List.any_eq_true.mp ha
    have hc : false = x.2 := p.2 x hx
    simp [← hc] at hb
  | next hr ht ih =>
    intro i hi p
    have H := K i hi
    simp only [checkRow, Bool.and_eq_true] at H
    obtain ⟨v,hv,V⟩ := backSound ht p
    obtain ⟨j,hj,Hj⟩ := List.any_eq_true.mp (List.all_eq_true.mp H.2 v hv)
    exact ih j (of_decide_eq_true (List.all_eq_true.mp H.1.2 _ hj)) (coverSound Hj V)

#print axioms exclusion
end BB6.H452.CompressedBackward
