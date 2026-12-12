import H452Backward

namespace BB6.H452.DeepGate
open BB6.H452.Backward

abbrev Pats := Array (Array Pat)
abbrev Edges := Array (Array (List Nat))

def patAt (tab : Pats) (i : Nat) : Pat :=
  ((tab[i / 32]?.getD #[])[i % 32]?).getD ⟨.A,[]⟩

def rowAt (es : Edges) (i : Nat) : List Nat :=
  ((es[i / 32]?.getD #[])[i % 32]?).getD []

def checkRow (tab : Pats) (es : Edges) (n i : Nat) : Bool :=
  let p := patAt tab i
  let row := rowAt es i
  rejectsBlank p && row.all (· < n) && decide (row.map (patAt tab) = back p)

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
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at H
    obtain ⟨v,hv,V⟩ := backSound ht p
    rw [←H.2] at hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact ih j (of_decide_eq_true (List.all_eq_true.mp H.1.2 _ hj)) V

theorem mergeChecks {f : Nat → Bool} {i m n : Nat}
    (a : (List.range' i m).all f=true) (b : (List.range' (i+m) n).all f=true) :
    (List.range' i (m+n)).all f=true := by
  rw [←List.range'_append_1, List.all_append, a, b]
  rfl

#print axioms exclusion
end BB6.H452.DeepGate
