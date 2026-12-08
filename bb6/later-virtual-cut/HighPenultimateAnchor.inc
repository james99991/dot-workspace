section
theorem h452HighShortSuffix (j p : Nat) (A ps : List Nat) :
    let f := dTwoFloorHighData j p A ps
    ∃ B, f.1::f.2.2=B++p::ps := by
  induction j generalizing p A ps with
  | zero => exact ⟨[],rfl⟩
  | succ j ih =>
    cases A with
    | nil => exact ⟨[],rfl⟩
    | cons h A =>
      obtain ⟨B,E⟩ := ih ((h-5)/2) (sweepOlderPrefix 4 A) (p::ps)
      exact ⟨B++[(h-5)/2],by simpa only [dTwoFloorHighData,List.append_assoc,List.cons_append,List.nil_append] using E⟩

theorem h452HighShortPenultimate (j p h : Nat) (A : List Nat)
    (J : 1≤j) (H : 47≤h) :
    let f := dTwoFloorHighData j p (h::A) []
    ∃ B g, 21≤g ∧ f.1::f.2.2=B++[g,p] := by
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨B,E⟩ := h452HighShortSuffix j ((h-5)/2) (sweepOlderPrefix 4 A) [p]
    exact ⟨B,(h-5)/2,by omega,E⟩
#print axioms h452HighShortSuffix
#print axioms h452HighShortPenultimate
end
