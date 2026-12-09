import H452TallMixedWeighted

namespace BB6.H452

/-- All scores shift by the same weighted debit when the entire
sweep is genuinely paid. The final receiving rail is excluded. -/
theorem h452TallScoresAfterPaidSweep (rs : List Nat) (a : Nat)
    (B : ClockBudget (4*a) rs) :
    h452RailScores (clockSweep (4*a) rs) =
      (h452RailScores rs).map (fun score => score-a*4^(rs.length-2)) := by
  induction rs generalizing a with
  | nil => cases B
  | cons w T ih =>
    cases T with
    | nil => rfl
    | cons c R =>
      have B' : ClockBudget (4*(4*a)) (c::R) := B.2.2
      have E := ih (4*a) B'
      cases Z : clockSweep (4*(4*a)) (c::R) with
      | nil =>
        have L := clockSweep_length (4*(4*a)) (c::R)
        rw [Z] at L
        simp at L
      | cons v U =>
        have L := clockSweep_length (4*(4*a)) (c::R)
        rw [Z] at L
        have LU : U.length=R.length := by simpa using L
        change h452RailScores ((w-4*a)::clockSweep (4*(4*a)) (c::R)) = _
        rw [Z]
        simp only [h452RailScores,List.map_cons,List.length_cons,
          show R.length+1+1-2=R.length by omega,LU,
          h452RailCapacityDebit w a B.2.1,Nat.sub_mul]
        apply congrArg (List.cons (h452RailCapacity w * 4^R.length - a * 4^R.length))
        rw [Z] at E
        rw [E]
        cases R with
        | nil => rfl
        | cons h T =>
          simp only [List.length_cons,show T.length+1+1-2=T.length by omega,Nat.pow_succ]
          rw [show 4*a*4^T.length=a*(4^T.length*4) by ac_rfl]

/-- Earliest index of a minimum. An equal score is resolved toward the
left, i.e. the smaller depth index in a right-rail score list. -/
def h452LeastScore : List Nat → Option (Nat × Nat)
  | [] => none
  | v::rs =>
    match h452LeastScore rs with
    | none => some (0,v)
    | some (i,m) => if v≤m then some (0,v) else some (i+1,m)

theorem h452LeastScoreExists (rs : List Nat) :
    h452LeastScore rs=none ↔ rs=[] := by
  cases rs with
  | nil => simp [h452LeastScore]
  | cons w T =>
    cases E : h452LeastScore T with
    | none => simp [h452LeastScore,E]
    | some v => cases v; simp [h452LeastScore,E]; split <;> simp

/-- Selection certificate: the score occurs at the stated index,
no later or earlier score beats it, and every earlier score is
strictly worse. -/
theorem h452LeastScoreSound (rs : List Nat) (idx score : Nat)
    (H : h452LeastScore rs=some (idx,score)) :
    rs[idx]?=some score ∧ (∀ x∈rs,score≤x) ∧
      ∀ j v, j<idx → rs[j]?=some v → score<v := by
  induction rs generalizing idx score with
  | nil => simp [h452LeastScore] at H
  | cons w T ih =>
    cases E : h452LeastScore T with
    | none =>
      have N := (h452LeastScoreExists T).mp E
      simp [h452LeastScore,N] at H
      obtain ⟨rfl,rfl⟩ := H
      simp [N]
    | some p =>
      rcases p with ⟨i,m⟩
      have I := ih i m E
      by_cases W : w≤m
      · simp [h452LeastScore,E,W] at H
        obtain ⟨rfl,rfl⟩ := H
        refine ⟨rfl,?_,by omega⟩
        intro x X
        simp only [List.mem_cons] at X
        rcases X with rfl | X
        · exact Nat.le_refl _
        · exact Nat.le_trans W (I.2.1 _ X)
      · simp [h452LeastScore,E,W] at H
        obtain ⟨rfl,rfl⟩ := H
        refine ⟨I.1,?_,?_⟩
        · intro x X
          simp only [List.mem_cons] at X
          rcases X with rfl | X
          · omega
          · exact I.2.1 _ X
        · intro j v J F
          cases j with
          | zero =>
            have V := Option.some.inj F
            omega
          | succ j =>
            exact I.2.2 j v (by omega) F

/-- Translation of a paid score vector preserves the winning index
and hence the stipulated shallow tie-break. -/
theorem h452LeastScoreTranslate (rs : List Nat) (a : Nat)
    (Paid : ∀ s∈rs,a≤s) :
    h452LeastScore (rs.map (fun x => x-a)) =
      (h452LeastScore rs).map (fun p => (p.1,p.2-a)) := by
  induction rs with
  | nil => rfl
  | cons v T ih =>
    have V : a≤v := Paid _ (by simp)
    have Tail : ∀ s∈T,a≤s := fun s H => Paid _ (List.mem_cons_of_mem _ H)
    rw [List.map_cons]
    simp only [h452LeastScore,ih Tail]
    cases E : h452LeastScore T with
    | none => rfl
    | some p =>
      rcases p with ⟨i,m⟩
      have I := (h452LeastScoreSound T i m E).1
      have Mem : m∈T := List.mem_of_getElem? I
      have M := Tail m Mem
      have Order : v-a≤m-a ↔ v≤m := by omega
      by_cases W : v≤m <;> simp [Order,W]

/-- At each checked child, remove the retired head and translate
every surviving weighted score by exactly the same paid amount. -/
theorem h452TallMixedDigitScores (p q : TallCutEntry) (d : Nat) (D : d<4)
    (O : ClockBudget 0 p.rails)
    (H : p.nextAnyDigit d=some q) :
    h452RailScores (q.head::q.rails) =
      (h452RailScores p.rails).map (fun x => x-d*4^(p.rails.length-2)) := by
  rw [h452TallMixedDigitRight p q d H]
  exact h452TallScoresAfterPaidSweep _ _
    ((h452TallMixedDigitExists p d D O).mp ⟨q,H⟩).2

/-- The minimum can stop the child-entry checker at a live tape, not
the Turing machine: with an odd head and odd nonempty tail the only
reason even child zero is unavailable is a literal W2 or W4 head. -/
theorem h452TallNoChildExactlyThin (p : TallCutEntry)
    (O : p.head%2=1) (Tail : ClockBudget 0 p.rails) :
    (¬∃ q,p.nextAnyDigit 0=some q) ↔ p.head=1 ∨ p.head=3 := by
  rw [h452TallMixedDigitExists p 0 (by decide) Tail]
  simp [O,Tail]
  omega

#print axioms h452TallNoChildExactlyThin
#print axioms h452LeastScoreTranslate
#print axioms h452TallMixedDigitScores
#print axioms h452TallScoresAfterPaidSweep
#print axioms h452LeastScoreSound
end BB6.H452
