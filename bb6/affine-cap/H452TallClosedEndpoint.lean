import H452TallClosedGuard

namespace BB6.H452

def tallClosedA (p : TallCutEntry) : Nat → Nat
  | 0 => p.a
  | k+1 => ((p.head::p.rails).drop k).headD 0 - (4^(k+1)+1)

def tallClosedLeft (p : TallCutEntry) : Nat → List (TokL × Nat)
  | 0 => p.suffix
  | k+1 => (.Z,0)::(.W,0)::(.Z,0)::(.W,tallClosedA p k)::tallClosedLeft p k

private theorem nextFourthLeft (p q : TallCutEntry) (H : p.nextFourth=some q) :
    q.a=p.head-5 ∧ q.suffix=(.Z,0)::(.W,0)::(.Z,0)::(.W,p.a)::p.suffix := by
  unfold TallCutEntry.nextFourth at H
  by_cases C : p.checkFourth=true
  · rw [ite_eq_left C] at H
    cases E : clockSweep 12 p.rails with
    | nil => simp [E] at H
    | cons c S =>
      rw [E] at H
      cases H
      exact ⟨rfl,rfl⟩
  · rw [ite_eq_right C] at H
    cases H

private theorem oneFourth (p : TallCutEntry) : h452TallFourthRun 1 p=p.nextFourth := by
  cases E : p.nextFourth <;> simp [h452TallFourthRun,E]

/-- Retired left blocks are computed from the original right words,
not from values of the recursive run. -/
theorem h452TallFourthCheckedLeft (k : Nat) (p q : TallCutEntry)
    (H : h452TallFourthRun k p=some q) :
    q.a=tallClosedA p k ∧ q.suffix=tallClosedLeft p k := by
  induction k generalizing q with
  | zero =>
    have E := Option.some.inj H
    subst q
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    have HC := (h452TallFourthRunClock (k+1) p q H).1
    rw [h452TallFourthRunAppend] at H
    cases E : h452TallFourthRun k p with
    | none => simp [E] at H
    | some r =>
      simp only [E,Option.bind] at H
      rw [oneFourth] at H
      have Left := nextFourthLeft r q H
      have Right := h452TallFourthCheckedRight k p r E
      have I := ih r E
      constructor
      · rw [Left.1]
        cases L : (p.head::p.rails).drop k with
        | nil =>
          have l := congrArg List.length L
          simp at l
          omega
        | cons w T =>
          cases T with
          | nil =>
            have l := congrArg List.length L
            simp at l
            omega
          | cons z S =>
            rw [L] at Right
            have R := (List.cons.inj Right).1
            rw [tallClosedA,L,List.headD_cons]
            change r.head=w-(4^(k+1)-4) at R
            rw [R]
            have P : 4≤4^(k+1) := by
              rw [Nat.pow_succ]
              have PP : 1≤4^k := Nat.one_le_pow _ _ (by decide)
              omega
            omega
      · simp only [Left.2,tallClosedLeft,I.1,I.2]

/-- Endpoint construction from only the geometric sweep and the
original widths. The recursive machine checker does not occur here. -/
def h452TallClosedEndpoint (k : Nat) (p : TallCutEntry) : TallCutEntry :=
  let right := clockSweep (4^(k+1)-4) ((p.head::p.rails).drop k)
  ⟨p.time+(72*(4^p.rails.length-4^(p.rails.length-k))-11*k),
    tallClosedA p k,right.headD 0,right.tail,tallClosedLeft p k⟩

theorem h452TallFourthEndpointExact (k : Nat) (p q : TallCutEntry)
    (H : h452TallFourthRun k p=some q) : q=h452TallClosedEndpoint k p := by
  have C := h452TallFourthCheckedClock _ _ _ H
  have R := h452TallFourthCheckedRight _ _ _ H
  have L := h452TallFourthCheckedLeft _ _ _ H
  have Ehead := congrArg (fun ws : List Nat => ws.headD 0) R
  have Erest := congrArg List.tail R
  rcases q with ⟨time,a,head,rails,suffix⟩
  simp only [List.headD_cons] at Ehead
  simp only [List.tail_cons] at Erest
  change time=_ at C
  have A := L.1
  have S := L.2
  change a=_ at A
  change suffix=_ at S
  change head=_ at Ehead
  change rails=_ at Erest
  simp only [h452TallClosedEndpoint,←C,←A,←S,←Ehead,←Erest]

theorem h452TallClosedExact (k : Nat) (p : TallCutEntry) (K : 0<k)
    (C : h452TallClosedCheck k (p.head::p.rails)=true) :
    h452TallFourthRun k p=some (h452TallClosedEndpoint k p) := by
  obtain ⟨q,E⟩ := (h452TallFourthClosedGuardIff k p K).mpr ((h452TallClosedCheckIff k _).mp C)
  rw [← h452TallFourthEndpointExact k p q E]
  exact E

#print axioms h452TallFourthCheckedLeft
#print axioms h452TallClosedExact
end BB6.H452
