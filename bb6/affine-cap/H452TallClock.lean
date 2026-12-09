import H452TallCut

namespace BB6.H452

/-- Cost of entering the fourth child at m right words, k times. -/
def tallFourthClock : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,m => 46+3*coreCount (m-2)+tallFourthClock k (m-1)

private theorem tallFourthClockLower (k m : Nat) : 46*k≤tallFourthClock k m := by
  induction k generalizing m with
  | zero => simp [tallFourthClock]
  | succ k ih =>
    have H := ih (m-1)
    simp only [tallFourthClock]
    omega

/-- Closed arithmetic form, including the actual finite clock loss of
eleven per fourth-child entry. The restriction guarantees there is
still a right word at the endpoint. -/
theorem h452TallFourthClockFormula (k m : Nat) (K : k<m) :
    tallFourthClock k m =
      72*(4^(m-1)-4^(m-k-1))-11*k := by
  induction k generalizing m with
  | zero => simp [tallFourthClock]
  | succ k ih =>
    have K' : k<m-1 := by omega
    let A : Nat := 4^(m-1)
    let B : Nat := 4^(m-2)
    let C : Nat := 4^(m-(k+1)-1)
    have E₀ : A=4*B := by
      unfold A B
      rw [show m-1=(m-2)+1 by omega,Nat.pow_succ,Nat.mul_comm]
    have E₁ : tallFourthClock k (m-1)=72*(B-C)-11*k := by
      have H := ih (m-1) K'
      rw [show m-1-1=m-2 by omega,show m-1-k-1=m-(k+1)-1 by omega] at H
      exact H
    have Hlow := tallFourthClockLower k (m-1)
    have Pay : 11*k ≤ 72*(B-C) := by
      rw [E₁] at Hlow
      omega
    have BC : C≤B := Nat.pow_le_pow_right (by decide) (by omega)
    have Core : coreCount (m-2)+19=72*B := coreCount_formula _
    change 46+3*coreCount (m-2)+tallFourthClock k (m-1) =
      72*(A-C)-11*(k+1)
    rw [E₁]
    omega

private theorem fourth_sizing (p q : TallCutEntry) (H : p.nextFourth=some q) :
    q.rails.length+1=p.rails.length ∧
    q.time=p.time+46+3*coreCount (p.rails.length-1) := by
  unfold TallCutEntry.nextFourth at H
  by_cases C : p.checkFourth=true
  · rw [ite_eq_left C] at H
    cases E : clockSweep 12 p.rails with
    | nil => simp [E] at H
    | cons c S =>
      rw [E] at H
      cases H
      have L := clockSweep_length 12 p.rails
      rw [E] at L
      exact ⟨L,rfl⟩
  · rw [ite_eq_right C] at H
    cases H

theorem h452TallFourthRunClock (k : Nat) (p q : TallCutEntry)
    (H : h452TallFourthRun k p=some q) :
    q.rails.length+k=p.rails.length ∧
    q.time=p.time+tallFourthClock k (p.rails.length+1) := by
  induction k generalizing p with
  | zero =>
    have E := Option.some.inj H
    subst q
    simp [tallFourthClock]
  | succ k ih =>
    cases E : p.nextFourth with
    | none => simp [h452TallFourthRun,E] at H
    | some r =>
      have B := fourth_sizing p r E
      simp [h452TallFourthRun,E] at H
      have I := ih r H
      constructor
      · omega
      · rw [I.2,B.2]
        change p.time+46+3*coreCount (p.rails.length-1)+tallFourthClock k (r.rails.length+1) =
          p.time+(46+3*coreCount ((p.rails.length+1)-2)+tallFourthClock k ((p.rails.length+1)-1))
        rw [show (p.rails.length+1)-2=p.rails.length-1 by omega,
          show (p.rails.length+1)-1=r.rails.length+1 by omega]
        omega

/-- Formula for the clock of any finite successful machine checker result. -/
theorem h452TallFourthCheckedClock (k : Nat) (p q : TallCutEntry)
    (H : h452TallFourthRun k p=some q) :
    q.time=p.time+(72*(4^p.rails.length-4^(p.rails.length-k))-11*k) := by
  obtain ⟨L,C⟩ := h452TallFourthRunClock k p q H
  rw [C,h452TallFourthClockFormula k (p.rails.length+1) (by omega)]
  simp only [Nat.add_sub_cancel]
  rw [show p.rails.length+1-k-1=p.rails.length-k by omega]

private theorem tallSweepDrop (n k : Nat) (rs : List Nat) :
    (clockSweep k rs).drop n = clockSweep (4^n*k) (rs.drop n) := by
  induction n generalizing k rs with
  | zero => simp
  | succ n ih =>
    cases rs with
    | nil => rfl
    | cons h t =>
      cases t with
      | nil => simp [clockSweep]
      | cons c R =>
        simpa [clockSweep,Nat.pow_succ,Nat.mul_assoc] using ih (4*k) (c::R)

private theorem fourth_right (p q : TallCutEntry) (H : p.nextFourth=some q) :
    q.head::q.rails = clockSweep 12 p.rails := by
  unfold TallCutEntry.nextFourth at H
  by_cases C : p.checkFourth=true
  · rw [ite_eq_left C] at H
    cases E : clockSweep 12 p.rails with
    | nil => simp [E] at H
    | cons c S =>
      rw [E] at H
      cases H
      rfl
  · rw [ite_eq_right C] at H
    cases H

private theorem tallSweepZero (rs : List Nat) : clockSweep 0 rs=rs := by
  induction rs with
  | nil => rfl
  | cons h T ih =>
    cases T with
    | nil => rfl
    | cons c R => simpa [clockSweep] using congrArg (List.cons h) ih

/-- Exact right result of a successful run. Each surviving nonfinal
width is debited by the geometric amount at its remaining depth;
the final word receives that same amount. The theorem does not
assume that checks pay for an unchecked input. -/
theorem h452TallFourthCheckedRight (k : Nat) (p q : TallCutEntry)
    (H : h452TallFourthRun k p=some q) :
    q.head::q.rails = clockSweep (4^(k+1)-4) ((p.head::p.rails).drop k) := by
  induction k generalizing p with
  | zero =>
    have E := Option.some.inj H
    subst q
    simpa using (tallSweepZero (p.head::p.rails)).symm
  | succ k ih =>
    cases E : p.nextFourth with
    | none => simp [h452TallFourthRun,E] at H
    | some r =>
      simp [h452TallFourthRun,E] at H
      rw [ih r H,fourth_right p r E,tallSweepDrop,clockSweep_add]
      simp only [List.drop_succ_cons]
      have P4 : 4^(k+1)=4^k*4 := by rw [Nat.pow_succ]
      have P16 : 4^(k+1+1)=4^k*16 := by rw [Nat.pow_succ,P4]; omega
      have P1 : 1≤4^k := Nat.one_le_pow _ _ (by decide)
      rw [show 4^k*12+(4^(k+1)-4)=4^(k+1+1)-4 by rw [P4,P16]; omega]

#print axioms h452TallFourthCheckedRight
#print axioms h452TallFourthClockFormula
#print axioms h452TallFourthCheckedClock
end BB6.H452
