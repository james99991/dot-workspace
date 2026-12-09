import H452TallMixedScaledGuard

namespace BB6.H452

def h452RailCapacity (w : Nat) : Nat := (w-1)/4

/-- All competing nonfinal capacities expressed with one denominator.
The final rail has no lower floor and is absent from the scores. -/
def h452RailScores : List Nat → List Nat
  | [] => []
  | [_] => []
  | w::v::R => h452RailCapacity w * 4^R.length :: h452RailScores (v::R)

private theorem mixedCapacity (w A : Nat) (O : w%2=1) :
    4*A+1≤w ↔ A≤h452RailCapacity w := by
  unfold h452RailCapacity
  rw [Nat.le_div_iff_mul_le (by decide : 0<4),Nat.mul_comm A 4]
  omega

private theorem scoreHeadIff (w A e : Nat) (O : w%2=1) :
    4*A+1≤w ↔ A*4^e ≤ h452RailCapacity w*4^e := by
  have P : 0 < (4:Nat)^e := Nat.pow_pos (by decide)
  rw [mixedCapacity w A O]
  exact ⟨fun H => Nat.mul_le_mul_right _ H,
    fun H => Nat.le_of_mul_le_mul_right H P⟩

/-- A single common-denominator comparison checks exactly the same
nonfinal floors as the recursive right-tape budget predicate. -/
theorem h452TallWeightedBudget (rs : List Nat) (A : Nat) (NE : rs≠[]) :
    ClockBudget (4*A) rs ↔ (∀ w ∈ rs, w%2=1) ∧
      ∀ score ∈ h452RailScores rs, A*4^(rs.length-2)≤score := by
  induction rs generalizing A with
  | nil => exact False.elim (NE rfl)
  | cons w T ih =>
    cases T with
    | nil => simp [ClockBudget,h452RailScores]
    | cons v ts =>
      have I := ih (4*A) (by simp)
      rw [ClockBudget,←Nat.mul_assoc 4 4 A]
      rw [show 4*4*A=4*(4*A) by ac_rfl,I]
      simp only [h452RailScores,List.length_cons,show ts.length+1+1-2=ts.length by omega,
        List.mem_cons,forall_eq_or_imp]
      constructor
      · rintro ⟨O,P,Ws,S⟩
        refine ⟨⟨O,Ws⟩,(scoreHeadIff w A ts.length O).mp P,?_⟩
        intro z Z
        apply Nat.le_trans ?_ (S z Z)
        cases ts with
        | nil =>
          simp
          omega
        | cons u R =>
          change A*4^(R.length+1)≤4*A*4^R.length
          rw [Nat.pow_succ]
          exact Nat.le_of_eq (by ac_rfl)
      · rintro ⟨⟨O,Ws⟩,P,S⟩
        refine ⟨O,(scoreHeadIff w A ts.length O).mpr P,Ws,?_⟩
        intro z Z
        cases ts with
        | nil => simp [h452RailScores] at Z
        | cons u R =>
          have H := S z Z
          change A*4^(R.length+1)≤z at H
          rw [Nat.pow_succ,show A*(4^R.length*4)=4*A*4^R.length by ac_rfl] at H
          exact H

private theorem minFoldIff (xs : List Nat) (upper t : Nat) :
    t≤xs.foldr min upper ↔ t≤upper ∧ ∀ x∈xs, t≤x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons,Nat.le_min,ih,List.mem_cons,forall_eq_or_imp]
    simp only [and_left_comm]

/-- At a live head with a prepaid sweep, the maximum affordable child
digit is a single weighted minimum over the competing suffix rails.
The dummy score only caps the answer at digit 3. -/
theorem h452TallMixedDigitMinimum (p : TallCutEntry) (h c A d : Nat) (R : List Nat)
    (D : d<4)
    (S : p.head::p.rails=clockSweep (4*A) (h::c::R))
    (B : ClockBudget (4*A) (h::c::R))
    (Live : A+1≤h452RailCapacity h) :
    let scale := 4^((c::R).length-2)
    let cut := (h452RailScores (c::R)).foldr min ((4*A+3)*scale)
    (∃ q,p.nextAnyDigit d=some q) ↔ d≤cut/scale-4*A := by
  dsimp only
  let scale : Nat := 4^((c::R).length-2)
  let ceiling : Nat := (4*A+3)*scale
  let cut : Nat := (h452RailScores (c::R)).foldr min ceiling
  change _ ↔ d≤cut/scale-4*A
  have P : 0<scale := Nat.pow_pos (by decide)
  have T : ClockBudget (4*(4*A)) (c::R) := B.2.2
  obtain ⟨Odd,Tail⟩ := (h452TallWeightedBudget (c::R) (4*A) (by simp)).mp T
  have C : 4*A≤cut/scale := by
    rw [Nat.le_div_iff_mul_le P,minFoldIff]
    exact ⟨Nat.mul_le_mul_right _ (by omega),Tail⟩
  rw [h452TallMixedScaledGuard p h c A d R D S B,
      h452TallWeightedBudget (c::R) (4*A+d) (by simp)]
  constructor
  · rintro ⟨_,_,G⟩
    have H : 4*A+d≤cut/scale := by
      rw [Nat.le_div_iff_mul_le P,minFoldIff]
      exact ⟨Nat.mul_le_mul_right _ (by omega),G⟩
    omega
  · intro H
    have Q : 4*A+d≤cut/scale := by omega
    rw [Nat.le_div_iff_mul_le P,minFoldIff] at Q
    exact ⟨Live,Odd,Q.2⟩

private theorem weightedDropBudget (i a : Nat) (rs : List Nat)
    (H : ClockBudget a rs) (Len : i<rs.length) :
    ClockBudget (4^i*a) (rs.drop i) := by
  induction i generalizing a rs with
  | zero => simpa
  | succ k ih =>
    cases rs with
    | nil => simp at Len
    | cons w T =>
      cases T with
      | nil => simp at Len
      | cons c R =>
        have P : k<(c::R).length := by simp at Len ⊢; omega
        simpa [List.drop_succ_cons,Nat.pow_succ,Nat.mul_assoc] using
          ih (4*a) (c::R) H.2.2 P

private theorem weightedSweepDrop (n a : Nat) (rs : List Nat) :
    (clockSweep a rs).drop n = clockSweep (4^n*a) (rs.drop n) := by
  induction n generalizing a rs with
  | zero => simp
  | succ n ih =>
    cases rs with
    | nil => rfl
    | cons w ts =>
      cases ts with
      | nil => simp [clockSweep]
      | cons c R =>
        simpa [clockSweep,Nat.pow_succ,Nat.mul_assoc] using ih (4*a) (c::R)

private theorem mixedDigitBound (p q : TallCutEntry) (d : Nat)
    (H : p.nextAnyDigit d=some q) : d<4 := by
  rcases d with _ | _ | _ | _ | d
  · decide
  · decide
  · decide
  · decide
  · simp [TallCutEntry.nextAnyDigit,TallCutEntry.nextCutDigit] at H

/-- Every checked mixed path leaves a right suffix for which its
closed address debit really was paid on the original widths. -/
theorem h452TallMixedPrepaid (ds : List Nat) (p q : TallCutEntry)
    (O : ClockBudget 0 (p.head::p.rails))
    (H : h452TallRunMixed ds p=some q) :
    ClockBudget (4*h452TallChildAddress ds) ((p.head::p.rails).drop ds.length) := by
  induction ds generalizing p with
  | nil =>
    simpa [h452TallChildAddress] using O
  | cons d ds ih =>
    cases E : p.nextAnyDigit d with
    | none => simp [h452TallRunMixed,E] at H
    | some r =>
      simp [h452TallRunMixed,E] at H
      have L := congrArg List.length (h452TallMixedDigitRight p r d E)
      rw [clockSweep_length] at L
      have B0 : ClockBudget 0 p.rails := by
        cases Z : p.rails with
        | nil => simp [Z] at L
        | cons c S =>
          change ClockBudget 0 (c::S)
          rw [Z] at O
          exact O.2.2
      have B := ((h452TallMixedDigitExists p d (mixedDigitBound _ _ _ E) B0).mp ⟨r,E⟩).2
      have R := h452TallMixedDigitRight p r d E
      have O' : ClockBudget 0 (r.head::r.rails) := by
        rw [R]
        exact clockBudgetSweep (4*d) 0 _ (by omega) (by simpa using B)
      have I := ih r O' H
      rw [R,weightedSweepDrop] at I
      have LN := (h452TallMixedClock ds r q H).1
      have B' := weightedDropBudget ds.length (4*d) p.rails B (by simp at L; omega)
      have Even : (4^ds.length*(4*d))%2=0 := by
        rw [show 4^ds.length*(4*d)=4*(4^ds.length*d) by ac_rfl]
        omega
      have J := (h452ClockBudgetSweepIffAdd _ _ _ Even B').mp I
      simp only [List.length_cons,List.drop_succ_cons,h452TallChildAddress,Nat.mul_add]
      rwa [show 4*(4^ds.length*d)=4^ds.length*(4*d) by ac_rfl]

/-- At every live nonfinal node actually reached by a successful
mixed-child prefix, the next child is bounded by the one weighted
minimum on the original suffix. -/
theorem h452TallMixedActualDigitMinimum
    (ds : List Nat) (p q : TallCutEntry) (h c d : Nat) (R : List Nat)
    (O : ClockBudget 0 (p.head::p.rails))
    (H : h452TallRunMixed ds p=some q)
    (Tail : (p.head::p.rails).drop ds.length=h::c::R)
    (D : d<4) (Live : h452TallChildAddress ds+1≤h452RailCapacity h) :
    let scale := 4^((c::R).length-2)
    let cut := (h452RailScores (c::R)).foldr min ((4*h452TallChildAddress ds+3)*scale)
    (∃ r,q.nextAnyDigit d=some r) ↔ d≤cut/scale-4*h452TallChildAddress ds := by
  have B := h452TallMixedPrepaid ds p q O H
  have S := h452TallMixedRight ds p q H
  rw [Tail] at B S
  exact h452TallMixedDigitMinimum q h c _ d R D S B Live

/-- Subtracting a genuinely prepaid multiple of four subtracts
exactly that many capacity units, independent of the width residue. -/
theorem h452RailCapacityDebit (w a : Nat) (B : 4*a+1≤w) :
    h452RailCapacity (w-4*a) = h452RailCapacity w-a := by
  unfold h452RailCapacity
  omega

/-- Two live competitors preserve both order and ties when their
local debits express the same spent amount in the common denominator. -/
theorem h452WeightedDebitOrder (u v a b s t total : Nat)
    (Hu : 4*a+1≤u) (Hv : 4*b+1≤v)
    (E0 : a*s=total) (E1 : b*t=total) :
    (h452RailCapacity (u-4*a)*s ≤ h452RailCapacity (v-4*b)*t ↔
      h452RailCapacity u*s ≤ h452RailCapacity v*t) ∧
    (h452RailCapacity (u-4*a)*s = h452RailCapacity (v-4*b)*t ↔
      h452RailCapacity u*s = h452RailCapacity v*t) := by
  have U : a≤h452RailCapacity u := by unfold h452RailCapacity; omega
  have V : b≤h452RailCapacity v := by unfold h452RailCapacity; omega
  have US := Nat.mul_le_mul_right s U
  have VS := Nat.mul_le_mul_right t V
  rw [h452RailCapacityDebit u a Hu,h452RailCapacityDebit v b Hv,
    Nat.sub_mul,Nat.sub_mul,E0,E1]
  constructor <;> (constructor <;> intro H <;> omega)

/-- The first head unable to cover a further four-unit payment is
exactly stored 1 or 3, not an arbitrary small width. -/
theorem h452RailUnpaidHeadWidth (w : Nat) (O : w%2=1) :
    w-4*h452RailCapacity w=1 ∨ w-4*h452RailCapacity w=3 := by
  unfold h452RailCapacity
  omega

#print axioms h452RailCapacityDebit
#print axioms h452WeightedDebitOrder
#print axioms h452RailUnpaidHeadWidth
#print axioms h452TallMixedPrepaid
#print axioms h452TallMixedActualDigitMinimum
#print axioms h452TallWeightedBudget
#print axioms h452TallMixedDigitMinimum
end BB6.H452
