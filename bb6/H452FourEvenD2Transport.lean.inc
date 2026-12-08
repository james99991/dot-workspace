/-- For D2 packets with scale tied to word count, an inherited
word's scale is determined by its distance from the right edge,
even across a shrinking return. Index zero is the left head. -/
theorem dTwoDebitFromRight (h i : Nat) (H : i≤h) :
    4^(h+1)/4^(i+1)=4^(h-i) := by
  have E : h+1=(h-i)+(i+1) := by omega
  calc
    4^(h+1)/4^(i+1) = 4^((h-i)+(i+1))/4^(i+1) :=
      congrArg (fun k : Nat => 4^k/4^(i+1)) E
    _ = 4^(h-i) := by
      rw [Nat.pow_add]
      exact Nat.mul_div_cancel _ (Nat.pow_pos (by decide))

/-- The suffix relation omits the final W2 at right-index zero.
Costs use quarter-units of the coordinate debit. This expresses
what a return must prove; it is not asserted for all returns. -/
def DTwoSuffixSpent (quarters len : Nat) (before after : List Nat) : Prop :=
  ∀ j, 1≤j → j≤len → ∃ a b,
   before.reverse[j]?=some a ∧ after.reverse[j]?=some b ∧
   4*a=4*b+quarters*4^(j+1)

/-- Over the shared inherited suffix, successive checked
transports add their debits whether or not either prefix grows. -/
theorem dTwoSuffixSpentComp {a b k l : Nat} {xs ys zs : List Nat}
    (H : DTwoSuffixSpent a k xs ys) (J : DTwoSuffixSpent b l ys zs) :
    DTwoSuffixSpent (a+b) (min k l) xs zs := by
  intro i I M
  obtain ⟨x,y,X,Y,E⟩ := H i I (Nat.le_trans M (Nat.min_le_left _ _))
  obtain ⟨y',z,Y',Z,F⟩ := J i I (Nat.le_trans M (Nat.min_le_right _ _))
  have C : y=y' := Option.some.inj (Y.symm.trans Y')
  rw [←C] at F
  refine ⟨x,z,X,Z,?_⟩
  rw [Nat.add_mul]
  omega

#print axioms dTwoDebitFromRight
#print axioms dTwoSuffixSpentComp
