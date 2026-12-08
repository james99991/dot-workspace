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
/-- If a suffix position is never regenerated, positive cumulative
debits at that position are bounded by its original reserve. -/
theorem dTwoSuffixSpentBound {q l j w : Nat} {xs ys : List Nat}
    (H : DTwoSuffixSpent q l xs ys) (J : 1≤j) (K : j≤l)
    (X : xs.reverse[j]?=some w) :
    q≤4*w/4^(j+1) := by
  obtain ⟨a,b,A,_,E⟩ := H j J K
  have C : w=a := Option.some.inj (X.symm.trans A)
  rw [←C] at E
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).2
  omega

/-- An infinite schedule of donor returns cannot keep charging a
fixed right coordinate forever. Either some transfer is not of the
assumed debit form, or that coordinate is replaced, or the schedule
fails. This lemma makes no assumption about growth of the prefix. -/
theorem dTwoFiniteInheritedReserve (packets : Nat → List Nat)
    (q j w : Nat) (Q : 1≤q) (J : 1≤j)
    (X : (packets 0).reverse[j]?=some w) :
    ∃ k, k≤4*w/4^(j+1) ∧
      ¬DTwoSuffixSpent q j (packets k) (packets (k+1)) := by
  classical
  apply Classical.byContradiction
  intro Abs
  let m := 4*w/4^(j+1)
  have H (k : Nat) (K : k≤m) :
      DTwoSuffixSpent q j (packets k) (packets (k+1)) := by
    apply Classical.byContradiction
    intro missing
    exact Abs ⟨k,K,missing⟩
  have I : ∀ k, k≤m+1 → DTwoSuffixSpent (k*q) j (packets 0) (packets k) := by
    intro k
    induction k with
    | zero =>
      intro _ i lo hi
      obtain ⟨a,_,E,_,_⟩ := H 0 (Nat.zero_le m) i lo hi
      exact ⟨a,a,E,E,by simp⟩
    | succ k ih =>
      intro K
      have L : k≤m := by omega
      have A := dTwoSuffixSpentComp (ih (Nat.le_succ_of_le L)) (H k L)
      simpa only [Nat.min_self,Nat.succ_mul] using A
  have B := dTwoSuffixSpentBound (I (m+1) (Nat.le_refl _)) J (Nat.le_refl _) X
  have C : (m+1)*1≤(m+1)*q := Nat.mul_le_mul_left _ Q
  change (m+1)*q≤m at B
  omega

#print axioms dTwoSuffixSpentBound
#print axioms dTwoFiniteInheritedReserve

/-- The budget bound sharpened to whole repetitions of a fixed
positive debit. The first coordinate regeneration or change in
debit must occur by this index if the same-width suffix persists. -/
theorem dTwoRepeatedDebitDeadline (packets : Nat → List Nat)
    (q j w : Nat) (Q : 0<q) (J : 1≤j)
    (X : (packets 0).reverse[j]?=some w) :
    ∃ k, k≤(4*w/4^(j+1))/q ∧
      ¬DTwoSuffixSpent q j (packets k) (packets (k+1)) := by
  classical
  apply Classical.byContradiction
  intro Abs
  let m := (4*w/4^(j+1))/q
  have H (k : Nat) (K : k≤m) :
      DTwoSuffixSpent q j (packets k) (packets (k+1)) := by
    apply Classical.byContradiction
    intro missing
    exact Abs ⟨k,K,missing⟩
  have I : ∀ k, k≤m+1 → DTwoSuffixSpent (k*q) j (packets 0) (packets k) := by
    intro k
    induction k with
    | zero =>
      intro _
      intro i lo hi
      obtain ⟨a,_,E,_,_⟩ := H 0 (Nat.zero_le m) i lo hi
      exact ⟨a,a,E,E,by simp⟩
    | succ k ih =>
      intro K
      have L : k≤m := by omega
      have A := dTwoSuffixSpentComp (ih (Nat.le_succ_of_le L)) (H k L)
      simpa only [Nat.min_self,Nat.succ_mul] using A
  have B := dTwoSuffixSpentBound (I (m+1) (Nat.le_refl _)) J (Nat.le_refl _) X
  have C : m+1 ≤ m := (Nat.le_div_iff_mul_le Q).2 B
  omega

#print axioms dTwoRepeatedDebitDeadline

/-- The measured initial reserve and cumulative inherited debit
give an exact post-debit guard test, regardless of prefix length. -/
theorem dTwoDebitGuardFailure {q len j w v g : Nat} {xs ys : List Nat}
    (H : DTwoSuffixSpent q len xs ys) (J : 1≤j) (K : j≤len)
    (X : xs.reverse[j]?=some w) (Y : ys.reverse[j]?=some v) :
    v<g ↔ 4*w<q*4^(j+1)+4*g := by
  obtain ⟨a,b,A,B,E⟩ := H j J K
  have E1 : a=w := Option.some.inj (A.symm.trans X)
  have E2 : b=v := Option.some.inj (B.symm.trans Y)
  rw [E1,E2] at E
  omega

#print axioms dTwoDebitGuardFailure

/-- Conditional deadline in the observed nine-return schedule.
After four full repeats, the first three exceptional returns of a
fifth, and thirty more ordinary returns, the charged coordinate
cannot meet the next ordinary guard. No reachability is assumed. -/
theorem dTwoFifthRepeatGuardFailure {w v : Nat} {xs ys : List Nat}
    (H : DTwoSuffixSpent (4*8476+4895+30*14) 1146 xs ys)
    (X : xs.reverse[1146]?=some w) (Y : ys.reverse[1146]?=some v)
    (C : 4*w/4^(1146+1)=39229) :
    v<14*4^1146+2 := by
  apply (dTwoDebitGuardFailure H (by decide) (by decide) X Y).2
  have P : 0 < (4:Nat)^(1146+1) := Nat.pow_pos (by decide)
  have U : 4*w < 39230*4^(1146+1) :=
    (Nat.div_lt_iff_lt_mul P).1 (by rw [C]; decide)
  have E : 4*(14*4^1146+2)=14*4^(1146+1)+8 := by
    rw [Nat.pow_succ]
    omega
  rw [E]
  omega

#print axioms dTwoFifthRepeatGuardFailure
