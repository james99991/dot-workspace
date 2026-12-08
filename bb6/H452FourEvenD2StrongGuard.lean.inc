
/-- An inherited width's scale is fixed and its width decreases with age;
    its last pre-return guard pays for every earlier return in a block. -/
theorem dTwoAgedGuardFromEndpoint (D w debit t last : Nat)
    (ht : t ≤ last) (h : 19*D+8 ≤ 4*(w-last*debit)) :
    19*D+8 ≤ 4*(w-t*debit) := by
  have hm := Nat.mul_le_mul_right debit ht
  have hw : w-last*debit ≤ w-t*debit := Nat.sub_le_sub_left hm w
  exact Nat.le_trans h (Nat.mul_le_mul_left 4 hw)

/-- A retired on-line head falls outside the f=28 word guard one age
    before it is unable to pay the whole ordinary debit plus final W2. -/
theorem dTwoStrongGuardFirstThin (D : Nat) (hD : 12200080 < D) (he : D%4=0) :
    (∀ a, a ≤ 277 → 19*D+8 ≤ 4*agedHeadWidth D a) ∧
    4*agedHeadWidth D 278 < 19*D+8 ∧
    7*D/2+2 ≤ agedHeadWidth D 278 := by
  have h277 : 19*D+8 ≤ 4*agedHeadWidth D 277 := by unfold agedHeadWidth; omega
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    exact dTwoAgedGuardFromEndpoint D _ _ a 277 ha h277
  · unfold agedHeadWidth
    omega
  · unfold agedHeadWidth
    omega

/-- Recharge's head inequality tests whether the actual predicted
    retired width still leaves room for a W2. The natural subtraction
    does not create false positives. -/
theorem dTwoRechargeGuardIff (N w : Nat) :
    N/4+(1039*N/8-775823)/3 ≤ w ↔
      2 ≤ w+2-N/4-(1039*N/8-775823)/3 := by omega

/-- The non-head f=28 stack representation imposes this threshold
and even parity. The final W2 is not part of this representation. -/
theorem dTwoStrongGuardIffSlack (D w : Nat) (hD : D % 16 = 0)
    (hw : w % 2 = 0) :
    19*D+8 ≤ 4*w ↔ ∃ x : Nat, w = 19*D/4+2+2*x := by
  constructor
  · intro h
    exact ⟨(w-(19*D/4+2))/2, by omega⟩
  · rintro ⟨x, h⟩
    omega

/-- After the initial donor, a newly minted ordinary head always
satisfies the recharge guard. This proves only the head condition. -/
theorem dTwoFreshHeadPaysRecharge (N : Nat) :
    2 ≤ 2303*N/8+4824759+2-N/4-(1039*N/8-775823)/3 := by
  apply (dTwoRechargeGuardIff N (2303*N/8+4824759)).mp
  omega

#print axioms dTwoStrongGuardIffSlack
#print axioms dTwoFreshHeadPaysRecharge
#print axioms dTwoStrongGuardFirstThin
#print axioms dTwoRechargeGuardIff
