import H452OrdinaryRetainedSpend

namespace BB6.H452

/-- At every retained depth, separate the shrinking budget from its
unchanged remainder. This is exact for every checked debit ledger,
not a rounded approximation inferred from a long run. -/
theorem h452DebitQuotient (q len d a b : Nat) (L R : List Nat)
    (Lo : 1≤d) (Hi : d≤len)
    (A : L.reverse[d]?=some a) (B : R.reverse[d]?=some b)
    (Spend : DTwoSuffixSpent q len L R) :
    a / 4^d = b / 4^d + q ∧ a % 4^d = b % 4^d := by
  obtain ⟨x,y,X,Y,H⟩ := Spend d Lo Hi
  have E := Option.some.inj (X.symm.trans A)
  have F := Option.some.inj (Y.symm.trans B)
  subst x
  subst y
  rw [Nat.pow_succ, show q*(4^d*4)=4*(4^d*q) by ac_rfl] at H
  have K : a=b+4^d*q := by omega
  rw [K,Nat.add_mul_div_left b q (Nat.pow_pos (by decide)),Nat.add_mul_mod_self_left]
  exact ⟨rfl,rfl⟩

/-- Preserve two physical units when testing whether a future debit
is paid. The extra lower bound matters for widths already below two,
because subtraction on Nat saturates. -/
theorem h452DebitGuardQuotient (d w q : Nat) :
    q*4^d+2≤w ↔ 2≤w ∧ q≤(w-2)/4^d := by
  have P : 0 < (4:Nat)^d := Nat.pow_pos (by decide)
  rw [Nat.le_div_iff_mul_le P]
  omega

/-- The guarded reserve above the two-unit floor falls by the same
integer debit whenever the output has not exhausted that floor. -/
theorem h452FloorReserveDrop (d a b q : Nat) (Pay : a=b+4^d*q) (Live : 2≤b) :
    (a-2)/4^d = (b-2)/4^d + q ∧ (a-2)%4^d = (b-2)%4^d := by
  have K : a-2=(b-2)+4^d*q := by omega
  rw [K,Nat.add_mul_div_left (b-2) q (Nat.pow_pos (by decide)),Nat.add_mul_mod_self_left]
  exact ⟨rfl,rfl⟩

#print axioms h452DebitQuotient
#print axioms h452DebitGuardQuotient
#print axioms h452FloorReserveDrop
end BB6.H452
