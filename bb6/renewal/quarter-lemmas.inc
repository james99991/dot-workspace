/-- Count the admissible quarter debits without discarding the W2
floor or rounding differently after a transport. -/
def dTwoUsableQuarters (j w : Nat) : Nat := (w-2)/4^j

theorem dTwoUsableQuarters_iff (j w q : Nat) (hw : 2≤w) :
    q≤dTwoUsableQuarters j w ↔ q*4^j+2≤w := by
  unfold dTwoUsableQuarters
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<(4:Nat)))]
  omega

/-- After an exact translation, the fractional remainder stays put,
so the available budget decreases by exactly the whole quarter cost. -/
theorem dTwoUsableQuarters_spent {w v j q : Nat} (hv : 2≤v)
    (e : w=v+q*4^j) :
    dTwoUsableQuarters j w=dTwoUsableQuarters j v+q ∧
    (w-2)%4^j=(v-2)%4^j := by
  have E : w-2=v-2+q*4^j := by omega
  unfold dTwoUsableQuarters
  rw [E,Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0<(4:Nat))),
    Nat.add_mul_mod_self_right]
  exact ⟨rfl,rfl⟩

/-- At the projected old-reserve boundary, the affected coordinate
can still meet the stronger guard after 29 payments, but fails even
the weaker guard after the 30th. Both conclusions are conditional
on the stipulated transports, not on their blank-tape reachability. -/
theorem dTwoFifthRepeatBothThresholds {w v29 v30 : Nat} {xs ys zs : List Nat}
    (H29 : DTwoSuffixSpent (4*8476+4895+29*14) 1146 xs ys)
    (H30 : DTwoSuffixSpent (4*8476+4895+30*14) 1146 xs zs)
    (X : xs.reverse[1146]?=some w)
    (Y : ys.reverse[1146]?=some v29) (Z : zs.reverse[1146]?=some v30)
    (C : 4*w/4^(1146+1)=39229) :
    19*4^1146+2≤v29 ∧ v30<14*4^1146+2 := by
  refine ⟨?_,dTwoFifthRepeatGuardFailure H30 X Z C⟩
  have P : 0<(4:Nat)^1146 := Nat.pow_pos (by decide)
  have PP : 0<(4:Nat)^(1146+1) := Nat.pow_pos (by decide)
  have L : 39229*4^(1146+1)≤4*w :=
    (Nat.le_div_iff_mul_le PP).1 (by rw [C]; decide)
  have Q : 4*(19*4^1146+2)=19*4^(1146+1)+8 := by
    rw [Nat.pow_succ]
    omega
  apply Nat.le_of_not_gt
  intro D
  have D' := (dTwoDebitGuardFailure H29 (by decide) (by decide) X Y).1 D
  rw [Q,Nat.pow_succ] at D'
  rw [Nat.pow_succ] at L
  omega

#print axioms dTwoUsableQuarters_spent
#print axioms dTwoFifthRepeatBothThresholds
/-- If a marked band's exact transport multiplies its old width by
four and charges at most one quarter of residual loss, its usable
quarter count grows by at least the same affine law minus one.
This is a numerical consequence, not a proof of machine transport. -/
theorem dTwoRegrownQuartersLowerBound (j a b gain loss : Nat)
    (ha : 2≤a) (hb : 2≤b) (hg : 1≤gain)
    (hL : loss≤4^j) (H : b+loss=4*a+gain*4^j) :
    4*dTwoUsableQuarters j a+gain-1≤dTwoUsableQuarters j b := by
  let D : Nat := 4^j
  let p := dTwoUsableQuarters j a
  have E : 0<D := Nat.pow_pos (by decide)
  have pay : p*D+2≤a :=
    (dTwoUsableQuarters_iff j a p ha).1 (Nat.le_refl p)
  apply (dTwoUsableQuarters_iff j b (4*p+gain-1) hb).2
  change (4*p+gain-1)*D+2≤b
  have step : (4*p+gain-1)*D+D = 4*(p*D)+gain*D := by
    calc
      (4*p+gain-1)*D+D = ((4*p+gain-1)+1)*D := by rw [Nat.add_mul,Nat.one_mul]
      _ = 4*(p*D)+gain*D := by rw [show (4*p+gain-1)+1=4*p+gain by omega,Nat.add_mul,Nat.mul_assoc]
  change loss≤D at hL
  change b+loss=4*a+gain*D at H
  omega

#print axioms dTwoRegrownQuartersLowerBound
/-- For an exact affine packet update, the residue decides the carry
after the four-fold renewal. This lemma classifies the carry-one band
by two inequalities, without discretizing or approximating the tape. -/
theorem dTwoRegrownQuartersCarryOne (j a b gain loss : Nat)
    (H : b-2+loss=4*(a-2)+gain*4^j)
    (L : 4^j+loss≤4*((a-2)%4^j))
    (U : 4*((a-2)%4^j)<2*4^j+loss) :
    dTwoUsableQuarters j b=4*dTwoUsableQuarters j a+gain+1 := by
  let D : Nat := 4^j
  let p := dTwoUsableQuarters j a
  let e := (a-2)%D
  have P : 0<D := Nat.pow_pos (by decide)
  have decomposition : e+p*D=a-2 := by
    dsimp [e,p,dTwoUsableQuarters,D]
    exact Nat.mod_add_div' _ _
  have split : (4*p+gain+1)*D = 4*(p*D)+gain*D+D := by
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
  have target : b-2=(4*e-loss-D)+(4*p+gain+1)*D := by
    change b-2+loss=4*(a-2)+gain*D at H
    change D+loss≤4*e at L
    rw [split]
    omega
  have small : 4*e-loss-D < D := by
    change 4*e<2*D+loss at U
    omega
  change (b-2)/D=4*p+gain+1
  rw [target,Nat.add_mul_div_right _ _ P,Nat.div_eq_of_lt small,Nat.zero_add]

#print axioms dTwoRegrownQuartersCarryOne
