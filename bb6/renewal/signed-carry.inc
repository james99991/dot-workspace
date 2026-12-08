/-- Exact usable-credit transport, including negative whole-quarter
offsets. The width identity and the two carry bounds are hypotheses;
this is not a transition theorem for any particular tape family. -/
theorem dTwoUsableQuartersAffineCarry (a b j k gain charge loss carry : Nat)
    (H : b-2+charge*4^j+loss=k*(a-2)+gain*4^j)
    (L : carry*4^j+loss≤k*((a-2)%4^j))
    (U : k*((a-2)%4^j)<(carry+1)*4^j+loss) :
    dTwoUsableQuarters j b+charge=k*dTwoUsableQuarters j a+gain+carry := by
  let D : Nat := 4^j
  let p := dTwoUsableQuarters j a
  let e := (a-2)%D
  have P : 0<D := Nat.pow_pos (by decide)
  have decomposition : e+p*D=a-2 := by
    dsimp [e,p,dTwoUsableQuarters,D]
    exact Nat.mod_add_div' _ _
  change b-2+charge*D+loss=k*(a-2)+gain*D at H
  change carry*D+loss≤k*e at L
  change k*e<(carry+1)*D+loss at U
  rw [←decomposition,Nat.mul_add,←Nat.mul_assoc] at H
  rw [Nat.add_mul,Nat.one_mul] at U
  let rem := k*e-loss-carry*D
  have small : rem<D := by
    dsimp [rem]
    omega
  have shifted : b-2+charge*D=rem+(k*p+gain+carry)*D := by
    dsimp [rem]
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have Q := congrArg (· / D) shifted
  rw [Nat.add_mul_div_right _ _ P,Nat.add_mul_div_right _ _ P,
    Nat.div_eq_of_lt small,Nat.zero_add] at Q
  exact Q

/-- Eliminate an intermediate usable-credit coordinate after two
affine transports and a known sequence of whole-quarter debits. -/
theorem dTwoTwoRenewalGainComposition (p q r gain : Nat)
    (first : q+3576=4*p+gain)
    (second : r+56051=16*q+32*gain) :
    r+113267=64*p+48*gain := by omega

#print axioms dTwoUsableQuartersAffineCarry
#print axioms dTwoTwoRenewalGainComposition
