import H452TripleMarkedTransport
namespace BB6.H452
/-- If the machine realizes exactly as many aligned tall debits as
this rail can pay, the rail drops a high base-four digit. This
arithmetic statement does not assert that every machine phase does so. -/
theorem h452MarkedDigitDispatch (x d : Nat) :
    let u := 4^d
    let m := (x/(4*u))/4
    (x-4*m*(4*u))/u = (x/u)%16 := by
  dsimp only
  rw [Nat.div_div_eq_div_mul]
  have A : 4*4^d*4=16*4^d := by
    calc
      _ = (4*4)*4^d := by ac_rfl
      _ = _ := rfl
  rw [A]
  have B : 4*(x/(16*4^d))*(4*4^d)=(16*4^d)*(x/(16*4^d)) := by
    calc
      _ = ((4*4)*4^d)*(x/(16*4^d)) := by ac_rfl
      _ = _ := rfl
  rw [B,←Nat.mod_eq_sub_mul_div,Nat.mod_mul_left_div_self]

#print axioms h452MarkedDigitDispatch
end BB6.H452
