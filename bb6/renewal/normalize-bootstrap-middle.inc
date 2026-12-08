section
set_option exponentiation.threshold 4096 in
/-- In the narrow second-cut geometry the old penultimate rail is
exactly one above four times the cut scale. Descent pays away the scale
term and leaves a fixed width, independently of high repeated threes. -/
theorem h452NormalizeBootstrapMiddleOfDeficit (j q : Nat) :
    let D : Nat := 4^(j+367)
    let C : Nat := 76250534*4^353
    let w := D-(C-2)-1
    clockSweep (4*(w-1)) [4*D+1,q] =
      [1220008544*4^352+1,q+16*(D-C)] := by
  let D : Nat := 4^(j+367)
  let C : Nat := 76250534*4^353
  have K : C≤D := Nat.le_trans (by decide : C≤4^367)
    (Nat.pow_le_pow_right (by decide : 0<4) (by omega))
  have J : 2≤C := by decide
  have V : D-(C-2)-1-1=D-C := by omega
  have M : 4*C=1220008544*4^352 := by decide
  change clockSweep (4*(D-(C-2)-1-1)) [4*D+1,q] =
      [1220008544*4^352+1,q+16*(D-C)]
  rw [V,←M]
  simp only [clockSweep,List.cons.injEq,and_true]
  constructor <;> omega
#print axioms h452NormalizeBootstrapMiddleOfDeficit
end
