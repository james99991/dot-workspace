import Init.Omega
namespace BB6.H452

/-- A fixed rail prices all marked payloads below one exact ceiling.
The caller supplies the residual floor and the appropriate powers. -/
theorem h452DigitRailEnvelope (x w residual charge place : Nat)
    (W : residual≤w) (C : 0<charge) (P : 0<place) :
    residual + charge*(x/place) ≤ w ↔
      x < ((w-residual)/charge+1)*place := by
  have E : residual + charge*(x/place) ≤ w ↔ (x/place)*charge ≤ w-residual := by
    rw [Nat.mul_comm charge]
    omega
  rw [E,←Nat.le_div_iff_mul_le C,←Nat.div_lt_iff_lt_mul P]
  omega

/-- If the marked rail is itself retained, it pays its own chosen
prefix by construction: the remainder is its surviving payload. -/
theorem h452DigitMarkSelfPays (x place : Nat) :
    x + 1 - place*(x/place) = x%place + 1 := by
  rw [Nat.mod_eq_sub_mul_div]
  have F : place*(x/place) ≤ x := Nat.mul_div_le x place
  omega

#print axioms h452DigitRailEnvelope
#print axioms h452DigitMarkSelfPays
end BB6.H452
