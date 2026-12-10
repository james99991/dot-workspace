import H452ReserveBank
namespace BB6.H452
/-- Fixed paid sweeps preserve the parity-and-quotient relation at
unchanged bank alignment. The result covers the terminal credit too. -/
theorem h452ClockSweepByQuotients {u : Nat} {X Y : List Nat}
    (T : SameStoredReserve u X Y) (U : 0<u) (g : Nat)
    (E : (g*u)%2=0) (B : ClockBudget (g*u) X) :
    SameStoredReserve u (clockSweep (g*u) X) (clockSweep (g*u) Y) := by
  induction T generalizing g with
  | nil => exact .nil
  | @cons x y u X Y Par Q T ih =>
    have C := (h452ClockBudgetByQuotients (.cons Par Q T) U g).mp B
    cases T with
    | nil =>
      change SameStoredReserve u [x+g*u] [y+g*u]
      have BX : x%2=1 := B
      have BY : y%2=1 := C
      refine .cons ?_ ?_ .nil
      · simp only [Nat.add_mod,E,Nat.add_zero,Nat.mod_mod,Par]
      · rw [show x+g*u-1=(x-1)+g*u by omega,
            show y+g*u-1=(y-1)+g*u by omega,
            Nat.add_mul_div_right _ _ U,Nat.add_mul_div_right _ _ U,Q]
    | @cons xx yy _ XX YY PP QQ TT =>
      have BX : x%2=1 ∧ g*u+1≤x ∧ ClockBudget (4*(g*u)) (xx::XX) := B
      have BY : y%2=1 ∧ g*u+1≤y ∧ ClockBudget (4*(g*u)) (yy::YY) := C
      have K : 4*(g*u)=g*(4*u) := by ac_rfl
      have EV : (g*(4*u))%2=0 := by rw [←K]; omega
      change SameStoredReserve u ((x-g*u)::clockSweep (4*(g*u)) (xx::XX))
        ((y-g*u)::clockSweep (4*(g*u)) (yy::YY))
      rw [K]
      refine .cons ?_ ?_ (ih (by omega) g EV (K ▸ BX.2.2))
      · have X := BX.2.1
        have Y := BY.2.1
        omega
      · rw [Nat.sub_right_comm x (g*u) 1,Nat.sub_right_comm y (g*u) 1,
            Nat.mul_comm g u,Nat.sub_mul_div,Nat.sub_mul_div,Q]
#print axioms h452ClockSweepByQuotients
end BB6.H452
