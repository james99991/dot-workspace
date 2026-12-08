import PreDonorStrip
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

def h452StripControl0 : Nat := 114375801*4^353-3
def h452StripControl1 : Nat := 152501068*4^351+1391619
def h452StripControl5 : Nat := 152501068*4^347-15

theorem h452StripFixedControlBills :
    4^365≤h452StripControl0+2 ∧
    4^364≤h452StripControl1+2 ∧
    4^360≤h452StripControl5+2 ∧
    228751602*4^353-3=2*h452StripControl0+3 := by decide +kernel

/-- Arithmetic implied by the measured source positions. The
hypotheses refer to the unspent radii at the zero corridor; this
is not itself a reachability statement. -/
theorem h452StripControlOneOfZeroEnd (u : Nat)
    (U : u=610004272*4^351+2783241) :
    let k := 2*4^351-2
    let v := u-k-1220008536*4^350
    (v-3)/2 = h452StripControl1+1 := by
  rw [U]
  decide +kernel

theorem h452StripControlFiveOfZeroEnd (w : Nat)
    (W : w=610004272*4^347-25) :
    let v := 2*((w-5)/2)+3-(2*4^347-2)-1220008536*4^346
    (v-3)/2 = h452StripControl5+1 := by
  rw [W]
  decide +kernel

theorem h452PreDonorPays366 (j p : Nat)
    (P : 2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6) :
    ClockBudget (postPeelO2Reserve 366) [2*p+1,9] := by
  have B : 4^366≤(4:Nat)^(j+367) :=
    Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega)
  have E := postPeelO2ReserveClosed 366
  change (2*p+1)%2=1 ∧ postPeelO2Reserve 366+1≤2*p+1 ∧ 9%2=1
  exact ⟨by omega,by omega,by decide⟩

#print axioms h452StripFixedControlBills
#print axioms h452StripControlOneOfZeroEnd
#print axioms h452StripControlFiveOfZeroEnd
#print axioms h452PreDonorPays366
end BB6.H452
