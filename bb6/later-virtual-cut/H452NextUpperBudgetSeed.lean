import H452QuarterPhysical
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

/-- Through calibrated reset, second cut, strip and startup, the large
fixed cancelling terms leave exactly the old raw width above its
64-unit base, measured at the same depth. This only proves the
arithmetic pullback, not that those widths have been read in the later
machine frame. -/
theorem h452GapRetiredRailCredit (j i raw : Nat)
    (Q : 128*4^(j+17+i)-1≤raw) :
    let b := 64*4^(j+17+i)
    let c := 76250534*4^(i+4)
    let gross := raw-(b/2-c-2)
    let cut := gross-28*4^(j+17+i)
    let prec := cut-4*4^(j+17+i)
    let u := (prec-3)/2
    let va := 2*u+3-17179869184*4^i
    3074958752*4^(i+2)+1≤va-2340267520*4^i+16 := by
  intro b c gross cut prec u va
  let D := (4:Nat)^(j+17+i)
  have DA : D=4^(j+17)*4^i := by dsimp only [D]; rw [Nat.pow_add]
  have C : c=(19520136704:Nat)*4^i := by
    dsimp only [c]
    rw [Nat.pow_add,Nat.mul_comm (4^i),←Nat.mul_assoc]
  have D0 : (4:Nat)^17≤4^(j+17) := Nat.pow_le_pow_right (by decide) (by omega)
  have L : (4:Nat)^17*4^i≤D := by rw [DA]; exact Nat.mul_le_mul_right _ D0
  have P : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
  have PB : 19520136704*4^i+2≤32*D := by
    have H : (19520136704:Nat)+2≤32*4^17 := by decide +kernel
    have R := Nat.mul_le_mul_right ((4:Nat)^i) H
    rw [Nat.add_mul,Nat.mul_assoc] at R
    omega
  have QW : 128*D-1≤raw := Q
  have B : b=64*D := rfl
  have B2 : b/2=32*D := by rw [B]; omega
  have E : prec=raw-64*D+c+2 := by dsimp only [prec,cut,gross,D] at *; dsimp only [b]; omega
  have Lower : raw-64*D+17≤va-2340267520*4^i+16 := by
    dsimp only [va,u]
    rw [E,C]
    omega
  rw [Nat.pow_add,show (4:Nat)^2=16 by decide,←Nat.mul_assoc]
  have Cert : (3074958752:Nat)*16≤64*4^17 := by decide +kernel
  have R := Nat.mul_le_mul_right ((4:Nat)^i) Cert
  rw [Nat.mul_assoc 64] at R
  omega

#print axioms h452GapRetiredRailCredit
end BB6.H452
