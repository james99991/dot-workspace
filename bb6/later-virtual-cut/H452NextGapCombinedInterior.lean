import H452NextGapCombined
import H452NextGapInterior
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
theorem h452GapRetiredInteriorCombined (j p w a b i raw : Nat) (A R : List Nat)
    (I : i<A.length) (J : 17≤j) (Q : 128*4^(j+17+i)-1≤raw)
    (Read : A[i]=2340267520*4^i+(raw-64*4^(j+17+i))+2)
    (O : A[i]%2=1)
    (B : h452NormalizeTallRunBudget 344 a (p::(sweepOlderPrefix 2340267456 A++w::R)))
    (L : 346≤(p::(sweepOlderPrefix 2340267456 A++w::R)).length) (Pos : i≤340) :
    let V := ((h452TallRetired 344 a b (p::(sweepOlderPrefix 2340267456 A++w::R))).drop 1).map (fun v => 2*v+3)
    h452CombinedGapBill j (i+2)≤V[i+2]?.getD 0 ∧ V[i+2]?.getD 0%2=1 := by
  intro V
  have H0 := h452CombinedRawPayer j i raw J Q
  have H : 2340267520*4^i+h452CombinedGapBill j (i+2)≤A[i] := by omega
  have Small : 3074958752*4^(i+2)+1≤h452CombinedGapBill j (i+2) := by
    unfold h452CombinedGapBill
    rw [Nat.add_mul]
    omega
  have F := h452TallPaidFromProtected p w i A R I (by omega)
  have PP : 23≤h452TallPaidAt (p::(sweepOlderPrefix 2340267456 A++w::R)) (i+1) := by
    have H0 : 1≤(4:Nat)^(i+2) := Nat.one_le_pow _ _ (by decide)
    rw [F]
    omega
  have PO : h452TallPaidAt (p::(sweepOlderPrefix 2340267456 A++w::R)) (i+1)%2=1 := by
    rw [F]
    have K : (2340267520*4^i:Nat)%2=0 := by rw [Nat.mul_mod]; simp
    omega
  have E := h452GapRetiredPacketAt 344 a b (p::(sweepOlderPrefix 2340267456 A++w::R)) B L
    (i+1) (by omega) PP PO
  change V[i+2]?.getD 0=_ at E
  rw [E,F]
  have K : (2340267520*4^i:Nat)%2=0 := by rw [Nat.mul_mod]; simp
  omega

#print axioms h452GapRetiredInteriorCombined
end BB6.H452
