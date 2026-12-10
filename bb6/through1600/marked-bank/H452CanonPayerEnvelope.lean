import H452PayerDeficitWindow
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 500000

private theorem reserveCeilingAlign :
    (252:Nat)*4^1143=4128768*4^1136 := by
  rw [show (1143:Nat)=7+1136 by decide,Nat.pow_add,←Nat.mul_assoc]

private theorem payerBoundsAlgebra (v g k : Nat) (P : 0<g) (L : g≤k)
    (E : (v-1)+g=4128768*k) :
    4128767*k+1≤v ∧ v<4128768*k+1 := by
  have K : 0<k := by omega
  have A : 4128767*k+k=4128768*k := by omega
  omega

/-- Exact one-unit envelope without re-evaluating the very large
numeral used for the marked rail. -/
theorem h452PayerEnvelope :
    let v := fifthExactPayerAt5008-16*h452Normalize33Reserve 1141
    4128767*4^1136+1≤v ∧ v<4128768*4^1136+1 := by
  have G := rootedPayerGapSize
  have P : 0<rootedPayerGap := Nat.lt_trans (Nat.pow_pos (by decide)) G.1
  have L : rootedPayerGap≤4^1136 := Nat.le_trans (Nat.le_of_lt G.2)
    (Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) (by decide : 369≤1136))
  have E := rootedPayerGapEq.trans reserveCeilingAlign
  exact payerBoundsAlgebra _ _ _ P L E

#print axioms h452PayerEnvelope
end BB6.H452
