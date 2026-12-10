import H452PayerDeficitWindow
import H452TriplePointwise
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
/-- Exactly the old marked width just before the repeating triple round. -/
def rootedTriplePayer : Nat :=
  (fifthExactPayerAt5008-16*h452Normalize33Reserve 1141)-(4128752*4^1136)

theorem rootedTriplePayerEq :
    rootedTriplePayer+rootedPayerGap = 16*4^1136+1 := by
  have Y := rootedPayerGapEq
  have G := rootedPayerGapSize.2
  have J : (4:Nat)^369 ≤ 4128768*4^1136-4128752*4^1136 := by decide +kernel
  have E : 252*(4:Nat)^1143 = 4128768*4^1136 := by decide +kernel
  have D : 4128768*(4:Nat)^1136 = 4128752*4^1136+16*4^1136 := by rw [←Nat.add_mul]
  unfold rootedTriplePayer
  rw [E,D] at Y
  rw [D] at J
  omega

theorem rootedTriplePayer769 : tripleClosedFloor 769 1136 ≤ rootedTriplePayer := by
  have E := rootedTriplePayerEq
  have G := rootedPayerGapSize.2
  have R : tripleClosedFloor 769 1136 + (4:Nat)^369 = 16*4^1136+1 := by decide +kernel
  omega

theorem rootedTriplePayer770Fails : rootedTriplePayer < tripleClosedFloor 770 1136 := by
  have E := rootedTriplePayerEq
  have G := rootedPayerGapSize.1
  have R : tripleClosedFloor 770 1136 + (4:Nat)^368 = 16*4^1136+1 := by decide +kernel
  omega

#print axioms rootedTriplePayerEq
#print axioms rootedTriplePayer769
#print axioms rootedTriplePayer770Fails
end BB6.H452
