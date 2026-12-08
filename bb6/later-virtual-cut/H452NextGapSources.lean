import H452NextTallPaid
import H452NextUpperGapEdges
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

/-- If the previous ordinary D2 had a fresh head, its retired width in
the new D2 is large enough for the final inherited payer. Neither
ordinary reachability nor freshness is inferred by this arithmetic. -/
theorem h452GapYFromFreshRetired (Q y : Nat)
    (Q0 : 1≤Q)
    (E : 44*Q+2*y+2=
      (2303*(256*Q)/8+4824759)+2-
        ((256*Q)/4+(1039*(256*Q)/8-775823)/3)) :
    9*Q≤y := by
  omega

theorem h452GapDecodedPayer (p : Nat) (P : 23≤p) (O : p%2=1) :
    2*((p-21)/2-1+2)+3=p-16 := by omega

theorem h452GapFirstTwoPaid (r27 U348 : Nat)
    (P0 : 8589934591≤U348) :
    3074958752+1≤2*(r27+2074350285-1+2)+3 ∧
    3074958752*4+1≤2*U348-4880034173 := by omega

theorem h452GapU348FromOldQ3 (j raw : Nat)
    (JJ : 17≤j) (H : 128*4^(j+16)-1≤raw) :
    let cS := raw-((32*4^(j+13)-76250534)*4^3-2)
    let cut := cS-28*4^(j+16)
    let slot := (cut-4*4^(j+16)-3)/2
    8589934591≤slot := by
  intro cS cut slot
  let N := (4:Nat)^(j+16)
  have PE : (32*4^(j+13)-76250534)*4^3=32*N-76250534*4^3 := by
    rw [Nat.sub_mul,Nat.mul_assoc,←Nat.pow_add]
  have NG : 8589934591≤N :=
    Nat.le_trans (by decide +kernel : 8589934591≤4^33) (Nat.pow_le_pow_right (by decide) (by omega))
  change 128*N-1≤raw at H
  have E : cS=raw-(32*N-76250534*4^3-2) := by dsimp only [cS]; rw [PE]
  change 8589934591≤((cS-28*N)-4*N-3)/2
  omega

#print axioms h452GapYFromFreshRetired
#print axioms h452GapDecodedPayer
#print axioms h452GapFirstTwoPaid
#print axioms h452GapU348FromOldQ3
end BB6.H452
