import H452CanonExactPayerClosed
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def rootedPayerGap : Nat :=
  547593982015114007179373222912627019627846493621191960567869638709085386652551915262117919532182508052751775305867812588747402352300448129313047657431390108217661526579664563146788585705646853322965959324195185711685364088

theorem rootedPayerGapEq :
    ((fifthExactPayerAt5008-16*h452Normalize33Reserve 1141)-1)+rootedPayerGap =
      252*4^1143 := by decide +kernel

theorem rootedPayerGapSize : 4^368 < rootedPayerGap ∧ rootedPayerGap < 4^369 := by
  decide +kernel

private theorem floorOneBelow (x q u g : Nat)
    (P : 0<u) (Q : 1≤q) (G : 0<g) (F : g≤u)
    (H : x+g=q*u) : x/u=q-1 := by
  have E : (q-1)*u+u=q*u := by
    calc
      _ = (q-1)*u+1*u := by rw [Nat.one_mul]
      _ = _ := by rw [←Nat.add_mul,Nat.sub_add_cancel Q]
  have L : q-1≤x/u := (Nat.le_div_iff_mul_le P).2 (by omega)
  have U : x/u<q := (Nat.div_lt_iff_lt_mul P).2 (by omega)
  omega

/-- At every remaining alignment from depth 369 through depth 1143,
the exact original payer sits exactly one normalized unit below the
252-unit ceiling scaled into that alignment. -/
theorem rootedPayerRefinedFloor (d : Nat) (D : d≤774) :
    reserveAt ((fifthExactPayerAt5008-16*h452Normalize33Reserve 1141)-1) (1143-d)
      = 252*4^d-1 := by
  have K : 369≤1143-d := by omega
  have G := rootedPayerGapSize
  have F : rootedPayerGap≤4^(1143-d) :=
    Nat.le_trans (Nat.le_of_lt G.2) (Nat.pow_le_pow_right (by decide : 1≤4) K)
  have E : (252*4^d)*4^(1143-d)=252*4^1143 := by
    rw [Nat.mul_assoc,←Nat.pow_add]
    have M : d+(1143-d)=1143 := by omega
    rw [M]
  unfold reserveAt
  apply floorOneBelow _ (252*4^d) (4^(1143-d)) rootedPayerGap
  · exact Nat.pow_pos (by decide)
  · exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  · exact Nat.lt_trans (Nat.pow_pos (by decide)) G.1
  · exact F
  · exact rootedPayerGapEq.trans E.symm

/-- The maximal digit run ends exactly after 774 shifts, not just at a
finite test limit: at the next alignment the deficit exceeds one unit. -/
theorem rootedPayerRefinedFloorNext :
    reserveAt ((fifthExactPayerAt5008-16*h452Normalize33Reserve 1141)-1) 368
      < 252*4^775-1 := by
  have E := rootedPayerGapEq
  have G := rootedPayerGapSize.1
  have V : (252*4^775-1)*4^368+4^368=252*4^1143 := by decide +kernel
  unfold reserveAt
  exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2 (by omega)

#print axioms rootedPayerGapEq
#print axioms rootedPayerRefinedFloor
#print axioms rootedPayerRefinedFloorNext
end BB6.H452
