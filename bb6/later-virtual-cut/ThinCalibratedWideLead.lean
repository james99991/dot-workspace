import ThinD2Protected
import ThinLeadingBorrowed
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452CalibratedWideLeadToCut
    (j y a b c d u : Nat) (C W : List Nat)
    (J : 3≤j) (CL : C.length=j+366) (WL : C.length=W.length+1)
    (Pay : ∀ (i : Nat) (I : i<C.length), j-2≤i → i≤j+16 →
        C[i]%2=1 ∧ 32*4^i+8589934595≤C[i])
    (Def : W=((dTwoFloorDepositSweep 16 C).reverse.drop 3).map (fun n => (n-1)/2)++[u-2,0]) :
    let A := h452NormalizeCutOld y a b c d W
    ∀ (i : Nat) (I : i<A.length), j-2≤i → i≤j+16 → 4*4^i+8589934595≤A[i] := by
  intro A i I H K
  have P := Pay i (by omega) H K
  have H0 := h452InheritedCutAt y a b c d u C W i WL (by omega) (by omega) Def P.1 (by have M := P.2; omega)
  change A[i]'I=C[i]'(by omega)-28*4^i at H0
  rw [H0]
  have E := P.2
  omega

theorem h452CalibratedWideLeadFromQ
    (j : Nat) (Q cS T : List Nat) (LQ : Q.length=352) (LT : T≠[])
    (Anc : cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
      ((debitPrefix (16*4^(j+13)-2) Q)++T)).drop 2)
    (Only : ∀ (r : Nat) (I : r<Q.length), 2≤r → r≤3 → 64*4^(j+13+r)+8589934595≤Q[r]) :
    ∀ i : Nat, j+15≤i → i≤j+16 → 32*4^i+8589934595≤(cS.drop i).head?.getD 0 := by
  intro i I J
  let r := i-(j+13)
  have R0 : 2≤r := by dsimp [r]; omega
  have R1 : r≤3 := by dsimp [r]; omega
  have IDX : i=j+13+r := by dsimp [r]; omega
  rw [IDX,h452CalibratedRailFromDeposit j Q cS T LQ LT Anc r R0 (by omega)]
  have M := Only r (by omega) R0 R1
  have E : (32*4^(j+13)-76250534)*4^r≤32*4^(j+13+r) := by
    calc
      _ ≤ (32*4^(j+13))*4^r := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = _ := by rw [Nat.mul_assoc,←Nat.pow_add]
  omega

#print axioms h452CalibratedWideLeadToCut
#print axioms h452CalibratedWideLeadFromQ
end BB6.H452
