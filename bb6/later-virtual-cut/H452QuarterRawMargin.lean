import H452QuarterPullback
import ThinD2Protected
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452QuarterNewRawEntry (R : List Nat)
    (Deep : ∀ (i : Nat) (I : i<R.reverse.length), 11≤i → 128*4^i≤R.reverse[i])
    (Bottom : ∀ (i : Nat) (I : i<R.reverse.length), i<11 → 96*4^i+33554433≤R.reverse[i]) :
    ∀ (i : Nat) (I : i<R.reverse.length), 96*4^i+33554433≤R.reverse[i] := by
  intro i I
  by_cases K : 11≤i
  · have H := Deep i I K
    have B : 33554433≤32*(4:Nat)^i := Nat.le_trans
      (by decide +kernel : 33554433≤32*4^11)
      (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by decide) K))
    omega
  · exact Bottom i I (by omega)

theorem h452QuarterOlderRawEntry (j : Nat) (L : List Nat)
    (Wide : ∀ (i : Nat) (I : i<L.reverse.length), 64*4^(j+13+i)≤L.reverse[i]) :
    ∀ (i : Nat) (I : i<L.reverse.length), 32*4^(j+13+i)+4≤L.reverse[i] := by
  intro i I
  have B := Wide i I
  have N : 1≤(4:Nat)^(j+13+i) := Nat.one_le_pow _ _ (by decide)
  omega

theorem h452QuarterPreCutNewWidth
    (j f : Nat) (P : List Nat) (LP : P.length=j+12)
    (J : 17≤j)
    (Wide : ∀ (r : Nat) (I : r<P.length), 11≤r → 256*4^r-1≤P[r]) :
    let A := ((2*f+1)-2)::debitPrefix 14 P
    ∀ i : Nat, j-2≤i → i≤j+12 →
      32*4^i+8589934595≤A[i]?.getD 0-12*4^i := by
  intro A i Li Hi
  have I : 1≤i := by omega
  have E : i=(i-1)+1 := by omega
  have K : i-1<P.length := by omega
  have J0 : i-1<(debitPrefix 14 P).length := by rwa [h452DebitPrefixLen]
  have B := Wide (i-1) K (by omega)
  have P4 := congrArg (fun k : Nat => (4:Nat)^k) E
  change (4:Nat)^i=4^(i-1)*4 at P4
  have EB : (256:Nat)*4^(i-1)=64*4^i := by rw [P4]; omega
  have D : peelCharge 14 (i-1)=4*4^i-2 := by
    rw [peelCharge_formula,P4,show ∀ x : Nat, 4*(x*4)=16*x by intro x; omega]
  have C (h : Nat) (R : List Nat) (k : Nat) (H : 1≤k) :
      (h::R)[k]?=R[k-1]? := by
    cases k with
    | zero => omega
    | succ k => rfl
  simp only [A,C _ _ i I,List.getElem?_eq_getElem J0,Option.getD_some]
  rw [h452DebitPrefixAt _ _ _ K,D]
  rw [EB] at B
  have H : 8589934594≤16*(4:Nat)^i := Nat.le_trans
    (by decide +kernel : 8589934594≤16*4^15)
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) (by omega)))
  omega

theorem h452QuarterPreCutOldWidth
    (j r q c : Nat) (J : 17≤j) (R : r≤3)
    (Wide : 128*4^(j+13+r)-1≤q) (Read : q-32*4^(j+13+r)≤c) :
    32*4^(j+13+r)+8589934595≤c := by
  have K : 8589934596≤64*(4:Nat)^(j+13+r) := Nat.le_trans
    (by decide +kernel : 8589934596≤64*4^30)
    (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by decide) (by omega)))
  omega

#print axioms h452QuarterNewRawEntry
#print axioms h452QuarterPreCutNewWidth
#print axioms h452QuarterPreCutOldWidth
end BB6.H452
