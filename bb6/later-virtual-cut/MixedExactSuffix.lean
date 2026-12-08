import MixedUniformMark
namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452SweepOlderPrefixAdd (a b : Nat) (A : List Nat) :
    sweepOlderPrefix b (sweepOlderPrefix a A)=sweepOlderPrefix (a+b) A := by
  induction A generalizing a b with
  | nil => rfl
  | cons h A ih =>
    simp only [sweepOlderPrefix,Nat.sub_sub,ih,show 4*(a+b)=4*a+4*b by omega]

theorem h452SweepOlderPrefixDrop (d k : Nat) (A : List Nat) :
    (sweepOlderPrefix d A).drop k=sweepOlderPrefix (d*4^k) (A.drop k) := by
  induction k generalizing d A with
  | zero => simp
  | succ k ih =>
    cases A with
    | nil => rfl
    | cons h A =>
      change (sweepOlderPrefix (4*d) A).drop k=sweepOlderPrefix (d*4^(k+1)) (A.drop k)
      rw [ih,Nat.pow_succ]
      rw [show (4*d)*4^k=d*(4^k*4) by ac_rfl]

theorem h452LoadedDigitBillLe (q : Nat) (ds : List Nat) :
    ds.foldl (fun j k => 4*(j-k)) q≤q*4^ds.length := by
  induction ds generalizing q with
  | nil => simp
  | cons k ks ih =>
    change ks.foldl (fun j k => 4*(j-k)) (4*(q-k))≤q*4^(ks.length+1)
    have H := ih (4*(q-k))
    have R : 4*(q-k)≤4*q := by omega
    refine Nat.le_trans H (Nat.le_trans (Nat.mul_le_mul_right (4^ks.length) R) ?_)
    rw [Nat.pow_succ]
    rw [show 4*q*4^ks.length=q*(4^ks.length*4) by ac_rfl]
    exact Nat.le_refl _

theorem h452LoadedDigitBillTakeLe (q l : Nat) (ds : List Nat) :
    (ds.take l).foldl (fun j k => 4*(j-k)) q≤q*4^l := by
  refine Nat.le_trans (h452LoadedDigitBillLe q (ds.take l)) (Nat.mul_le_mul_left q ?_)
  exact Nat.pow_le_pow_right (by decide : 0<(4:Nat)) ((by simp only [List.length_take]; omega))

theorem h452SweepOlderPrefixLast (d : Nat) (A : List Nat) (N : A≠[]) :
    (sweepOlderPrefix d A).getLast?.getD 0 = A.getLast?.getD 0-d*4^(A.length-1) := by
  induction A generalizing d with
  | nil => exact (N rfl).elim
  | cons w A ih =>
    cases A with
    | nil => simp [sweepOlderPrefix]
    | cons a A =>
      have K : sweepOlderPrefix (4*d) (a::A)≠[] := by simp [sweepOlderPrefix]
      simp only [sweepOlderPrefix,List.getLast?_cons_cons,List.length_cons,Nat.add_sub_cancel]
      have T := ih (4*d) (by simp)
      rw [show (4*d)*4^((a::A).length-1)=d*4^(A.length+1) by
        simp only [List.length_cons,Nat.add_sub_cancel,Nat.pow_succ]
        ac_rfl] at T
      exact T

#print axioms h452SweepOlderPrefixLast
end BB6.H452
