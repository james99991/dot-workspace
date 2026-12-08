import ThinOldRailAffine
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452DebitPrefixLen (d : Nat) (Q : List Nat) : (debitPrefix d Q).length=Q.length := by
  induction Q generalizing d with
  | nil => rfl
  | cons x Q ih => simp only [debitPrefix,List.length_cons,ih]

theorem h452DebitPrefixAt (d : Nat) (Q : List Nat) (i : Nat) (I : i<Q.length) :
    (debitPrefix d Q)[i]'(by rwa [h452DebitPrefixLen])=Q[i]-peelCharge d i := by
  induction i generalizing d Q with
  | zero =>
    cases Q with
    | nil => simp at I
    | cons h Q => rfl
  | succ i ih =>
    cases Q with
    | nil => simp at I
    | cons h Q =>
      have A := ih (6+4*d) Q (by simp only [List.length_cons] at I; omega)
      simp only [debitPrefix,List.getElem_cons_succ]
      have G : peelCharge (6+4*d) i=peelCharge d (i+1) := by
        rw [peelCharge_formula,peelCharge_formula,Nat.pow_succ]
        rw [show 6+4*d+2=4*(d+2) by omega]
        exact congrArg (fun z : Nat => z-2) (by ac_rfl)
      rwa [←G]

theorem h452CalibratedRailFromDeposit
    (j : Nat) (Q cS T : List Nat) (LQ : Q.length=352) (LT : T≠[])
    (Anc : cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
      ((debitPrefix (16*4^(j+13)-2) Q)++T)).drop 2)
    (r : Nat) (Low : 2≤r) (High : r<352) :
    (cS.drop (j+13+r)).head?.getD 0=Q[r]'(by omega)-
      ((32*4^(j+13)-76250534)*4^r-2) := by
  let d := (4:Nat)^(j+13)
  let Y := debitPrefix (16*d-2) Q
  let S := Y++T
  let k := 16*d-76250534
  have E : cS.drop (j+13+r)=(clockSweep k S).drop r := by
    have H := congrArg (List.drop (r-2)) Anc
    simpa only [List.drop_drop,show j+15+(r-2)=j+13+r by omega,
      show 2+(r-2)=r by omega,k,S,Y,d] using H
  have J : r+1<S.length := by
    have H : 1≤T.length := by
      cases T with
      | nil => exact (LT rfl).elim
      | cons t T => simp
    simp only [S,Y,List.length_append,h452DebitPrefixLen,LQ]
    omega
  have I : r<Y.length := by simp only [Y,h452DebitPrefixLen,LQ]; omega
  rw [E,List.head?_drop,List.getElem?_eq_getElem (by rw [clockSweep_length]; omega),Option.getD_some,
    h452ClockSweepNonlastAt k S r J]
  simp only [S,List.getElem_append_left I,Y]
  rw [h452DebitPrefixAt _ _ r (by omega),Nat.sub_sub]
  have C : (76250534:Nat)≤16*d :=
    Nat.le_trans (by decide : 76250534≤16*4^13)
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) (by omega)))
  have F : peelCharge (16*d-2) r=16*d*4^r-2 := by rw [peelCharge_formula]; congr 2; omega
  have G : 2≤(16*d)*4^r := by
    have P := Nat.one_le_pow r 4 (by decide)
    exact Nat.le_trans (by omega : 2≤16*d) (Nat.le_mul_of_pos_right _ (by omega))
  change Q[r]-(peelCharge (16*d-2) r+k*4^r)=Q[r]-((32*d-76250534)*4^r-2)
  rw [F]
  rw [show 32*d-76250534=16*d+k by dsimp [k]; omega,Nat.add_mul]
  congr 1
  omega

theorem h452StartupOlderReserveCancellation
    (l m r : Nat) (D : 32*4^m+4≤l)
    (Guard : 76250534*4^r+2≤64*4^m) :
    (let q := (2*l-1-((64*4^m-76250534*4^r)-2)-3)/2-1
     38125267*4^r+2≤q) := by
  dsimp only
  omega

#print axioms h452DebitPrefixAt
#print axioms h452CalibratedRailFromDeposit
#print axioms h452StartupOlderReserveCancellation
end BB6.H452
