import H452NextGapBoundaryReads
import ThinCalibratedAffine
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452GapCutRead (j y a b c d u : Nat) (Q C cS T W Z : List Nat)
    (LQ : Q.length=352) (LT : T≠[]) (CL : C.length=j+366) (WL : C.length=W.length+1)
    (EP : cS=C++Z)
    (B : ClockBudget 32 cS)
    (Anc : cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
      ((debitPrefix (16*4^(j+13)-2) Q)++T)).drop 2)
    (Def : W=((dTwoFloorDepositSweep 16 C).reverse.drop 3).map (fun n => (n-1)/2)++[u-2,0])
    (r : Nat) (R0 : 3≤r) (R1 : r≤346)
    (Bound : 64*4^(j+13+r)+7≤Q[r]'(by omega)) :
    let A := h452NormalizeCutOld y a b c d W
    A[j+13+r]'(by rw [h452NormalizeCutOldLength,←WL]; omega)
      = Q[r]'(by omega)-60*4^(j+13+r)+76250534*4^r+2 := by
  intro A
  let i := j+13+r
  have I : i<C.length := by dsimp only [i]; omega
  have E := h452CalibratedRailFromDeposit j Q cS T LQ LT Anc r (by omega) (by omega)
  change (cS.drop i).head?.getD 0=_ at E
  have S : (cS.drop i).head?.getD 0=C[i] := by
    rw [EP,List.head?_drop,List.getElem?_append_left I,List.getElem?_eq_getElem I,Option.getD_some]
  rw [S,Nat.sub_mul,Nat.mul_assoc,←Nat.pow_add] at E
  change C[i]=Q[r]'(by omega)-(32*4^i-76250534*4^r-2) at E
  have H0 : (76250534:Nat)*4^r+2≤32*4^i := by
    have H : (76250534:Nat)+2≤32*4^(j+13) :=
      Nat.le_trans (by decide : 76250536≤32*4^13)
        (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by decide) (by omega)))
    have T0 := Nat.mul_le_mul_right ((4:Nat)^r) H
    rw [Nat.add_mul,Nat.mul_assoc,←Nat.pow_add] at T0
    have P : 1≤(4:Nat)^r := Nat.one_le_pow _ _ (by decide)
    exact (by omega : 76250534*4^r+2≤32*4^(j+13+r))
  have J : C[i]%2=1 := by
    apply h452BudgetAllOdd 32 cS B
    rw [EP]
    exact List.mem_append.mpr (Or.inl (List.getElem_mem I))
  have G : 32*4^i+1≤C[i] := by rw [E]; dsimp only [i] at *; omega
  have P := h452InheritedCutAt y a b c d u C W i WL (by dsimp only [i]; omega)
    (by dsimp only [i]; omega) Def J G
  change A[i]'_=C[i]-28*4^i at P
  change A[i]'_=Q[r]'(by omega)-60*4^i+76250534*4^r+2
  rw [P,E]
  dsimp only [i] at *
  omega

#print axioms h452GapCutRead
end BB6.H452
