import MixedOldTailUniform
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem dTwoLaterDebitPrefixLength (j : Nat) (A : List Nat) :
    (debitPrefix j A).length=A.length := by
  induction A generalizing j with
  | nil => rfl
  | cons a A ih => simp only [debitPrefix,List.length_cons,ih]


theorem h452FirstPeelSplitUniform (j : Nat) (P Q cS : List Nat)
    (J : 1≤j) (LP : P.length=j+12) (LQ : Q.length=352) (L : cS.length=j+367)
    (Raw : dTwoFloorDepositBudget (64*4^(j+13)-28) Q)
    (New : h452UniformDeposit 32 2 (cS.take (j+15)))
    (E : let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
      cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
        (Y++[48*4^(j+365)+2783241,64*4^(j+365)+1])).drop 2) :
    h452UniformDeposit 32 2 (cS.take (cS.length-1)) := by
  let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
  let S := clockSweep (16*4^(j+13)-76250534) (Y++[48*4^(j+365)+2783241,64*4^(j+365)+1])
  have LY : Y.length=352 := by rw [show Y=debitPrefix (6+4*peelCharge 14 P.length) Q from rfl, dTwoLaterDebitPrefixLength,LQ]
  have LS : S.length=354 := by simp [S,LY]
  have HH := h452OldPeelTailUniform j Y LY (h452OldPeelRawUniform j P Q LP Raw) J
  change h452UniformDeposit (32*4^(j+15)) 2 ((S.take (S.length-1)).drop 2) at HH
  change cS.drop (j+15)=S.drop 2 at E
  let C := cS.take (cS.length-1)
  have Ct : C.take (j+15)=cS.take (j+15) := by
    change (cS.take (cS.length-1)).take (j+15)=_
    rw [List.take_take,Nat.min_eq_left (by omega)]
  have Cs : (C.take (j+15)).length=j+15 := by
    rw [Ct,List.length_take,Nat.min_eq_left (by omega)]
  have Cd : C.drop (j+15)=(S.take (S.length-1)).drop 2 := by
    change (cS.take (cS.length-1)).drop (j+15)=(S.take (S.length-1)).drop 2
    rw [List.drop_take,List.drop_take,E]
    rw [show cS.length-1-(j+15)=S.length-1-2 by omega]
  change h452UniformDeposit 32 2 C
  rw [←List.take_append_drop (j+15) C]
  refine (h452UniformDepositAppend 32 2 _ _).2 ⟨Ct.symm ▸ New,?_⟩
  rw [Cs,Cd]
  exact HH

#print axioms h452FirstPeelSplitUniform
end BB6.H452
