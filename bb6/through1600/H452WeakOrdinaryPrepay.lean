import OrdinaryWeakRun

namespace BB6.H452
set_option maxHeartbeats 0

/-- All payments by the inherited widths are checked at their original depths.
The terminal two-cell marker is not in this vector. -/
def h452WeakOrdinaryPrepay (k : Nat) : List Nat → Prop
  | [] => True
  | w::T => (56*k*4^T.length+2≤w ∧ w%2=0) ∧ h452WeakOrdinaryPrepay k T

def h452WeakOrdinaryPrepayCheck (k : Nat) : List Nat → Bool
  | [] => true
  | w::T => decide (56*k*4^T.length+2≤w ∧ w%2=0) && h452WeakOrdinaryPrepayCheck k T

theorem h452WeakOrdinaryPrepayCheckIff (k : Nat) (T : List Nat) :
    h452WeakOrdinaryPrepayCheck k T = true ↔ h452WeakOrdinaryPrepay k T := by
  induction T with
  | nil => simp [h452WeakOrdinaryPrepayCheck,h452WeakOrdinaryPrepay]
  | cons w T ih =>
    simp [h452WeakOrdinaryPrepayCheck,h452WeakOrdinaryPrepay,ih]

private theorem debitLen (T : List Nat) : (dTwoDebitVector T).length=T.length := by
  induction T <;> simp [dTwoDebitVector, *]

private theorem prepayNow (k : Nat) (T : List Nat) (P : h452WeakOrdinaryPrepay (k+1) T) :
    dTwoCheckVectorWeak T=true := by
  induction T with
  | nil => rfl
  | cons w T ih =>
    obtain ⟨⟨G,Parity⟩,B⟩ := P
    have X : 56*4^T.length+2≤w := by
      have K := Nat.mul_le_mul_right (4^T.length) (show 56≤56*(k+1) by omega)
      omega
    simp [dTwoCheckVectorWeak,X,Parity,ih B]

private theorem prepayAfter (k : Nat) (T : List Nat) (P : h452WeakOrdinaryPrepay (k+1) T) :
    h452WeakOrdinaryPrepay k (dTwoDebitVector T) := by
  induction T with
  | nil => trivial
  | cons w T ih =>
    obtain ⟨⟨G,Parity⟩,B⟩ := P
    simp only [dTwoDebitVector,h452WeakOrdinaryPrepay,debitLen]
    have X : 56*(k+1)*4^T.length=56*k*4^T.length+56*4^T.length := by
      rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
    rw [X] at G
    exact ⟨⟨by omega,by omega⟩,ih B⟩

private theorem prepayGeom (p : DTwoArithmetic) (D : 9≤p.tailWidths.length) :
    p.next.q=4*p.q ∧ 4^p.next.tailWidths.length=64*p.q := by
  unfold DTwoArithmetic.q DTwoArithmetic.next
  simp only [List.length_cons,debitLen]
  rw [show p.tailWidths.length+1-2=(p.tailWidths.length-2)+1 by omega,
      show p.tailWidths.length+1=(p.tailWidths.length-2)+3 by omega,
      Nat.pow_add,Nat.pow_succ]
  constructor
  · exact Nat.mul_comm _ _
  · rw [Nat.pow_add,show (4:Nat)^3=64 by decide,Nat.mul_comm]

private theorem prepayChargeOdd (p : DTwoArithmetic) (D : 9≤p.tailWidths.length) :
    dTwoHeadCharge p.q%2=1 := by
  have P (n : Nat) : (4:Nat)^n%3=1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  have Q : 16384≤p.q := by
    unfold DTwoArithmetic.q
    exact Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega : 7≤p.tailWidths.length-2)
  have C : p.q%3=1 := P _
  unfold dTwoHeadCharge
  omega

/-- For at most 281 ordinary returns, only the original head and the
original retained widths need explicit reserves. All later minted heads
and their retired widths pay automatically until the end of this span.
This is sufficient funding for a checked span, not an all-time invariant. -/
theorem h452WeakOrdinaryPrepaidSpan (k : Nat) (p : DTwoArithmetic)
    (Bound : k≤281) (Depth : 9≤p.tailWidths.length)
    (Odd : p.head%2=1) (Head : dTwoHeadCharge p.q≤p.head)
    (Retire : 56*(k-1)*4^p.tailWidths.length+2≤p.head+2-dTwoHeadCharge p.q)
    (Tail : h452WeakOrdinaryPrepay k p.tailWidths) :
    ∃ r, dTwoCheckedOrdinaryRunWeak k p=some r := by
  induction k generalizing p with
  | zero => exact ⟨p,rfl⟩
  | succ k ih =>
    have Check : p.checkWeak=true := by
      simp [DTwoArithmetic.checkWeak,Depth,Odd,Head,prepayNow k _ Tail]
    have D : 9≤p.next.tailWidths.length := by
      simp only [DTwoArithmetic.next,List.length_cons,debitLen]
      omega
    obtain ⟨Scale,Geom⟩ := prepayGeom p Depth
    have Charge : dTwoHeadCharge p.next.q ≤ 179200*p.q := by
      rw [Scale]
      unfold dTwoHeadCharge
      omega
    have H : dTwoHeadCharge p.next.q≤p.next.head := by
      change dTwoHeadCharge p.next.q≤1179136*p.q+4824759
      omega
    have O : p.next.head%2=1 := by
      change (1179136*p.q+4824759)%2=1
      omega
    have R : 56*(k-1)*4^p.next.tailWidths.length+2≤p.next.head+2-dTwoHeadCharge p.next.q := by
      rw [Geom]
      change 56*(k-1)*(64*p.q)+2≤1179136*p.q+4824759+2-dTwoHeadCharge p.next.q
      rw [show 56*(k-1)*(64*p.q)=(56*64*(k-1))*p.q by ac_rfl]
      have K := Nat.mul_le_mul_right p.q (show 56*64*(k-1)≤999936 by omega)
      omega
    have P : h452WeakOrdinaryPrepay k p.next.tailWidths := by
      have Z := prepayChargeOdd p Depth
      change h452WeakOrdinaryPrepay k ((p.head+2-dTwoHeadCharge p.q)::dTwoDebitVector p.tailWidths)
      simp only [h452WeakOrdinaryPrepay,debitLen]
      have C : (p.head+2-dTwoHeadCharge p.q)%2=0 := by omega
      exact ⟨⟨by simpa only [Nat.succ_sub_one] using Retire,C⟩,prepayAfter k _ Tail⟩
    obtain ⟨r,E⟩ := ih p.next (by omega) D O H R P
    exact ⟨r,by simpa only [dTwoCheckedOrdinaryRunWeak,Check,ite_true] using E⟩

private theorem prepayUndo (k : Nat) (T : List Nat) (C : dTwoCheckVectorWeak T=true)
    (P : h452WeakOrdinaryPrepay k (dTwoDebitVector T)) :
    h452WeakOrdinaryPrepay (k+1) T := by
  induction T with
  | nil => trivial
  | cons w T ih =>
    simp only [dTwoCheckVectorWeak,Bool.and_eq_true,decide_eq_true_eq] at C
    simp only [dTwoDebitVector,h452WeakOrdinaryPrepay,debitLen] at P ⊢
    have X : 56*(k+1)*4^T.length=56*k*4^T.length+56*4^T.length := by
      rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
    rw [X]
    exact ⟨⟨by have A := C.1.1; have B := P.1.1; omega,C.1.2⟩,ih C.2 P.2⟩

private theorem prepayOnce (T : List Nat) (C : dTwoCheckVectorWeak T=true) :
    h452WeakOrdinaryPrepay 1 T := by
  induction T with
  | nil => trivial
  | cons w T ih =>
    simp only [dTwoCheckVectorWeak,Bool.and_eq_true,decide_eq_true_eq] at C
    exact ⟨by simpa only [Nat.mul_one] using C.1,ih C.2⟩

/-- Prepayment is an exact characterization on nonempty bounded
intervals. A missing payment identifies a real weak-checker failure,
rather than merely failure of a sufficient estimate. -/
theorem h452WeakOrdinaryPrepaidIff (k : Nat) (p : DTwoArithmetic) (B : k+1≤281) :
    (∃ r, dTwoCheckedOrdinaryRunWeak (k+1) p=some r) ↔
      9≤p.tailWidths.length ∧ p.head%2=1 ∧ dTwoHeadCharge p.q≤p.head ∧
        56*k*4^p.tailWidths.length+2≤p.head+2-dTwoHeadCharge p.q ∧
        h452WeakOrdinaryPrepay (k+1) p.tailWidths := by
  constructor
  · intro Ex
    induction k generalizing p with
    | zero =>
      obtain ⟨r,H⟩ := Ex
      cases C : p.checkWeak with
      | false => simp [dTwoCheckedOrdinaryRunWeak,C] at H
      | true =>
        simp only [DTwoArithmetic.checkWeak,Bool.and_eq_true,decide_eq_true_eq] at C
        obtain ⟨⟨Depth,Odd,Pay⟩,V⟩ := C
        refine ⟨Depth,Odd,Pay,?_,prepayOnce _ V⟩
        simp only [Nat.mul_zero,Nat.zero_mul,Nat.zero_add]
        omega
    | succ k ih =>
      obtain ⟨r,H⟩ := Ex
      cases C : p.checkWeak with
      | false => simp [dTwoCheckedOrdinaryRunWeak,C] at H
      | true =>
        have E : dTwoCheckedOrdinaryRunWeak (k+1) p.next=some r := by
          simpa only [dTwoCheckedOrdinaryRunWeak,C,ite_true] using H
        have I := (ih p.next (by omega) ⟨r,E⟩).2.2.2.2
        simp only [DTwoArithmetic.checkWeak,Bool.and_eq_true,decide_eq_true_eq] at C
        obtain ⟨⟨Depth,Odd,Pay⟩,V⟩ := C
        change h452WeakOrdinaryPrepay (k+1)
          ((p.head+2-dTwoHeadCharge p.q)::dTwoDebitVector p.tailWidths) at I
        simp only [h452WeakOrdinaryPrepay,debitLen] at I
        exact ⟨Depth,Odd,Pay,I.1.1,prepayUndo (k+1) _ V I.2⟩
  · rintro ⟨Depth,Odd,Pay,R,T⟩
    exact h452WeakOrdinaryPrepaidSpan _ p B Depth Odd Pay (by simpa only [Nat.succ_sub_one] using R) T

#print axioms h452WeakOrdinaryPrepaidIff
#print axioms h452WeakOrdinaryPrepaidSpan
end BB6.H452
