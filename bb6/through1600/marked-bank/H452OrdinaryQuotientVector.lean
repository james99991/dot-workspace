import H452ReserveBisimulation
namespace BB6.H452

/-- Normalize every inherited nonterminal width at its own depth. -/
def dTwoReserveVector : List Nat → List Nat
  | [] => []
  | v::T => (v-2)/4^(T.length+1) :: dTwoReserveVector T

private theorem reserveCharge (k : Nat) : 14*4^(k+1)=56*4^k := by
  rw [Nat.pow_succ]
  calc
    _ = (14*4)*4^k := by ac_rfl
    _ = _ := rfl

theorem h452WeakTailGuardQuotient (T : List Nat) :
    dTwoVectorGuardWeak T ↔ (∀ w ∈ T, 2≤w ∧ w%2=0) ∧ (∀ q ∈ dTwoReserveVector T, 14≤q) := by
  induction T with
  | nil => simp [dTwoVectorGuardWeak,dTwoReserveVector]
  | cons w T ih =>
    simp only [dTwoVectorGuardWeak,dTwoReserveVector,List.mem_cons,forall_eq_or_imp,ih]
    rw [←reserveCharge,h452DebitGuardQuotient]
    constructor
    · rintro ⟨⟨⟨A,B⟩,C⟩,D,E⟩
      exact ⟨⟨⟨A,C⟩,D⟩,B,E⟩
    · rintro ⟨⟨⟨A,C⟩,D⟩,B,E⟩
      exact ⟨⟨⟨A,B⟩,C⟩,D,E⟩

private theorem quotientDebitLength (T : List Nat) :
    (dTwoDebitVector T).length=T.length := by
  induction T with
  | nil => rfl
  | cons w T ih => simp only [dTwoDebitVector,List.length_cons,ih]

/-- Every paid inherited-tail update is the same decrement in
quotient coordinates. The newly retired head is not included. -/
theorem h452WeakTailReserveStep (T : List Nat) (G : dTwoVectorGuardWeak T) :
    dTwoReserveVector (dTwoDebitVector T) = (dTwoReserveVector T).map (·-14) := by
  induction T with
  | nil => rfl
  | cons w T ih =>
    have H : 56*4^T.length+2≤w := G.1.1
    have X : w=w-56*4^T.length+4^(T.length+1)*14 := by
      rw [show 4^(T.length+1)*14=56*4^T.length by rw [Nat.mul_comm,reserveCharge]]
      omega
    have P := (h452FloorReserveDrop (T.length+1) w (w-56*4^T.length) 14 X (by omega)).1
    simp only [dTwoDebitVector,dTwoReserveVector,quotientDebitLength,List.map_cons,List.cons.injEq]
    refine ⟨?_,ih G.2⟩
    rw [P,Nat.add_sub_cancel]

private theorem checkVectorWeak_iff (T : List Nat) :
    dTwoCheckVectorWeak T=true ↔ dTwoVectorGuardWeak T := by
  induction T with
  | nil => simp [dTwoCheckVectorWeak,dTwoVectorGuardWeak]
  | cons w T ih =>
    simp only [dTwoCheckVectorWeak,Bool.and_eq_true,decide_eq_true_eq,dTwoVectorGuardWeak,ih]

theorem h452DonorGuardQuotient (p : DTwoArithmetic) :
    p.checkWeak=true ↔
      (9≤p.tailWidths.length ∧ p.head%2=1 ∧ dTwoHeadCharge p.q≤p.head) ∧
      (∀ w ∈ p.tailWidths, 2≤w ∧ w%2=0) ∧
      (∀ q ∈ dTwoReserveVector p.tailWidths, 14≤q) := by
  simp only [DTwoArithmetic.checkWeak,Bool.and_eq_true,decide_eq_true_eq,
    checkVectorWeak_iff,h452WeakTailGuardQuotient]

/-- A paid ordinary return adds the retired head's reserve and
subtracts fourteen from every inherited coordinate; no fractional
remainder is necessary for this arithmetic update. -/
theorem h452DonorReserveNext (p : DTwoArithmetic) (G : p.checkWeak=true) :
    dTwoReserveVector p.next.tailWidths =
      (p.head-dTwoHeadCharge p.q)/4^(p.tailWidths.length+1) ::
      (dTwoReserveVector p.tailWidths).map (·-14) := by
  have H := (h452DonorGuardQuotient p).mp G
  have T : dTwoVectorGuardWeak p.tailWidths :=
    (h452WeakTailGuardQuotient _).mpr H.2
  have E : p.head+2-dTwoHeadCharge p.q-2=p.head-dTwoHeadCharge p.q := by omega
  simp only [DTwoArithmetic.next,dTwoReserveVector,quotientDebitLength,E,h452WeakTailReserveStep _ T]

#print axioms h452DonorGuardQuotient
#print axioms h452DonorReserveNext
#print axioms h452WeakTailGuardQuotient
#print axioms h452WeakTailReserveStep
end BB6.H452
