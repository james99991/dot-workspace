import H452OrdinaryQuotientVector
import H452FreshReserve
namespace BB6.H452

def H452FreshDonorShape (p : DTwoArithmetic) : Prop :=
  11≤p.tailWidths.length ∧ p.head=294784*p.q+4824759 ∧
  ∀ w ∈ p.tailWidths, 2≤w ∧ w%2=0

private theorem nextDebitLen (T : List Nat) : (dTwoDebitVector T).length=T.length := by
  induction T with
  | nil => rfl
  | cons w T ih => simp only [dTwoDebitVector,List.length_cons,ih]

private theorem freshScaleLarge (p : DTwoArithmetic) (L : 11≤p.tailWidths.length) : 262144≤p.q := by
  unfold DTwoArithmetic.q
  exact Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (show 9≤p.tailWidths.length-2 by omega)

theorem h452FreshDonorCheck (p : DTwoArithmetic) (H : H452FreshDonorShape p) :
    p.checkWeak=true ↔ ∀ q ∈ dTwoReserveVector p.tailWidths, 14≤q := by
  obtain ⟨L,Head,Even⟩ := H
  have P : 9≤p.tailWidths.length := by omega
  have O : p.head%2=1 := by rw [Head]; omega
  have Pay : dTwoHeadCharge p.q≤p.head := by rw [Head]; unfold dTwoHeadCharge; omega
  constructor
  · intro G
    exact ((h452DonorGuardQuotient p).mp G).2.2
  · intro Q
    exact (h452DonorGuardQuotient p).mpr ⟨⟨P,O,Pay⟩,Even,Q⟩

theorem h452FreshDonorQuotientNext (p : DTwoArithmetic)
    (H : H452FreshDonorShape p) (G : p.checkWeak=true) :
    dTwoReserveVector p.next.tailWidths = 3909 :: (dTwoReserveVector p.tailWidths).map (·-14) := by
  have L := H.1
  have Q : 4^(p.tailWidths.length+1)=64*p.q := by
    unfold DTwoArithmetic.q
    rw [show p.tailWidths.length+1=(p.tailWidths.length-2)+3 by omega,Nat.pow_add,Nat.mul_comm]
  rw [h452DonorReserveNext p G,H.2.1,Q,h452FreshReserve _ (freshScaleLarge p L)]

private theorem powFourModSix : ∀ k, 4^(k+1)%6=4
  | 0 => by decide
  | k+1 => by
    rw [Nat.pow_succ,Nat.mul_mod,powFourModSix]

private theorem headChargeOdd (p : DTwoArithmetic) (L : 11≤p.tailWidths.length) :
    dTwoHeadCharge p.q%2=1 := by
  have M : p.q%6=4 := by
    unfold DTwoArithmetic.q
    rw [show p.tailWidths.length-2=(p.tailWidths.length-3)+1 by omega,powFourModSix]
  have B := freshScaleLarge p L
  have E : p.q = 6*(p.q/6)+4 := by omega
  unfold dTwoHeadCharge
  rw [E]
  omega

private theorem debitEvenFloor (T : List Nat) (G : dTwoVectorGuardWeak T) :
    ∀ w ∈ dTwoDebitVector T, 2≤w ∧ w%2=0 := by
  induction T with
  | nil => simp [dTwoDebitVector]
  | cons w T ih =>
    simp only [dTwoDebitVector,List.mem_cons,forall_eq_or_imp]
    obtain ⟨⟨F,V⟩,J⟩ := G
    exact ⟨⟨by omega,by omega⟩,ih J⟩

/-- The arithmetic ordinary branch is autonomous on the quotient
vector until an actual guard fails. No exceptional repair is
assumed to preserve this shape or this recurrence. -/
theorem h452PaidNextFreshShape (p : DTwoArithmetic)
    (L : 11≤p.tailWidths.length) (G : p.checkWeak=true) :
    H452FreshDonorShape p.next := by
  obtain ⟨⟨_,Odd,Pay⟩,V⟩ := (h452DonorGuardQuotient p).mp G
  have T := (h452WeakTailGuardQuotient _).mpr V
  have O := headChargeOdd p L
  have Lnext : p.next.tailWidths.length=p.tailWidths.length+1 := by
    simp only [DTwoArithmetic.next,List.length_cons,nextDebitLen]
  have Q : p.next.q=4*p.q := by
    unfold DTwoArithmetic.q
    rw [Lnext,show p.tailWidths.length+1-2=(p.tailWidths.length-2)+1 by omega,Nat.pow_succ,Nat.mul_comm]
  refine ⟨by omega,?_,?_⟩
  · rw [Q]
    change 1179136*p.q+4824759=294784*(4*p.q)+4824759
    omega
  · simp only [DTwoArithmetic.next,List.mem_cons,forall_eq_or_imp]
    exact ⟨⟨by omega,by omega⟩,debitEvenFloor _ T⟩

theorem h452FreshDonorShapeNext (p : DTwoArithmetic)
    (H : H452FreshDonorShape p) (G : p.checkWeak=true) :
    H452FreshDonorShape p.next :=
  h452PaidNextFreshShape p H.1 G

/-- A fixed inherited coordinate has to fund every checked ordinary
return of the interval. This bound is in normalized units. -/
theorem h452FreshRetainedBound (n : Nat) (p r : DTwoArithmetic)
    (H : H452FreshDonorShape p) (Run : dTwoCheckedOrdinaryRunWeak n p=some r)
    (i v : Nat) (Read : (dTwoReserveVector p.tailWidths)[i]?=some v) :
    14*n≤v := by
  induction n generalizing p i v with
  | zero => simp
  | succ n ih =>
    cases C : p.checkWeak with
    | false => simp [dTwoCheckedOrdinaryRunWeak,C] at Run
    | true =>
      simp only [dTwoCheckedOrdinaryRunWeak,C,ite_true] at Run
      have V : v ∈ dTwoReserveVector p.tailWidths := List.mem_of_getElem? Read
      have Paid := (h452FreshDonorCheck p H).mp C v V
      have Next : (dTwoReserveVector p.next.tailWidths)[i+1]?=some (v-14) := by
        rw [h452FreshDonorQuotientNext p H C,List.getElem?_cons_succ,List.getElem?_map,Read,Option.map_some]
      have K := ih p.next (h452FreshDonorShapeNext p H C) Run (i+1) (v-14) Next
      omega

/-- After a fresh donor, at most 280 consecutive ordinary returns
are possible before this arithmetic branch must be replaced. -/
theorem h452FreshOrdinaryLimit (n : Nat) (p r : DTwoArithmetic)
    (H : H452FreshDonorShape p) (Run : dTwoCheckedOrdinaryRunWeak n p=some r) :
    n≤280 := by
  cases n with
  | zero => decide
  | succ n =>
    cases C : p.checkWeak with
    | false => simp [dTwoCheckedOrdinaryRunWeak,C] at Run
    | true =>
      simp only [dTwoCheckedOrdinaryRunWeak,C,ite_true] at Run
      have R : (dTwoReserveVector p.next.tailWidths)[0]?=some 3909 := by
        rw [h452FreshDonorQuotientNext p H C,List.getElem?_cons_zero]
      have K := h452FreshRetainedBound n p.next r (h452FreshDonorShapeNext p H C) Run 0 3909 R
      omega

#print axioms h452FreshOrdinaryLimit
#print axioms h452FreshDonorCheck
#print axioms h452FreshDonorQuotientNext
#print axioms h452FreshDonorShapeNext
end BB6.H452
