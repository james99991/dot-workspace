import H452NextGapTied
import H452NextLateAllRounds
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- Input-only obligations for the tied strip. The finite packet
above these widths no longer needs to be simulated or split again. -/
def H452StripRenewalFunding (j : Nat) (U : List Nat) : Prop :=
  (∀ i : Nat, i<15 → 48*4^(j+i)≤2*U[364-i]?.getD 0+2) ∧
  (∀ i : Nat, i<j+1 → 1≤U[365+i]?.getD 0) ∧
  (∀ i : Nat, i<j-2 → 192*4^(j-2-i)≤2*U[365+i]?.getD 0+2) ∧
  ∀ (F : List Nat) (t u v w : Nat), U.drop 369=F++[t,u,v,w] →
    128≤t ∧ 95≤u ∧ 24≤v ∧ 5≤w

/-- Given the explicit strip-source inequalities, the actual right
packet pays all three rounds; all inherited columns are reused. -/
theorem h452TiedStripPaysRight (j : Nat) (U V R : List Nat) (J : 17≤j)
    (LU : U.length=j+366) (LV : V.length=15) (LR : R.length=348)
    (K : ClockBudget ((192*4^(j-1)-4)*4^15) R)
    (Odd : ∀ (i : Nat) (I : i<V.length), V[i]%2=1)
    (Read : ∀ i : Nat, i<15 → V[i]?.getD 0+1=2*U[364-i]?.getD 0+4-4*4^i)
    (Term : ∀ (I : 347<R.length), 4^363+16*4^(363+(j-1))+2≤R[347]'I+1)
    (Fund : H452StripRenewalFunding j U) :
    ClockBudget (192*4^(j-1)-4) (V++R) ∧
    4^363+16*4^(363+(j-1))+2≤(V++R).getLast?.getD 0+1 := by
  have RN : R≠[] := by intro I; simp [I] at LR
  refine ⟨h452LateAllExposed j U V R (by omega) (by omega) LV RN K Odd ?_ ?_,?_⟩
  · intro i I
    simpa only [List.getElem?_eq_getElem (by omega : 364-i<U.length),Option.getD_some] using Read i I
  · intro i I
    simpa only [List.getElem?_eq_getElem (by omega : 364-i<U.length),Option.getD_some] using Fund.1 i I
  · have E : R.getLast?=some (R[347]'(by omega)) := by
      simp only [List.getLast?_eq_getElem?,LR,Nat.reduceSub]
      exact List.getElem?_eq_getElem (by omega)
    rw [List.getLast?_append,E]
    exact Term (by omega)

/-- The contiguous source list pays both the sweep branch checks and
the chronological deposit thresholds, without re-reading machine moves. -/
theorem h452TiedStripPaysLeft (j b c d e z : Nat) (U S : List Nat)
    (J : 17≤j) (LU : U.length=j+366) (SL : S.length+4=j)
    (Layout : U.drop 365=(b::c::d::e::S)++[z-1])
    (Fund : H452StripRenewalFunding j U) :
    let W := (S.map (fun v => v+1))++[z,0]
    let D := (h452Normalize33Writes (b-1) c d (e+1) W).reverse
    h452Normalize33LeftPaid (b-1) c d (e+1) W ∧
    ∀ (i : Nat) (I : i<D.length), D[i]%2=1 ∧ 192*4^(i+1)-3≤D[i] := by
  let V := b::c::d::e::S
  have LV : V.length=j := by simp [V]; omega
  have Read (i : Nat) (I : i<V.length) : V[i]?.getD 0=U[365+i]?.getD 0 := by
    change U.drop 365=V++[z-1] at Layout
    have H := congrArg (fun A : List Nat => A[i]?.getD 0) Layout
    simpa only [List.getElem?_drop,List.getElem?_append_left I] using H.symm
  have Pos : ∀ a∈V, 1≤a := by
    intro a M
    obtain ⟨i,I,M⟩ := List.getElem_of_mem M
    have P := Fund.2.1 i (by omega)
    rw [←Read i I,List.getElem?_eq_getElem I,Option.getD_some,M] at P
    exact P
  have Z : 1≤z := by
    have E := congrArg (fun A : List Nat => A[j]?.getD 0) Layout
    change (U.drop 365)[j]?.getD 0=(V++[z-1])[j]?.getD 0 at E
    simp only [List.getElem?_drop,List.getElem?_append_right (by omega : V.length≤j),LV,
      Nat.sub_self,List.getElem?_cons_zero,Option.getD_some] at E
    have G := Fund.2.1 j (by omega)
    omega
  have P (i : Nat) (I : i<S.length+2) :
      768*4^(S.length+1-i)-4≤2*(V[i]?.getD 0-1) := by
    have LI : i<V.length := by omega
    have E := Fund.2.2.1 i (by omega)
    rw [←Read i LI] at E
    rw [show j-2-i=(S.length+1-i)+1 by omega,Nat.pow_succ] at E
    omega
  intro W D
  have B := h452LateRestartFunds b c d e z 768 S (by decide) Z Pos P
  refine ⟨B.1,?_⟩
  intro i I
  have E : D[i]%2=1 ∧ 768*4^i-3≤D[i] := B.2 i I
  rw [Nat.pow_succ]
  exact ⟨E.1,by omega⟩

#print axioms h452TiedStripPaysLeft
#print axioms h452TiedStripPaysRight
end BB6.H452
