import MixedShortPrefixUniform
namespace BB6.H452
set_option maxHeartbeats 1500000
theorem h452FloorHighUniformBook (b e j p : Nat) (A ps : List Nat)
    (b0 : 2≤b) (N : j≤A.length)
    (H : h452UniformDeposit (dTwoShortWithResidual b ps.length+2) e A)
    (D : h452ShortUniformWrites b e p ps) :
    let f := dTwoFloorHighData j p A ps
    f.2.2.length=j+ps.length ∧
      h452UniformDeposit (dTwoShortWithResidual b (j+ps.length)+2) e f.2.1 ∧
      h452ShortUniformWrites b e f.1 f.2.2 := by
  induction j generalizing p A ps with
  | zero => simpa only [dTwoFloorHighData,Nat.zero_add] using
      (show ps.length=ps.length ∧ _ ∧ _ from ⟨rfl,H,D⟩)
  | succ j ih =>
    cases A with
    | nil => simp at N
    | cons c A =>
      obtain ⟨O,C,T⟩ := H
      have B := h452UniformSpend (4*(dTwoShortWithResidual b ps.length+2)) 4 e A (by omega) T (by decide)
      have V : 4*(dTwoShortWithResidual b ps.length+2)-4=
          dTwoShortWithResidual b (ps.length+1)+2 := by
        rw [←dTwoFloorHighReserveStep]
        omega
      rw [V] at B
      have M : ∀ i, b≤dTwoShortWithResidual b i := by
        intro i
        induction i with
        | zero => exact Nat.le_refl _
        | succ i ih => rw [dTwoShortWithResidual]; omega
      have E : 2*((c-5)/2)+3=c-2 := by
        have L := M ps.length
        omega
      have D' : h452ShortUniformWrites b e ((c-5)/2) (p::ps) := ⟨by rw [E]; omega,D⟩
      have N' : j≤(sweepOlderPrefix 4 A).length := by
        have L : ∀ (A : List Nat) (k : Nat), (sweepOlderPrefix k A).length=A.length := by
          intro A
          induction A with
          | nil => intro k; rfl
          | cons h A ih => intro k; simp only [sweepOlderPrefix,List.length_cons,ih]
        rw [L]
        simpa using N
      have HH := ih ((c-5)/2) (sweepOlderPrefix 4 A) (p::ps) N' B D'
      simpa only [dTwoFloorHighData,List.length_cons,Nat.add_assoc,
        show j+1+ps.length=j+(ps.length+1) by omega] using HH


#print axioms h452FloorHighUniformBook
end BB6.H452
