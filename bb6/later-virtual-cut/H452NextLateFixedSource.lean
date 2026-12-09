import H452NextLateFixedReadback
import H452NextLateStripLeftLedger
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem fixedSlopeBound3 (n : Nat) :
    (List.replicate n 3).foldl (fun j k => 4*(j-k)) 4=4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons]
    exact ih

theorem h452LateFixedReadFromWhole (j : Nat) (A B X : List Nat)
    (LA : j+14≤A.length) (E : B=sweepOlderPrefix (4*4^j-4) (A.drop j))
    (Read : ∀ i : Nat, i<14 → 2*X[i]?.getD 0+5 =
      B[i]?.getD 0-(4*4^i-h452LateFixedSlope i)) :
    ∀ i : Nat, i<14 → 2*X[i]?.getD 0+5 =
      A[j+i]?.getD 0-(4*4^(j+i)-h452LateFixedSlope i) := by
  intro i I
  have K : i<(A.drop j).length := by simp only [List.length_drop]; omega
  have L : i<B.length := by simpa only [E,h452SweepOlderPrefixLength] using K
  have H := Read i I
  rw [H]
  have BRead : B[i]?.getD 0=A[j+i]?.getD 0-(4*4^j-4)*4^i := by
    rw [E,List.getElem?_eq_getElem (by rwa [h452SweepOlderPrefixLength]),Option.getD_some,
      h452SweepOlderPrefixAt _ _ _ K,List.getElem_drop,
      List.getElem?_eq_getElem (by omega : j+i<A.length),Option.getD_some]
  have G := h452LateFixedSlopeBound i I
  have Hpow : (4:Nat)^i≤4^(j+i) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [BRead,Nat.sub_sub,Nat.sub_mul, Nat.mul_assoc 4 _ _,←Nat.pow_add]
  have Bill : (4*4^(j+i)-4*4^i)+(4*4^i-h452LateFixedSlope i)=4*4^(j+i)-h452LateFixedSlope i := by
    omega
  rw [Bill]

/-- At the split between the repeated and fixed digits, carry both
source vectors and name the exact controls in the actual tape. -/
theorem h452WideLeftControlsWithRegisterTrace
    (j a f : Nat) (A : List Nat) (T U : List (TokL × Nat))
    (J : 2≤j) (LA : A.length=j+366) (BA : 8≤a) (OA : a%2=0)
    (AS : h452UniformDeposit 4 67108864 A)
    (H : H452LeftLedgerInput 4 a A T (List.replicate j 3++h452LateFixedDigits) f U)
    (Wide : ∀ (i : Nat) (I : i<A.length), j-2≤i → i≤j+13 →
       4*4^i+8589934595≤A[i]) :
    ∃ (h : Nat) (W : List Nat) (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat),
      4294967296≤h ∧ W.length=j ∧ (∀ w∈W, 3≤w) ∧ 4294967296≤W.head?.getD 0 ∧
      H452StripRepeatSource j a h A W ∧
      (∀ m ∈ [l3,l7,l11,l13,l15,l19,l21,l23,l27,l29,l31,l35,l37,l41], 4294967297≤m) ∧
      postPeelO2Left ((f-3)/2) [] U =
        h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41
          ((.Z,0)::(.W,2*h+2)::h452MixedUniformLeftSlots W T) ∧
      (∀ i : Nat, i<14 → 2*([l41,l37,l35,l31,l29,l27,l23,l21,l19,l15,l13,l11,l7,l3] : List Nat)[i]?.getD 0=
        A[j+i]?.getD 0-4*4^(j+i)-1) := by
  let Q : List Nat := h452LateFixedDigits
  have QL : Q.length=14 := rfl
  have D (k : Nat) (K : k∈ List.replicate j 3) : k≤3 := by
    rw [List.eq_of_mem_replicate K]; exact Nat.le_refl _
  obtain ⟨b,B,V,R0,R1,E,BS⟩ := h452InputLedgerSplit (List.replicate j 3) Q H (by decide) D
  simp only [fixedSlopeBound3,List.length_replicate] at R1 E BS
  obtain ⟨h,W,Pos,End,L,Good,Shape,Reads,Anchor⟩ := h452LateRepeatAllSlots R0 (by omega) BA OA
    (by intro i I; have P := (h452UniformDepositAt 4 67108864 A AS i (by omega)).2; omega)
  rw [End,Shape] at R1
  let X := h452PeelRegisters Q B
  have FX := h452PeelRegistersFromInput R1
  have XRead (i : Nat) (I : i<14) :
      2*X[i]?.getD 0+5=B[i]?.getD 0-(4*4^i-h452LateFixedSlope i) := by
    change 2*(h452PeelRegisters Q B)[i]?.getD 0+5=B[i]?.getD 0-(4*4^i-h452LateFixedSlope i)
    exact h452PeelRegistersReadAt R1 (by decide) (by decide) i (by omega)
  have Vpaid := h452WideLeadingTake j Q.length 8589934594 A (by omega)
    (by
      intro i I
      exact ⟨(h452UniformDepositAt 4 67108864 A AS (j+i) (by omega)).1,
        Wide (j+i) (by omega) (by omega) (by omega)⟩)
  rw [←E] at Vpaid
  have LU := h452InputLedgerUniformOnPrefix R1 (by decide)
    (by show ∀ k∈h452LateFixedDigits, k≤3; decide) Vpaid
  obtain ⟨l3,l7,l11,l13,l15,l19,l21,l23,l27,l29,l31,l35,l37,l41,FB,FS⟩ :=
    dTwoPostPeelFixedWideMargins (by decide : 8589934594≤8589934594) LU
  have FR := h452LateFixedControlReadback j A X (2*h+2) f (h452MixedUniformLeftSlots W T) U
    l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 FS (FX.1.trans QL) FX.2
    (h452LateFixedReadFromWhole j A B X (by omega) E XRead)
      (by
        intro i I
        rw [List.getElem?_eq_getElem (by omega : j+i<A.length),Option.getD_some]
        exact Wide (j+i) (by omega) (by omega) (by omega))
  have G0 := Reads 0 (by omega)
  simp only [List.getElem?_cons_zero,Option.getD_some,Nat.sub_zero,
    List.getElem?_eq_getElem (by omega : j-1<A.length)] at G0
  have G1 := Reads 1 (by omega)
  rw [show j-1-1=j-2 by omega,List.getElem?_cons_succ,←List.head?_eq_getElem?] at G1
  simp only [List.getElem?_eq_getElem (by omega : j-2<A.length),Option.getD_some] at G1
  have P0 := Wide (j-1) (by omega) (by omega) (by omega)
  have P1 := Wide (j-2) (by omega) (by omega) (by omega)
  exact ⟨h,W,l3,l7,l11,l13,l15,l19,l21,l23,l27,l29,l31,l35,l37,l41,
    by omega,L,Good,by omega,⟨Reads,Anchor⟩,FB,FS,FR⟩

#print axioms h452LateFixedReadFromWhole
#print axioms h452WideLeftControlsWithRegisterTrace
end BB6.H452
