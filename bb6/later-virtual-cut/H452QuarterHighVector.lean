import H452QuarterShortVector
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452AgedShortReserveTriple (j : Nat) :
    3*agedShortReserve j+2=2*4^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [agedShortReserve,Nat.pow_succ]
    omega

theorem h452QuarterHighRemaining
    (j p : Nat) (A ps : List Nat) (J : j≤A.length) :
    (dTwoFloorHighData j p A ps).2.1 =
      sweepOlderPrefix (2*agedShortReserve j) (A.drop j) := by
  induction j generalizing p A ps with
  | zero =>
    simp only [dTwoFloorHighData,agedShortReserve,Nat.mul_zero,List.drop_zero]
    have Z (Q : List Nat) : sweepOlderPrefix 0 Q=Q := by
      induction Q with
      | nil => rfl
      | cons a Q ih => simp only [sweepOlderPrefix,Nat.mul_zero,Nat.sub_zero,ih]
    exact (Z A).symm
  | succ j ih =>
    cases A with
    | nil => simp at J
    | cons a A =>
      rw [dTwoFloorHighData,ih _ _ _ (by rw [h452SweepOlderPrefixLength]; simpa using J),
        List.drop_succ_cons,h452SweepOlderPrefixDrop,h452SweepOlderPrefixAdd]
      congr 1
      have E := h452AgedShortReserveTriple j
      rw [agedShortReserve,Nat.mul_add]
      omega

theorem h452QuarterHighCompose
    (j k p : Nat) (A ps : List Nat) (J : j≤A.length) :
    let f := dTwoFloorHighData j p A ps
    dTwoFloorHighData (j+k) p A ps=dTwoFloorHighData k f.1 f.2.1 f.2.2 := by
  induction j generalizing p A ps with
  | zero => simp [dTwoFloorHighData]
  | succ j ih =>
    cases A with
    | nil => simp at J
    | cons a A =>
      rw [show j+1+k=(j+k)+1 by omega,dTwoFloorHighData]
      have N : j≤(sweepOlderPrefix 4 A).length := by rw [h452SweepOlderPrefixLength]; simpa using J
      exact ih ((a-5)/2) (sweepOlderPrefix 4 A) (p::ps) N

theorem h452QuarterHighLastTwo
    (j p : Nat) (A ps : List Nat) (J : j+2≤A.length)
    (Odd : ∀ i (I : i<A.length), A[i]%2=1)
    (B : ∀ i (I : i<A.length), i=j ∨ i=j+1 →
      j+1≤A.length ∧ 4*4^i+5≤A[i]) :
    let f := dTwoFloorHighData (j+2) p A ps
    (2*f.1+3-dTwoShortWithResidual 10 (j+1)=A[j+1]'(by omega)-12*4^(j+1)) ∧
    ∃ (q : Nat) (qs : List Nat), f.2.2=q::qs ∧
      2*q+3-dTwoShortWithResidual 10 j=A[j]'(by omega)-12*4^j := by
  let f := dTwoFloorHighData j p A ps
  have E := h452QuarterHighRemaining j p A ps (by omega)
  change f.2.1=_ at E
  let X := sweepOlderPrefix (2*agedShortReserve j) (A.drop j)
  change f.2.1=X at E
  have LX : X.length=A.length-j := by simp only [X,h452SweepOlderPrefixLength,List.length_drop]
  have C : dTwoFloorHighData (j+2) p A ps=dTwoFloorHighData 2 f.1 X f.2.2 := by
    have H := h452QuarterHighCompose j 2 p A ps (by omega)
    change _=dTwoFloorHighData 2 f.1 f.2.1 f.2.2 at H
    simpa only [E] using H
  have E0 : X[0]'(by omega)=A[j]'(by omega)-2*agedShortReserve j := by
    change (sweepOlderPrefix (2*agedShortReserve j) (A.drop j))[0]'_=_
    rw [h452SweepOlderPrefixAt _ _ 0 (by rw [List.length_drop]; omega)]
    simp only [List.getElem_drop,Nat.add_zero,Nat.pow_zero,Nat.mul_one]
  have E1 : X[1]'(by omega)=A[j+1]'(by omega)-2*agedShortReserve j*4 := by
    change (sweepOlderPrefix (2*agedShortReserve j) (A.drop j))[1]'_=_
    rw [h452SweepOlderPrefixAt _ _ 1 (by rw [List.length_drop]; omega)]
    simp only [List.getElem_drop,Nat.pow_one]
  have N0 := (B j (by omega) (Or.inl rfl)).2
  have N1 := (B (j+1) (by omega) (Or.inr rfl)).2
  have O0 := Odd j (by omega)
  have O1 := Odd (j+1) (by omega)
  have K0 := h452AgedShortReserveTriple j
  have K1 := h452AgedShortReserveTriple (j+1)
  have Rec : agedShortReserve (j+1)=2+4*agedShortReserve j := rfl
  cases EX : X with
  | nil => simp [EX] at LX; omega
  | cons x X' =>
    cases EX' : X' with
    | nil => simp [EX,EX'] at LX; omega
    | cons y Y =>
      simp only [EX,EX',List.getElem_cons_zero,List.getElem_cons_succ] at E0 E1
      have H : y-4=A[j+1]'(by omega)-2*agedShortReserve (j+1) := by
        rw [E1,Rec,Nat.sub_sub]
        congr 1
        omega
      rw [EX,EX'] at C
      change dTwoFloorHighData (j+2) p A ps=((y-4-5)/2,sweepOlderPrefix 4 (sweepOlderPrefix 16 Y),(x-5)/2::f.1::f.2.2) at C
      simp only [C]
      rw [dTwoShortWithResidualClosed,dTwoShortWithResidualClosed,Nat.mul_comm _ 10,Nat.mul_comm _ 10]
      simp only [H,E0]
      rw [Nat.pow_succ] at K1 N1 ⊢
      refine ⟨by omega,(A[j]'(by omega)-2*agedShortReserve j-5)/2, f.1::f.2.2,rfl,by omega⟩

#print axioms h452QuarterHighRemaining
#print axioms h452QuarterHighLastTwo
end BB6.H452
