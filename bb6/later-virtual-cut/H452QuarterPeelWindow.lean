import H452QuarterFixedRail
import H452QuarterBorrowedFirst
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452QuarterHighRegisterLength
    (j p : Nat) (A ps : List Nat) (J : j≤A.length) :
    (dTwoFloorHighData j p A ps).2.2.length=j+ps.length := by
  induction j generalizing p A ps with
  | zero => simp [dTwoFloorHighData]
  | succ j ih =>
    cases A with
    | nil => simp at J
    | cons a A =>
      rw [dTwoFloorHighData,ih _ _ _ (by rw [h452SweepOlderPrefixLength]; simpa using J)]
      simp only [List.length_cons]
      omega

/-- All 15 newer marks use at most a twelve-unit geometric debit after
the pre-cut vector is assembled. This ignores (safely) the +2 correction
on the final fixed rail. -/
theorem h452QuarterPeelNewWindow
    (j p : Nat) (A R cS : List Nat) (J : 2≤j)
    (LA : j+13≤A.length) (LR : 14≤R.length)
    (Money : h452UniformDeposit 44 2 A)
    (Fixed : let f := dTwoFloorHighData j p A []
      ∀ k : Nat, k<13 → f.2.1[k]?.getD 0-2*4^k≤R[k]?.getD 0)
    (E : let f := dTwoFloorHighData j p A []; cS=clockSweep 10 (agedShortChainResult f.1 f.2.2 R).2.1) :
    ∀ i : Nat, j-2≤i → i≤j+12 → A[i]?.getD 0-12*4^i≤cS[i]?.getD 0 := by
  let f := dTwoFloorHighData j p A []
  have FL : f.2.2.length=j := by
    simpa only [List.length_nil,Nat.add_zero] using h452QuarterHighRegisterLength j p A [] (by omega)
  change cS=clockSweep 10 (agedShortChainResult f.1 f.2.2 R).2.1 at E
  have N : R≠[] := by intro N; simp [N] at LR
  intro i I M
  by_cases K : j≤i
  · let k := i-j
    have B : k<13 := by dsimp [k]; omega
    have F := Fixed k B
    change f.2.1[k]?.getD 0-2*4^k≤R[k]?.getD 0 at F
    have Hi : j+k=i := by dsimp [k]; omega
    have HI := h452QuarterShortInheritedRead f.1 f.2.2 R cS k (by omega) E
    rw [FL,Hi] at HI
    have Eq := h452QuarterHighRemaining j p A [] (by omega)
    change f.2.1=_ at Eq
    have D : k<(A.drop j).length := by simp only [List.length_drop]; omega
    have K' : k<f.2.1.length := by rw [Eq,h452SweepOlderPrefixLength]; exact D
    have FY : f.2.1[k]'K'=A[i]'(by omega)-2*agedShortReserve j*4^k := by
      have EL := h452SweepOlderPrefixAt (2*agedShortReserve j) (A.drop j) k D
      have S : f.2.1[k]'K'=(sweepOlderPrefix (2*agedShortReserve j) (A.drop j))[k]'(by rw [h452SweepOlderPrefixLength]; exact D) :=
        List.getElem_of_eq Eq K'
      rw [S,EL,List.getElem_drop]
      simpa only [Hi]
    rw [List.getElem?_eq_getElem K',Option.getD_some,FY,
      List.getElem?_eq_getElem (by omega : k<R.length),Option.getD_some] at F
    rw [HI,List.getElem?_eq_getElem (by omega : i<A.length),Option.getD_some]
    have R3 := h452AgedShortReserveTriple j
    have Tot : 2*agedShortReserve j*4^k+2*4^k+dTwoShortWithResidual 10 j*4^k=12*4^i := by
      rw [dTwoShortWithResidualClosed,←Hi,Nat.pow_add]
      calc
        _ = (3*agedShortReserve j+2+4^j*10)*4^k := by
          simp only [Nat.add_mul]
          have P : 3*agedShortReserve j*4^k=3*(agedShortReserve j*4^k) := Nat.mul_assoc _ _ _
          have Q : 2*agedShortReserve j*4^k=2*(agedShortReserve j*4^k) := Nat.mul_assoc _ _ _
          rw [P,Q]; omega
        _ = _ := by
          rw [R3,show ∀ x : Nat, 2*x+x*10=12*x by intro x; omega]; ac_rfl
    omega
  · have D0 : j-2+2=j := by omega
    have Odd (k : Nat) (I : k<A.length) := (h452UniformDepositAt 44 2 A Money k I).1
    have Guard (k : Nat) (I : k<A.length) (_ : k=j-2 ∨ k=j-2+1) :
        j-2+1≤A.length ∧ 4*4^k+5≤A[k] := by
      have B := (h452UniformDepositAt 44 2 A Money k I).2
      have P : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
      exact ⟨by omega,by omega⟩
    have C := h452QuarterHighLastTwo (j-2) p A [] (by omega) Odd Guard
    have DF : dTwoFloorHighData (j-2+2) p A []=f :=
      congrArg (fun k => dTwoFloorHighData k p A []) D0
    have Last := C.1
    have Rest := C.2
    rw [DF] at Last Rest
    obtain ⟨q,qs,EQ,Prev⟩ := Rest
    have LL : qs.length+1=j := by
      have P := congrArg List.length EQ
      simp only [FL,List.length_cons] at P
      exact P.symm
    have NN : qs≠[] := by intro Z; simp [Z] at LL; omega
    obtain ⟨v,tail,XT⟩ := List.exists_cons_of_ne_nil NN
    have Y : tail.length=j-2 := by rw [XT] at LL; simp only [List.length_cons] at LL; omega
    have ES : f.2.2=q::v::tail := by rw [EQ,XT]
    have ES0 : cS=clockSweep 10 (agedShortChainResult f.1 (q::v::tail) R).2.1 := by rw [←ES]; exact E
    have Outer := h452QuarterShortFirstTwoReads f.1 q v tail R cS N ES0
    rw [Y,Prev,Last] at Outer
    have K0 : i=j-2 ∨ i=j-2+1 := by omega
    rcases K0 with rfl|rfl
    · rw [Outer.1,List.getElem?_eq_getElem (by omega : j-2<A.length),Option.getD_some]; exact Nat.le_refl _
    · rw [Outer.2,List.getElem?_eq_getElem (by omega : j-2+1<A.length),Option.getD_some]; exact Nat.le_refl _

#print axioms h452QuarterPeelNewWindow
end BB6.H452
