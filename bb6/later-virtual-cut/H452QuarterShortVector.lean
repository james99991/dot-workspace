import ThinCalibratedWideLead
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452ShortDepositedLength (p : Nat) (ps : List Nat) :
    (dTwoAgedShortDepositedFront p ps).length=ps.length := by
  induction ps generalizing p with
  | nil => rfl
  | cons q qs ih =>
    simp only [dTwoAgedShortDepositedFront,List.length_append,List.length_cons,List.length_nil,ih]

theorem h452QuarterShortVector
    (p : Nat) (ps R cS : List Nat) (N : R≠[])
    (E : cS=clockSweep 10 (agedShortChainResult p ps R).2.1) :
    cS=sweepOlderPrefix 10 (dTwoAgedShortDepositedFront p ps)++
      clockSweep (dTwoShortWithResidual 10 ps.length) R := by
  rw [E,dTwoAgedShortFullVector p ps R N,h452ClockSweepPrefix]
  · rw [h452ShortDepositedLength,clockSweep_add,Nat.mul_comm 10 _,←dTwoShortWithResidualClosed]
  · intro H
    have L := clockSweep_length (agedShortReserve ps.length) R
    rw [H,List.length_nil] at L
    exact N (List.length_eq_zero_iff.mp L.symm)

theorem h452QuarterShortInheritedRead
    (p : Nat) (ps R cS : List Nat) (k : Nat) (I : k+1<R.length)
    (E : cS=clockSweep 10 (agedShortChainResult p ps R).2.1) :
    cS[ps.length+k]?.getD 0=R[k]'(by omega)-dTwoShortWithResidual 10 ps.length*4^k := by
  have N : R≠[] := by intro H; simp [H] at I
  have T := h452QuarterShortVector p ps R cS N E
  have L := h452SweepOlderPrefixLength 10 (dTwoAgedShortDepositedFront p ps)
  rw [h452ShortDepositedLength] at L
  rw [T,List.getElem?_append_right (by rw [L]; omega),L,Nat.add_sub_cancel_left]
  have V : k<(clockSweep (dTwoShortWithResidual 10 ps.length) R).length := by
    rw [clockSweep_length]; omega
  rw [List.getElem?_eq_getElem V,Option.getD_some,h452ClockSweepNonlastAt _ _ k I]

theorem h452QuarterShortFirstTwoReads
    (p q v : Nat) (tail R cS : List Nat) (N : R≠[])
    (E : cS=clockSweep 10 (agedShortChainResult p (q::v::tail) R).2.1) :
    cS[tail.length]?.getD 0=2*q+3-dTwoShortWithResidual 10 tail.length ∧
    cS[tail.length+1]?.getD 0=2*p+3-dTwoShortWithResidual 10 (tail.length+1) := by
  let D := dTwoAgedShortDepositedFront v tail
  let a := 2*q+3-agedShortReserve tail.length
  let b := 2*p+3-agedShortReserve (tail.length+1)
  have L : D.length=tail.length := h452ShortDepositedLength _ _
  have B : dTwoAgedShortDepositedFront p (q::v::tail)=D++[a,b] := by
    simp only [dTwoAgedShortDepositedFront,D,a,b,List.length_cons,
      List.append_assoc,List.cons_append,List.nil_append]
  have EQ := h452QuarterShortVector p (q::v::tail) R cS N E
  rw [B] at EQ
  have Split (d : Nat) (P Q : List Nat) :
      sweepOlderPrefix d (P++Q)=sweepOlderPrefix d P++sweepOlderPrefix (d*4^P.length) Q := by
    induction P generalizing d with
    | nil => simp [sweepOlderPrefix]
    | cons h P ih =>
      simp only [List.cons_append,sweepOlderPrefix,ih,List.length_cons,Nat.pow_succ]
      rw [show (4*d)*4^P.length=d*(4^P.length*4) by ac_rfl]
  have SEP := Split 10 D [a,b]
  have Z := h452SweepOlderPrefixLength 10 D
  rw [L] at Z
  have P : cS.drop tail.length =
      (2*q+3-dTwoShortWithResidual 10 tail.length)::
      (2*p+3-dTwoShortWithResidual 10 (tail.length+1))::
      clockSweep (dTwoShortWithResidual 10 (q::v::tail).length) R := by
    rw [EQ,SEP,List.append_assoc,←Z,List.drop_left,Z]
    simp only [sweepOlderPrefix,List.cons_append,List.nil_append,L,a,b,Nat.sub_sub]
    simp only [dTwoShortWithResidualClosed,Nat.pow_succ]
    have X : (10:Nat)*4^tail.length=4^tail.length*10 := Nat.mul_comm _ _
    have Y : (4:Nat)*(4^tail.length*10)=(4^tail.length*4)*10 := by ac_rfl
    simp only [X,Y]
  constructor
  · have H := congrArg (fun V : List Nat => V[0]?.getD 0) P
    simpa only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero,Option.getD_some] using H
  · have H := congrArg (fun V : List Nat => V[1]?.getD 0) P
    simpa only [List.getElem?_drop,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using H

#print axioms h452QuarterShortInheritedRead
#print axioms h452QuarterShortFirstTwoReads
end BB6.H452
