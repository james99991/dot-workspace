import H452NextLateFrame
import H452NextGapActualStrip
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452LateSweepPrefixDebit (q : Nat) (P : List Nat) (i : Nat) (I : i<P.length) :
    (sweepOlderPrefix q P)[i]'(by rwa [h452SweepOlderPrefixLength]) = P[i]-q*4^i :=
  h452SweepOlderPrefixAt q P i I

theorem h452LateFinishFirstVector (X : H452Normalize33Tape) (W : List Nat)
    (N : X.R≠[]) (P : h452Normalize33LeftPaid X.a X.b X.c X.d W) :
    let Y := h452Normalize33Result X W
    let D := (h452Normalize33Writes X.a X.b X.c X.d W).reverse
    let A := sweepOlderPrefix 252 (h452Normalize33Age 0 D)
    let R := clockSweep (64*4^(W.length+1)-4) ((2*X.p+13)::X.R)
    clockSweep 240 ((2*Y.p+1)::clockSweep 48 Y.R)=A++R ∧
    ∀ (i : Nat) (I : i<D.length),
      A[i]'(by rw [h452SweepOlderPrefixLength,h452LateAgeLength]; exact I)=D[i]-(256*4^i-4) := by
  let Y := h452Normalize33Result X W
  let D := (h452Normalize33Writes X.a X.b X.c X.d W).reverse
  let P0 := h452Normalize33Age 0 D
  let R0 := (2*X.p+13)::X.R
  let k := h452Normalize33Reserve W.length
  have LD : D.length=W.length := by
    have H (a b c d : Nat) (W : List Nat) :
        (h452Normalize33Writes a b c d W).length=W.length := by
      induction W generalizing a b c d with
      | nil => rfl
      | cons h W ih => simp only [h452Normalize33Writes,List.length_cons,ih]
    simp only [D,List.length_reverse,H]
  have LP : P0.length=W.length := (h452LateAgeLength 0 D).trans LD
  have L (p : Nat) (R : List Nat) (NZ : R≠[]) :
      clockSweep 240 ((2*p+1)::clockSweep 48 R)=clockSweep 252 ((2*p+13)::R) := by
    cases R with
    | nil => exact (NZ rfl).elim
    | cons h R =>
      have S : clockSweep 48 (h::R) ≠ [] := by
        intro F
        have E := clockSweep_length 48 (h::R)
        simp [F] at E
      cases ES : clockSweep 48 (h::R) with
      | nil => exact (S ES).elim
      | cons a A =>
        have Eq : clockSweep 240 ((2*p+1)::clockSweep 48 (h::R)) =
            (2*p+1-240)::clockSweep 960 (clockSweep 48 (h::R)) := by
          rw [ES]
          rfl
        rw [←ES,Eq,clockSweep_add]
        change (2*p+1-240)::clockSweep 1008 (h::R) =
          (2*p+13-252)::clockSweep 1008 (h::R)
        simp only [List.cons.injEq,and_true]
        omega
  have NY : Y.R≠[] := by
    have H := h452Normalize33Vector X W N P
    change (2*Y.p+13)::Y.R=P0++clockSweep k R0 at H
    have L := congrArg List.length H
    simp only [List.length_cons,List.length_append,clockSweep_length,R0,LP] at L
    intro I
    have NN := List.length_pos_iff.mpr N
    simp only [I,List.length_nil] at L
    omega
  have H := h452Normalize33Vector X W N P
  change (2*Y.p+13)::Y.R=P0++clockSweep k R0 at H
  refine ⟨?_,?_⟩
  · have NR : clockSweep k R0≠[] := by
      intro I
      have L := clockSweep_length k R0
      simp only [I,List.length_nil,R0,List.length_cons] at L
      omega
    change clockSweep 240 ((2*Y.p+1)::clockSweep 48 Y.R)=
      sweepOlderPrefix 252 P0++clockSweep (64*4^(W.length+1)-4) R0
    rw [L _ _ NY,H,h452ClockSweepPrefix _ _ _ NR,LP,clockSweep_add]
    have K := h452Normalize33ReserveClosed W.length
    have S : 1≤(4:Nat)^W.length := Nat.one_le_pow _ _ (by decide)
    have E : k+252*4^W.length=64*4^(W.length+1)-4 := by
      change h452Normalize33Reserve W.length+252*4^W.length=_
      rw [Nat.pow_succ]
      omega
    rw [E]
  · intro i I
    have ID : i<D.length := I
    have IP : i<P0.length := by omega
    change (sweepOlderPrefix 252 P0)[i]'(by rw [h452SweepOlderPrefixLength]; exact IP)=D[i]-(256*4^i-4)
    have E := h452LateAgeAt 0 i D ID
    rw [Nat.zero_add] at E
    change P0[i]'IP=D[i]-h452Normalize33Reserve i at E
    rw [h452LateSweepPrefixDebit _ _ _ IP,E,Nat.sub_sub]
    have K := h452Normalize33ReserveClosed i
    have S : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
    omega

/-- The machine reaches an empty-right reversal with its entire
packet expressed as separately debited deposits and inherited words. -/
theorem bH452LateFirstReversalExact {n : Nat}
    (X : H452Normalize33Tape) (L : List Nat) (t u v w : Nat)
    (T : 129≤t) (U : 33≤u) (V : 9≤v) (W : 2≤w)
    (N : X.R≠[]) (P : h452Normalize33LeftPaid X.a X.b X.c X.d (L++[t,u,v,w,0]))
    (B : ClockBudget (258*4^(L++[t,u,v,w,0]).length-4) ((2*X.p+13)::X.R))
    (Pays : let D := (h452Normalize33Writes X.a X.b X.c X.d (L++[t,u,v,w,0])).reverse
      ∀ (i : Nat) (I : i<D.length), D[i]%2=1 ∧ 258*4^i-3≤D[i])
    (H : MacroAt n (h452Normalize33Frame X (L++[t,u,v,w,0]) [(.O,1)])) :
    let S := L++[t,u,v,w,0]
    let Y := h452Normalize33Result X S
    let D := (h452Normalize33Writes X.a X.b X.c X.d S).reverse
    let A := sweepOlderPrefix 252 (h452Normalize33Age 0 D)
    let R := clockSweep (64*4^(S.length+1)-4) ((2*X.p+13)::X.R)
    let V := (2*(u-32)+1)::(A++R)
    ∃ dt, dt+S.length+72*4^X.R.length=72*4^(X.R.length+S.length) ∧
      MacroAt (n+dt+(coreCount Y.R.length+shortCount (Y.R.length+1)+31)+
        (1080*4^(Y.R.length+1)+14)+7*(Y.R.length+3))
        ⟨.mAR,(.O,0)::(.Z,0)::NormalizeTurn.h452PostBandTurnStack
          (((v-9)::V.map (fun v => (v-3)/2)).reverse)
          [(.W,2*(w-2)+1),(.Z,1),(.W,1),(.O,1)],[]⟩ := by
  have E := (h452LateFinishFirstVector X (L++[t,u,v,w,0]) N P).1
  obtain ⟨d,C,At⟩ := bH452LateFundedFrameThroughFirstEmpty X L t u v w T U V W N P B Pays H
  refine ⟨d,C,?_⟩
  rw [E] at At
  exact At

#print axioms bH452LateFirstReversalExact
#print axioms h452LateFinishFirstVector
end BB6.H452
