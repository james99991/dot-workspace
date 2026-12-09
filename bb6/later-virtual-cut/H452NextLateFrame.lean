import H452NextGapGuarded
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452LateNormalizeFold (S : List Nat) :
    (S.map (fun v => v+1)++[0]).foldr (fun d L => (.Z,1)::(.W,2*d+1)::L)
        ([(.O,1)] : List (TokL × Nat)) =
      (.Z,1)::h452PostBandTurnStack S [(.W,1),(.O,1)] := by
  induction S with
  | nil => rfl
  | cons h S ih =>
    simp only [List.map_cons,List.cons_append,List.foldr_cons,ih,h452PostBandTurnStack,
      Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]

/-- The gap's literal output at the long-repair interface is already
a Tall/Short frame. This equality is on actual machine stacks. -/
theorem h452LateGapFrameExact (a b c d p : Nat) (S R : List Nat)
    (A : 1≤a) (B : 1≤b) (C : 1≤c) (P : 6≤p) :
    h452Normalize33Frame ⟨a-1,b-1,c-1,d+1,p-6,R⟩
      (S.map (fun v => v+1)++[0]) [(.O,1)] =
      ⟨.mBR,(.O,2)::(.W,2*a+2)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::
        (.Z,1)::(.W,2*d+3)::(.Z,1)::h452PostBandTurnStack S [(.W,1),(.O,1)],
        (.O,0)::(.Z,0)::(.O,0)::(.W,2*p+1)::corePack R⟩ := by
  have E0 : 2*(a-1)+4=2*a+2 := by omega
  have E1 : 2*(b-1)+3=2*b+1 := by omega
  have E2 : 2*(c-1)+2=2*c := by omega
  have E3 : 2*(d+1)+1=2*d+3 := by omega
  have E4 : 2*(p-6)+13=2*p+1 := by omega
  simp only [h452Normalize33Frame,h452LateNormalizeFold,E0,E1,E2,E3,E4,oddRelayFeed]

/-- U[366] feeds startup, U[367] is the extracted g, and U[368]
is the first Tall/Short d control. The number of advances is one
less than the number of counted-model deposits. -/
theorem h452LateGapAdvanceLength (j : Nat) (U : List Nat)
    (J : 3≤j) (L : U.length=j+366) :
    let S := U.drop 369
    let W := S.map (fun v => v+1)++[0]
    W.length=j-2 ∧ W.length+1=j-1 := by
  simp only [List.length_append,List.length_map,List.length_singleton,List.length_drop,L]
  omega

theorem h452LateGapFirstSweepBudget (w : Nat) (R : List Nat)
    (B : ClockBudget (192*4^(w+1)-4) R) :
    ClockBudget (h452Normalize33Reserve w) R := by
  have E := h452Normalize33ReserveClosed w
  have P : 1≤(4:Nat)^w := Nat.one_le_pow _ _ (by decide)
  exact clockBudgetMono (by rw [Nat.pow_succ]; omega) _ B

/-- The last five advances determine every outgoing control,
independently of the earlier left words and the right budget. -/
theorem h452LateLastFiveControls (X : H452Normalize33Tape) (L : List Nat)
    (t u v w : Nat) :
    let Y := h452Normalize33Result X (L++[t,u,v,w,0])
    Y.a=u-2 ∧ Y.b=v-1 ∧ Y.c=w-1 ∧ Y.d=0 ∧ Y.p=t-8 := by
  let Z := h452Normalize33Result X L
  have E := h452Normalize33ResultSnoc X (L++[t,u,v,w]) 0
  have E1 := h452Normalize33ResultSnoc X (L++[t,u,v]) w
  have E2 := h452Normalize33ResultSnoc X (L++[t,u]) v
  have E3 := h452Normalize33ResultSnoc X (L++[t]) u
  have E4 := h452Normalize33ResultSnoc X L t
  simp only [List.append_assoc,List.cons_append,List.nil_append] at E E1 E2 E3 E4
  dsimp only
  simp only [E,E1,E2,E3,E4,h452Normalize33Advance]
  simp only [Nat.sub_sub,Nat.reduceAdd,and_true]

/-- The extra advance-free final deposit is the reason each preceding
deposit pays at age i+1, not age i, in the intermediate vector. -/
theorem h452LateGapFirstTailCredit (i a : Nat)
    (Paid : 192*4^(i+1)-2≤2*a) :
    254*4^i+1≤2*a+1-h452Normalize33Reserve i := by
  have E := h452Normalize33ReserveClosed i
  have P : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
  rw [Nat.pow_succ] at Paid
  omega

theorem h452LateGapFirstOldCredit (w : Nat) (R : List Nat)
    (B : ClockBudget (192*4^(w+1)-4) R) :
    ClockBudget (254*4^w) (clockSweep (h452Normalize33Reserve w) R) := by
  have P : 1≤(4:Nat)^w := Nat.one_le_pow _ _ (by decide)
  have E := h452Normalize33ReserveClosed w
  have Low : h452Normalize33Reserve w+254*4^w≤192*4^(w+1)-4 := by
    rw [Nat.pow_succ]
    omega
  apply clockBudgetSweep _ _ _ _ (clockBudgetMono Low R B)
  omega

theorem h452LateFirstEndControls (X : H452Normalize33Tape) (L : List Nat)
    (t u v w : Nat) (T : 129≤t) (U : 33≤u) (V : 9≤v) (W : 2≤w)
    (R : ClockBudget 1016 (h452Normalize33Result X (L++[t,u,v,w,0])).R)
    (N : (h452Normalize33Result X (L++[t,u,v,w,0])).R≠[]) :
    let Y := h452Normalize33Result X (L++[t,u,v,w,0])
    Y.a=(u-32)+30 ∧ Y.b=(v-9)+8 ∧ Y.c=(w-2)+1 ∧ Y.d=0 ∧
      1≤u-32 ∧ 121≤Y.p ∧ ClockBudget 1016 Y.R ∧ Y.R≠[] := by
  have H := h452LateLastFiveControls X L t u v w
  dsimp only at H ⊢
  obtain ⟨A,B,C,D,P⟩ := H
  exact ⟨by omega,by omega,by omega,D,by omega,by omega,R,N⟩

theorem h452LateAgeLength (i : Nat) (P : List Nat) :
    (h452Normalize33Age i P).length=P.length := by
  induction P generalizing i with
  | nil => rfl
  | cons h P ih => simp only [h452Normalize33Age,List.length_cons,ih]

theorem h452LateAgeAt (j i : Nat) (P : List Nat) (I : i<P.length) :
    (h452Normalize33Age j P)[i]'(by rwa [h452LateAgeLength]) =
      P[i]-h452Normalize33Reserve (j+i) := by
  induction P generalizing i j with
  | nil => simp at I
  | cons h P ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have A := ih (j+1) i (by simp only [List.length_cons] at I; omega)
      simpa only [h452Normalize33Age,List.getElem_cons_succ,show j+(i+1)=j+1+i by omega] using A

private theorem h452LateWritesLength (a b c d : Nat) (W : List Nat) :
    (h452Normalize33Writes a b c d W).length=W.length := by
  induction W generalizing a b c d with
  | nil => rfl
  | cons h W ih => simp only [h452Normalize33Writes,List.length_cons,ih]

/-- After the preliminary sweep, the Join theorem's 1016 bill is
paid by the old right reserve and every indexed deposited width. -/
theorem h452LateSingleTailBudget (X : H452Normalize33Tape) (W : List Nat)
    (N : X.R≠[]) (P : h452Normalize33LeftPaid X.a X.b X.c X.d W)
    (B : ClockBudget (258*4^W.length-4) ((2*X.p+13)::X.R))
    (Pays : let D := (h452Normalize33Writes X.a X.b X.c X.d W).reverse
      ∀ (i : Nat) (I : i<D.length), D[i]%2=1 ∧ 258*4^i-3≤D[i]):
    let Y := h452Normalize33Result X W
    ClockBudget 1016 Y.R ∧ Y.R≠[] := by
  let D := (h452Normalize33Writes X.a X.b X.c X.d W).reverse
  let A := h452Normalize33Age 0 D
  let R := clockSweep (h452Normalize33Reserve W.length) ((2*X.p+13)::X.R)
  have DL : D.length=W.length := by
    simp only [D,List.length_reverse,h452LateWritesLength]
  have AL : A.length=W.length := (h452LateAgeLength 0 D).trans DL
  have LR : R.length=X.R.length+1 := by simp [R,clockSweep_length]
  have RN : R≠[] := by intro F; simp [F] at LR
  have E := h452Normalize33ReserveClosed W.length
  have B0 : ClockBudget (254*4^W.length) R := by
    have H : h452Normalize33Reserve W.length+254*4^W.length≤258*4^W.length-4 := by omega
    exact clockBudgetSweep _ _ _ (by omega) (clockBudgetMono H _ B)
  have BP : ClockBudget (254*4^A.length) R := by rwa [AL]
  have AP (i : Nat) (I : i<A.length) : A[i]%2=1 ∧ 254*4^i+1≤A[i] := by
    have ID : i<D.length := by omega
    have H := h452LateAgeAt 0 i D ID
    rw [Nat.zero_add] at H
    change A[i]=_ at H
    have Q : D[i]%2=1 ∧ 258*4^i-3≤D[i] := Pays i ID
    have E := h452Normalize33ReserveClosed i
    have F : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
    have Even : h452Normalize33Reserve i%2=0 := by omega
    omega
  have BA := h452LateClockBudgetAppend 254 A R RN BP AP
  let Y := h452Normalize33Result X W
  have E := h452Normalize33Vector X W N P
  change (2*Y.p+13)::Y.R=A++R at E
  rw [←E] at BA
  have LN := congrArg List.length E
  have NY : Y.R≠[] := by
    intro I
    have NX : 0<X.R.length := List.length_pos_iff.mpr N
    simp only [I,List.length_cons,List.length_nil,List.length_append,AL,LR] at LN
    omega
  cases S : Y.R with
  | nil => exact (NY S).elim
  | cons h T =>
    rw [S] at BA
    exact ⟨S ▸ BA.2.2,NY⟩

theorem h452LateFirstTailBudget (X : H452Normalize33Tape) (W : List Nat)
    (N : X.R≠[]) (P : h452Normalize33LeftPaid X.a X.b X.c X.d W)
    (B : ClockBudget (192*4^(W.length+1)-4) ((2*X.p+13)::X.R))
    (Pays : let D := (h452Normalize33Writes X.a X.b X.c X.d W).reverse
      ∀ (i : Nat) (I : i<D.length), D[i]%2=1 ∧ 192*4^(i+1)-1≤D[i]):
    let Y := h452Normalize33Result X W
    ClockBudget 1016 Y.R ∧ Y.R≠[] := by
  apply h452LateSingleTailBudget X W N P
  · have F : 1≤(4:Nat)^W.length := Nat.one_le_pow _ _ (by decide)
    exact clockBudgetMono (by rw [Nat.pow_succ]; omega) _ B
  · intro D i I
    have H : D[i]%2=1 ∧ 192*4^(i+1)-1≤D[i] := Pays i I
    have F : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
    rw [Nat.pow_succ] at H
    exact ⟨H.1,by omega⟩

/-- The first full sweep and reversal on a funded late frame. The
return list is exact; it is not asserted to fund either next round. -/
theorem bH452LateFundedFrameThroughFirstEmpty {n : Nat}
    (X : H452Normalize33Tape) (L : List Nat) (t u v w : Nat)
    (T : 129≤t) (U : 33≤u) (V : 9≤v) (W : 2≤w)
    (N : X.R≠[]) (P : h452Normalize33LeftPaid X.a X.b X.c X.d (L++[t,u,v,w,0]))
    (B : ClockBudget (258*4^(L++[t,u,v,w,0]).length-4) ((2*X.p+13)::X.R))
    (Pays : let D := (h452Normalize33Writes X.a X.b X.c X.d (L++[t,u,v,w,0])).reverse
      ∀ (i : Nat) (I : i<D.length), D[i]%2=1 ∧ 258*4^i-3≤D[i])
    (H : MacroAt n (h452Normalize33Frame X (L++[t,u,v,w,0]) [(.O,1)])) :
    let S := L++[t,u,v,w,0]
    let Y := h452Normalize33Result X S
    let V := (2*(u-32)+1)::clockSweep 240 ((2*Y.p+1)::clockSweep 48 Y.R)
    ∃ dt, dt+S.length+72*4^X.R.length=72*4^(X.R.length+S.length) ∧
      MacroAt (n+dt+(coreCount Y.R.length+shortCount (Y.R.length+1)+31)+
        (1080*4^(Y.R.length+1)+14)+7*(Y.R.length+3))
        ⟨.mAR,(.O,0)::(.Z,0)::NormalizeTurn.h452PostBandTurnStack
          (((v-9)::V.map (fun v => (v-3)/2)).reverse)
          [(.W,2*(w-2)+1),(.Z,1),(.W,1),(.O,1)],[]⟩ := by
  let S := L++[t,u,v,w,0]
  have Bud := h452LateSingleTailBudget X S N P B Pays
  have E := h452Normalize33ReserveClosed S.length
  change ClockBudget (258*4^S.length-4) ((2*X.p+13)::X.R) at B
  have B0 : ClockBudget (h452Normalize33Reserve S.length) ((2*X.p+13)::X.R) :=
    clockBudgetMono (by omega) _ B
  exact bH452NormalizeSweepThroughEmpty X S (w-2) (v-9) (u-32)
    (h452Normalize33GuardsOfReserve X S N B0 P)
    (h452LateFirstEndControls X L t u v w T U V W Bud.1 Bud.2) H

#print axioms bH452LateFundedFrameThroughFirstEmpty
#print axioms h452LateSingleTailBudget
#print axioms h452LateFirstTailBudget
#print axioms h452LateGapFirstTailCredit
#print axioms h452LateGapFirstOldCredit
#print axioms h452LateFirstEndControls
#print axioms h452LateLastFiveControls
#print axioms h452LateGapAdvanceLength
#print axioms h452LateGapFirstSweepBudget
#print axioms h452LateGapFrameExact
end BB6.H452
