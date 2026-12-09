import H452NextLateW2
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
private theorem h452LateWritesLengthW2 (a b c d : Nat) (W : List Nat) :
    (h452Normalize33Writes a b c d W).length=W.length := by
  induction W generalizing a b c d with
  | nil => rfl
  | cons h W ih => simp only [h452Normalize33Writes,List.length_cons,ih]

/-- After the preliminary sweep, the Join theorem's 1008 bill is
paid by the old right reserve and every indexed deposited width. -/
theorem h452LateW2TailBudget (X : H452Normalize33Tape) (W : List Nat)
    (N : X.R≠[]) (P : h452Normalize33LeftPaid X.a X.b X.c X.d W)
    (B : ClockBudget (256*4^W.length-4) ((2*X.p+13)::X.R))
    (Pays : let D := (h452Normalize33Writes X.a X.b X.c X.d W).reverse
      ∀ (i : Nat) (I : i<D.length), D[i]%2=1 ∧ 256*4^i-3≤D[i]):
    let Y := h452Normalize33Result X W
    ClockBudget 1008 Y.R ∧ Y.R≠[] := by
  let D := (h452Normalize33Writes X.a X.b X.c X.d W).reverse
  let A := h452Normalize33Age 0 D
  let R := clockSweep (h452Normalize33Reserve W.length) ((2*X.p+13)::X.R)
  have DL : D.length=W.length := by
    simp only [D,List.length_reverse,h452LateWritesLengthW2]
  have AL : A.length=W.length := (h452LateAgeLength 0 D).trans DL
  have LR : R.length=X.R.length+1 := by simp [R,clockSweep_length]
  have RN : R≠[] := by intro F; simp [F] at LR
  have E := h452Normalize33ReserveClosed W.length
  have B0 : ClockBudget (252*4^W.length) R := by
    have H : h452Normalize33Reserve W.length+252*4^W.length≤256*4^W.length-4 := by omega
    exact clockBudgetSweep _ _ _ (by omega) (clockBudgetMono H _ B)
  have BP : ClockBudget (252*4^A.length) R := by rwa [AL]
  have AP (i : Nat) (I : i<A.length) : A[i]%2=1 ∧ 252*4^i+1≤A[i] := by
    have ID : i<D.length := by omega
    have H := h452LateAgeAt 0 i D ID
    rw [Nat.zero_add] at H
    change A[i]=_ at H
    have Q : D[i]%2=1 ∧ 256*4^i-3≤D[i] := Pays i ID
    have E := h452Normalize33ReserveClosed i
    have F : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
    have Even : h452Normalize33Reserve i%2=0 := by omega
    omega
  have BA := h452LateClockBudgetAppend 252 A R RN BP AP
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


/-- Same exact sweep, but permit the penultimate right width to finish
at W2. The ordinary connector's extra eight units are not necessary. -/
theorem bH452LateW2SweepThroughEmpty {n : Nat}
    (X : H452Normalize33Tape) (L : List Nat) (t u v w : Nat)
    (T : 128≤t) (U : 32≤u) (V : 9≤v) (W : 2≤w)
    (N : X.R≠[]) (P : h452Normalize33LeftPaid X.a X.b X.c X.d (L++[t,u,v,w,0]))
    (B : ClockBudget (256*4^(L++[t,u,v,w,0]).length-4) ((2*X.p+13)::X.R))
    (Pays : let D := (h452Normalize33Writes X.a X.b X.c X.d (L++[t,u,v,w,0])).reverse
      ∀ (i : Nat) (I : i<D.length), D[i]%2=1 ∧ 256*4^i-3≤D[i])
    (H : MacroAt n (h452Normalize33Frame X (L++[t,u,v,w,0]) [(.O,1)])) :
    let S := L++[t,u,v,w,0]
    let Y := h452Normalize33Result X S
    let V := (2*(u-32)+1)::clockSweep 240 ((2*Y.p+1)::clockSweep 48 Y.R)
    ∃ dt, dt+S.length+72*4^X.R.length=72*4^(X.R.length+S.length) ∧
      MacroAt (n+dt+(coreCount Y.R.length+shortCount (Y.R.length+1)+31)+
        (1080*4^(Y.R.length+1)+14)+7*(Y.R.length+3))
        ⟨.mAR,(.O,0)::(.Z,0)::h452LateWideTurnStack
          (((v-8)::V.map (fun v => (v-1)/2)).reverse)
          [(.W,2*(w-2)+1),(.Z,1),(.W,1),(.O,1)],[]⟩ := by
  let S := L++[t,u,v,w,0]
  let Y := h452Normalize33Result X S
  have E := h452Normalize33ReserveClosed S.length
  change ClockBudget (256*4^S.length-4) ((2*X.p+13)::X.R) at B
  have B0 : ClockBudget (h452Normalize33Reserve S.length) ((2*X.p+13)::X.R) :=
    clockBudgetMono (by omega) _ B
  obtain ⟨BU,NY⟩ := h452LateW2TailBudget X S N P B Pays
  have G := h452Normalize33GuardsOfReserve X S N B0 P
  obtain ⟨d,C,At⟩ := bH452NormalizeTallShortSweep X S [(.O,1)] G H
  have D := h452LateLastFiveControls X L t u v w
  change Y.a=u-2 ∧ Y.b=v-1 ∧ Y.c=w-1 ∧ Y.d=0 ∧ Y.p=t-8 at D
  obtain ⟨A0,B1,C1,D0,P0⟩ := D
  have F := bH452NormalizeTallShort33 Y.a Y.b Y.c Y.d Y.p Y.R [(.O,1)] NY
    (clockBudgetMono (by decide : 48≤1008) _ BU) At
  let R := (2*Y.p+1)::clockSweep 48 Y.R
  have TR : ClockBudget 960 (clockSweep 48 Y.R) := clockBudgetSweep 48 960 Y.R (by decide) BU
  have NR : clockSweep 48 Y.R≠[] := by
    intro I
    have H := clockSweep_length 48 Y.R
    simp only [I,List.length_nil] at H
    exact NY (List.length_eq_zero_iff.mp H.symm)
  have BR : ClockBudget 240 R := by
    cases E : clockSweep 48 Y.R with
    | nil => exact (NR E).elim
    | cons h Rt =>
      change ClockBudget 240 ((2*Y.p+1)::clockSweep 48 Y.R)
      rw [E]
      exact ⟨by omega,by omega,E ▸ TR⟩
  have E0 : 2*Y.b+2=2*(v-9)+18 := by omega
  have E1 : 2*Y.c+3=2*(w-2)+5 := by omega
  have E2 : 2*Y.d=0 := by omega
  have E3 : 2*Y.a+1=2*(u-32)+61 := by omega
  have K := bH452LateEndOfSweepThroughTurnAny (v-9) (w-2) (u-32) R (by simp [R]) BR
    (by simpa only [E0,E1,E2,E3,R] using F)
  refine ⟨d,C,?_⟩
  have E4 : v-9+1=v-8 := by omega
  simpa only [E4,R,List.length_cons,clockSweep_length,Nat.add_assoc,Nat.reduceAdd] using K

/-- From the last restart's exact two-width right packet and explicitly
funded left tape, the W2 reversal takes the shorter donor connector. -/
theorem bH452LateThirdFrameToDonor {n : Nat}
    (X : H452Normalize33Tape) (L : List Nat) (t u v w : Nat)
    (T : 128≤t) (U : 32≤u) (V : 9≤v) (W : 2≤w)
    (Right : (2*X.p+13)::X.R=[256*4^(L++[t,u,v,w,0]).length-3,17])
    (P : h452Normalize33LeftPaid X.a X.b X.c X.d (L++[t,u,v,w,0]))
    (Pays : let D := (h452Normalize33Writes X.a X.b X.c X.d (L++[t,u,v,w,0])).reverse
      ∀ (i : Nat) (I : i<D.length), D[i]%2=1 ∧ 256*4^i-3≤D[i])
    (H : MacroAt n (h452Normalize33Frame X (L++[t,u,v,w,0]) [(.O,1)])) :
    let S := L++[t,u,v,w,0]
    let Y := h452Normalize33Result X S
    let D := (h452Normalize33Writes X.a X.b X.c X.d S).reverse
    let A := sweepOlderPrefix 252 (h452Normalize33Age 0 D)
    let C := ((v-8)::((2*(u-32)+1)::A).map (fun x => (x-1)/2)).reverse
    ∃ (dt c : Nat) (tail : List Nat), C=c::tail ∧
      dt+S.length+72*4^X.R.length=72*4^(X.R.length+S.length) ∧
      MacroAt (n+dt+(coreCount Y.R.length+shortCount (Y.R.length+1)+31)+
        (1080*4^(Y.R.length+1)+14)+7*(Y.R.length+3)+183)
        ⟨.mEL,(.O,2)::(.W,2*c)::(.Z,1)::h452LateWideTurnStack tail
          [(.W,2*(w-2)+1),(.Z,1),(.W,1),(.O,1)],
          [(.W,1),(.O,1),(.W,1024*4^S.length-1),(.O,1),(.W,9)]⟩ := by
  let S := L++[t,u,v,w,0]
  let Y := h452Normalize33Result X S
  let D := (h452Normalize33Writes X.a X.b X.c X.d S).reverse
  let A := sweepOlderPrefix 252 (h452Normalize33Age 0 D)
  let C := ((v-8)::((2*(u-32)+1)::A).map (fun x => (x-1)/2)).reverse
  change (2*X.p+13)::X.R=[256*4^S.length-3,17] at Right
  have N : X.R≠[] := by
    have E := (List.cons.inj Right).2
    simp [E]
  have Pos : 1≤(4:Nat)^S.length := Nat.one_le_pow _ _ (by decide)
  have Budget : ClockBudget (256*4^S.length-4) ((2*X.p+13)::X.R) := by
    rw [Right]
    change (256*4^S.length-3)%2=1 ∧ 256*4^S.length-4+1≤256*4^S.length-3 ∧ 17%2=1
    omega
  obtain ⟨d,Time,At⟩ := bH452LateW2SweepThroughEmpty X L t u v w T U V W N P Budget Pays H
  have Vec := (h452LateFinishFirstVector X S N P).1
  change clockSweep 240 ((2*Y.p+1)::clockSweep 48 Y.R)=
    A++clockSweep (64*4^(S.length+1)-4) ((2*X.p+13)::X.R) at Vec
  have Bill : 64*(4:Nat)^(S.length+1)=256*4^S.length := by
    rw [Nat.pow_succ]
    omega
  rw [Right,Bill,(h452LateThirdOldWidths S.length).1] at Vec
  have Map :
      ((v-8)::((2*(u-32)+1)::clockSweep 240 ((2*Y.p+1)::clockSweep 48 Y.R)).map
        (fun x => (x-1)/2)).reverse=(512*4^S.length)::0::C := by
    rw [Vec]
    simp only [C,List.map_cons,List.map_append,List.map_nil,List.reverse_cons,List.reverse_append,
      List.reverse_nil,List.nil_append,List.singleton_append]
    have K : (1024*(4:Nat)^S.length+1-1)/2=512*4^S.length := by omega
    rw [K]
    rfl
  change MacroAt _ ⟨.mAR,(.O,0)::(.Z,0)::h452LateWideTurnStack
    (((v-8)::((2*(u-32)+1)::clockSweep 240 ((2*Y.p+1)::clockSweep 48 Y.R)).map
      (fun x => (x-1)/2)).reverse)
    [(.W,2*(w-2)+1),(.Z,1),(.W,1),(.O,1)],[]⟩ at At
  rw [Map] at At
  cases EC : C with
  | nil =>
    have E := congrArg List.length EC
    simp [C] at E
  | cons c tail =>
    rw [EC] at At
    let Q := 512*4^S.length-2
    have E0 : 2*Q+5=2*(512*4^S.length)+1 := by dsimp [Q]; omega
    have E1 : 2*Q+3=1024*4^S.length-1 := by dsimp [Q]; omega
    have K := bH452NormalizeEmptyThroughDonor Q c
      ((.Z,1)::h452LateWideTurnStack tail [(.W,2*(w-2)+1),(.Z,1),(.W,1),(.O,1)])
      (by simpa only [E0,h452LateWideTurnStack,List.foldr_cons,Nat.mul_zero,Nat.zero_add] using At)
    exact ⟨d,c,tail,EC,Time,by simpa only [E1] using K⟩

#print axioms bH452LateThirdFrameToDonor
#print axioms h452LateW2TailBudget
#print axioms bH452LateW2SweepThroughEmpty
end BB6.H452
