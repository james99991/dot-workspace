import CalibratedD2Peel
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 6000000
private theorem h452Normalize33AgeSnoc (i v : Nat) (V : List Nat) :
    h452Normalize33Age i (V++[v]) =
      h452Normalize33Age i V++[v-h452Normalize33Reserve (i+V.length)] := by
  induction V generalizing i with
  | nil => simp [h452Normalize33Age]
  | cons h V ih =>
    simp only [List.cons_append,h452Normalize33Age,ih,List.length_cons]
    rw [show i+1+V.length=i+(V.length+1) by omega]

private theorem h452Normalize33WritesLength (a b c d : Nat) (W : List Nat) :
    (h452Normalize33Writes a b c d W).length=W.length := by
  induction W generalizing a b c d with
  | nil => rfl
  | cons e W ih => simp only [h452Normalize33Writes,List.length_cons,ih]

private theorem h452NormalizeCutSweepMiddle (j b c : Nat) (A R : List Nat) :
    clockSweep j (A++b::c::R)=sweepOlderPrefix j A++
      (b-j*4^A.length)::clockSweep (4*(j*4^A.length)) (c::R) := by
  induction A generalizing j with
  | nil => simp only [sweepOlderPrefix,List.nil_append,List.length_nil,Nat.pow_zero,Nat.mul_one,clockSweep]
  | cons a A ih =>
    have E : clockSweep j ((a::A)++b::c::R)=(a-j)::clockSweep (4*j) (A++b::c::R) := by
      cases A <;> rfl
    rw [E,ih]
    simp only [sweepOlderPrefix,List.length_cons,Nat.pow_succ,List.cons_append]
    rw [show j*(4^A.length*4)=(4*j)*4^A.length by ac_rfl]

section
/-- Each inherited proper terminal word pays the sixteen-unit
geometric peel bill in its original forward position. Reversal
afterwards is only a change of order. -/
theorem h452DepositSweepSnoc (k w : Nat) (V : List Nat) :
    dTwoFloorDepositSweep k (V++[w]) =
      dTwoFloorDepositSweep k V++[w-k*4^V.length] := by
  induction V generalizing k with
  | nil => simp [dTwoFloorDepositSweep]
  | cons a V ih =>
    simp only [List.cons_append,dTwoFloorDepositSweep,ih,List.length_cons,Nat.pow_succ]
    rw [show (4*k)*4^V.length=k*(4^V.length*4) by ac_rfl]

private theorem h452ListSnocInduction {α : Type} {P : List α → Prop}
    (nil : P []) (snoc : ∀ V w, P V → P (V++[w])) (V : List α) : P V := by
  have K : ∀ W : List α, P W.reverse := by
    intro W
    induction W with
    | nil => exact nil
    | cons h W ih => rw [List.reverse_cons]; exact snoc _ _ ih
  simpa only [List.reverse_reverse] using K V.reverse

theorem h452SealedDebitOfTerminalProper (u : Nat) (V : List Nat)
    (O : ∀ w∈V, w%2=1 ∧ 3≤w) :
    sealedDebit ((V.reverse.map (fun v => (v-3)/2))++[u-1]) =
      (dTwoFloorDepositSweep 16 V).reverse++[2*u-3] := by
  induction V using h452ListSnocInduction with
  | nil =>
    simp only [List.reverse_nil,List.map_nil,List.nil_append,sealedDebit,dTwoFloorDepositSweep,
      List.cons.injEq,and_true]
    omega
  | snoc V w ih =>
    have K := O w (by simp)
    have OV : ∀ w∈V, w%2=1 ∧ 3≤w := fun h M => O h (by simp [M])
    let A := V.reverse.map (fun v => (v-3)/2)
    have LA : A.length=V.length := by simp [A]
    have HH : 2*((w-3)/2)+3=w := by omega
    rw [h452DepositSweepSnoc,List.reverse_append,List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.map_cons,List.cons_append]
    change sealedDebit (((w-3)/2)::(A++[u-1])) =
      (w-16*4^V.length)::((dTwoFloorDepositSweep 16 V).reverse++[2*u-3])
    cases E : A with
    | nil =>
      have LEN : V.length=0 := by simpa [E] using LA.symm
      have Z : V=[] := List.length_eq_zero_iff.mp LEN
      simp only [Z,E,List.length_nil,Nat.pow_zero,List.nil_append,sealedDebit,
        dTwoFloorDepositSweep,List.reverse_nil,List.cons.injEq,HH,true_and,and_true]
      omega
    | cons h A' =>
      have LEN : A'.length+1=V.length := by rwa [E,List.length_cons] at LA
      have IH := ih OV
      change sealedDebit (A++[u-1])=_ at IH
      rw [E] at IH
      simp only [List.cons_append,sealedDebit,List.length_append,List.length_cons,List.length_nil,
        HH,LEN,List.cons.injEq,true_and]
      exact IH

#print axioms h452DepositSweepSnoc
#print axioms h452SealedDebitOfTerminalProper
end
section
theorem h452FirstPeelLayoutForward (u x : Nat) (V : List Nat)
    (N : 2≤V.length) (O : ∀ w∈V, w%2=1 ∧ 3≤w) :
    let m := V.length-1
    h452FirstPeelLayout u (V++[x]) =
      [256*4^m+1,(x-2)-(64*4^m-2)]++
      (dTwoFloorDepositSweep 16 V).reverse++[2*u-3] := by
  have K : 2≤V.reverse.length := by simpa only [List.length_reverse] using N
  cases E : V.reverse with
  | nil => simp [E] at K
  | cons y S =>
    cases S with
    | nil => simp [E] at K
    | cons z S =>
      have LEN := congrArg List.length E
      simp only [List.length_reverse,List.length_cons] at LEN
      have Q : ((S.map (fun v => (v-3)/2))++[u-1]).length=V.length-1 := by
        simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
        omega
      have D := h452SealedDebitOfTerminalProper u V O
      rw [E] at D
      simp only [List.map_cons,List.cons_append] at D
      rw [h452FirstPeelLayout,List.reverse_append,E]
      simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
      rw [D,Q]
#print axioms h452FirstPeelLayoutForward
end
section
/-- Removing the queued first five words exposes the paid forward
terminal proper prefix in reverse. The four final half-counts are
therefore the three earliest terminal deposits and the left anchor. -/
theorem h452FirstPeelLayoutDropFive (u x a b c : Nat) (R : List Nat)
    (L : 3≤R.length) (O : ∀ w∈a::b::c::R, w%2=1 ∧ 3≤w) (U : 2≤u) :
    let V := (dTwoFloorDepositSweep 1024 R).reverse.drop 3
    ((h452FirstPeelLayout u (a::b::c::R++[x])).drop 5).map (fun v => (v-1)/2) =
      V.map (fun v => (v-1)/2)++[(c-257)/2,(b-65)/2,(a-17)/2,u-2] := by
  let V := dTwoFloorDepositSweep 1024 R
  have LR : ∀ (k : Nat) (A : List Nat), (dTwoFloorDepositSweep k A).length=A.length := by
    intro k A
    induction A generalizing k with
    | nil => rfl
    | cons h A ih => simp [dTwoFloorDepositSweep,ih]
  have LV : 3≤V.reverse.length := by simpa only [V,List.length_reverse,LR] using L
  have LN : 2≤(a::b::c::R).length := by simp
  change ((h452FirstPeelLayout u ((a::b::c::R)++[x])).drop 5).map (fun v => (v-1)/2)=_
  rw [h452FirstPeelLayoutForward u x (a::b::c::R) LN O]
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.drop_succ_cons,
    dTwoFloorDepositSweep,Nat.reduceMul,List.reverse_cons]
  change ((V.reverse++[c-256,b-64,a-16,2*u-3]).drop 3).map (fun v => (v-1)/2)=_
  rw [List.drop_append_of_le_length LV]
  dsimp only [V]
  simp only [List.map_append,List.map_cons,List.map_nil,List.append_right_inj,List.cons.injEq,and_true]
  omega

#print axioms h452FirstPeelLayoutDropFive
end
section
theorem h452DepositSweepsRetainBudget (k q : Nat) (A : List Nat)
    (J : k%2=0) (B : dTwoFloorDepositBudget (k+q) A) :
    dTwoFloorDepositBudget q (dTwoFloorDepositSweep k A) := by
  induction A generalizing k q with
  | nil => trivial
  | cons a A ih =>
    obtain ⟨O,C,B⟩ := B
    change (a-k)%2=1 ∧ q+1≤a-k ∧ dTwoFloorDepositBudget (4*q) (dTwoFloorDepositSweep (4*k) A)
    refine ⟨by omega,by omega,ih _ _ (by omega) ?_⟩
    rwa [show 4*k+4*q=4*(k+q) by omega]

theorem h452DepositBudgetAt (k : Nat) (A : List Nat)
    (B : dTwoFloorDepositBudget k A) (i : Nat) (I : i<A.length) :
    A[i]%2=1 ∧ k*4^i+1≤A[i] := by
  induction A generalizing k i with
  | nil => simp at I
  | cons a A ih =>
    obtain ⟨O,C,B⟩ := B
    cases i with
    | zero => simpa only [List.getElem_cons_zero,Nat.pow_zero,Nat.mul_one] using And.intro O C
    | succ i =>
      have E : k*4^(i+1)=(4*k)*4^i := by rw [Nat.pow_succ]; ac_rfl
      simpa only [List.getElem_cons_succ,E] using ih (4*k) B i (by simp at I; omega)

theorem h452FirstPeelProperEnvelope32 (V : List Nat) (x : Nat)
    (B : ClockBudget 32 (V++[x])) :
    dTwoFloorDepositBudget 16 (dTwoFloorDepositSweep 16 V) := by
  have P := ((dTwoFloorBudgetPrefix 32 V [x] (by simp)).1 B).1
  exact h452DepositSweepsRetainBudget 16 16 V (by decide) P

#print axioms h452DepositSweepsRetainBudget
#print axioms h452DepositBudgetAt
#print axioms h452FirstPeelProperEnvelope32
end
section
theorem h452NormalizeWordThresholdOfIndex (W : List Nat)
    (H : ∀ (i : Nat) (I : i<W.length), h452Normalize33NeedD (W.length-1-i)≤W[i]) :
    h452Normalize33WordThreshold W := by
  induction W with
  | nil => trivial
  | cons w W ih =>
    refine ⟨?_,ih ?_⟩
    · have P := H 0 (by simp)
      change h452Normalize33NeedD W.length≤w at P
      exact P
    · intro i I
      have P := H (i+1) (by simp only [List.length_cons]; omega)
      have E : (w::W).length-1-(i+1)=W.length-1-i := by
        simp only [List.length_cons]
        omega
      simpa only [E,List.getElem_cons_succ] using P

private theorem h452NormalizeNeedDTwoBound (i : Nat) :
    h452Normalize33NeedD (i+2)≤8*4^i := by
  obtain ⟨_,_,D2,D3,D4⟩ := h452Normalize33NeedDExplicit
  cases i with
  | zero => rw [D2]; decide
  | succ i =>
    cases i with
    | zero => rw [D3]; decide
    | succ i =>
      change h452Normalize33NeedD (i+4)≤8*4^(i+2)
      rw [D4,Nat.pow_add,show (4:Nat)^2=16 by decide]
      omega

theorem h452NormalizeThresholdFromSurvivingTerminal (A : List Nat) (u : Nat)
    (B : dTwoFloorDepositBudget 16 A) (U : 3≤u) :
    h452Normalize33WordThreshold ((A.reverse.map (fun v => (v-1)/2))++[u-2,0]) := by
  apply h452NormalizeWordThresholdOfIndex
  intro i I
  have E : (A.reverse.map (fun v => (v-1)/2)).length=A.length := by simp
  by_cases L : i<A.length
  · have K : A.length-1-i<A.length := by omega
    rw [List.getElem_append_left (by simpa only [E] using L),List.getElem_map,List.getElem_reverse]
    have Q := h452DepositBudgetAt 16 A B (A.length-1-i) K
    have H : ((A.reverse.map (fun v => (v-1)/2))++[u-2,0]).length-1-i=
        (A.length-1-i)+2 := by simp only [List.length_append,E,List.length_cons,List.length_nil]; omega
    rw [H]
    exact Nat.le_trans (h452NormalizeNeedDTwoBound _) (by omega)
  · have P : i=A.length ∨ i=A.length+1 := by
      simp only [List.length_append,E,List.length_cons,List.length_nil] at I
      omega
    rcases P with rfl | rfl
    · rw [List.getElem_append_right (by rw [E]; exact Nat.le_refl _)]
      simp only [List.length_append,E,List.length_cons,List.length_nil,Nat.sub_self,List.getElem_cons_zero]
      have S : A.length+2-1-A.length=1 := by omega
      rw [S,h452Normalize33NeedD]
      change 1≤u-2
      omega
    · rw [List.getElem_append_right (by rw [E]; omega)]
      simp only [List.length_append,E,List.length_cons,List.length_nil,Nat.add_sub_cancel_left,
        List.getElem_cons_succ,List.getElem_cons_zero]
      have S : A.length+2-1-(A.length+1)=0 := by omega
      rw [S,h452Normalize33NeedD]
      exact Nat.le_refl _
#print axioms h452NormalizeWordThresholdOfIndex
#print axioms h452NormalizeThresholdFromSurvivingTerminal
end
section
theorem h452DepositBudgetTake (k : Nat) (A : List Nat) (B : dTwoFloorDepositBudget k A)
    (n : Nat) : dTwoFloorDepositBudget k (A.take n) := by
  induction A generalizing k n with
  | nil => simp [dTwoFloorDepositBudget]
  | cons h A ih =>
    cases n with
    | zero => trivial
    | succ n =>
      exact ⟨B.1,B.2.1,ih _ B.2.2 _⟩

theorem h452NormalizeTerminalLedger32 (u : Nat) (V : List Nat) (x : Nat)
    (U : 3≤u) (L : 3≤V.length) (B : ClockBudget 32 (V++[x])) :
    h452Normalize33WordThreshold
      (((dTwoFloorDepositSweep 16 V).reverse.drop 3).map (fun n => (n-1)/2)++[u-2,0]) := by
  let A := dTwoFloorDepositSweep 16 V
  have K : dTwoFloorDepositBudget 16 A := h452FirstPeelProperEnvelope32 V x B
  have Len : ∀ (k : Nat) (V : List Nat), (dTwoFloorDepositSweep k V).length=V.length := by
    intro k V
    induction V generalizing k with
    | nil => rfl
    | cons h V ih => simp [dTwoFloorDepositSweep,ih]
  have LA : 3≤A.length := by simpa only [A,Len] using L
  let P := A.take (A.length-3)
  have BP : dTwoFloorDepositBudget 16 P := h452DepositBudgetTake 16 A K _
  have E : A.reverse.drop 3=P.reverse := by
    dsimp only [P]
    rw [List.reverse_take]
    have R : A.length-(A.length-3)=3 := by omega
    rw [R]
  change h452Normalize33WordThreshold (((A.reverse.drop 3).map (fun n => (n-1)/2))++[u-2,0])
  rw [E]
  exact h452NormalizeThresholdFromSurvivingTerminal P u BP U
#print axioms h452DepositBudgetTake
#print axioms h452NormalizeTerminalLedger32
end
section
/-- The nonterminal oldest three outgoing widths are the reversed
old terminal head. The last independent width is set by the
original short-chain anchor. -/
theorem h452PeelTerminalBottomBounds32 (a b c u x : Nat) (R : List Nat)
    (B : ClockBudget 32 (a::b::c::R++[x])) (A : 35≤a) (U : 4≤u) :
    let aa := (a-17)/2
    let bb := (b-65)/2
    let cc := (c-257)/2
    96≤cc ∧ 32≤bb ∧ 9≤aa ∧ 2≤u-2 := by
  have H := ((dTwoFloorBudgetPrefix 32 (a::b::c::R) [x] (by simp)).1 B).1
  change a%2=1 ∧ 33≤a ∧ b%2=1 ∧ 129≤b ∧ c%2=1 ∧ 513≤c ∧
    dTwoFloorDepositBudget 2048 R at H
  obtain ⟨_,_,_,B0,_,C0,_⟩ := H
  dsimp only
  exact ⟨by omega,by omega,by omega,by omega⟩
#print axioms h452PeelTerminalBottomBounds32
end
section
theorem h452NormalizeCalibratedInitialNeeds (m : Nat) (C : Nat)
    (M : 881249≤(4:Nat)^m) (C0 : C≤16*4^m) :
    let N := 4^m
    h452Normalize33NeedA (m+5)≤32768*N-512*C-2 ∧
    h452Normalize33NeedB (m+5)≤8192*N+128*C+1391619 ∧
    h452Normalize33NeedC (m+5)≤116736*N+32*C-440626 ∧
    h452Normalize33NeedD (m+5)≤12800*N+8*C-17401 := by
  dsimp only
  simp only [h452Normalize33NeedA,h452Normalize33NeedB,h452Normalize33NeedC,
    h452Normalize33NeedD,Nat.pow_add,show (4:Nat)^4=256 by decide,
    show (4:Nat)^3=64 by decide,show (4:Nat)^2=16 by decide,Nat.pow_one]
  repeat' apply And.intro
  all_goals omega
#print axioms h452NormalizeCalibratedInitialNeeds
end
section
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
private theorem h452PeelOddMapInverse (A : List Nat) (O : ∀ w∈A, w%2=1) :
    (A.map (fun v => (v-1)/2)).map (fun v => 2*v+1)=A := by
  induction A with
  | nil => rfl
  | cons h A ih =>
    have H := O h (by simp)
    have T : ∀ v∈A, v%2=1 := fun v M => O v (by simp [M])
    simp only [List.map_cons,ih T,show 2*((h-1)/2)+1=h by omega]

/-- From a calibrated first-peel tape, the terminal budget 32
and its first word pay every early normalization guard. The
specific left payment ledger is no longer an independent premise. -/
theorem bH452CalibratedPeelThroughSecondCutOfTerminal32 {n : Nat}
    (u a b c x : Nat) (R : List Nat)
    (U : 4≤u) (A0 : 35≤a) (L : 363≤R.length)
    (B : ClockBudget 32 (a::b::c::R++[x]))
    (Odd : ∀ w∈h452FirstPeelLayout u (a::b::c::R++[x]), w%2=1)
    (Head :
      let N := 4^(R.length-3)
      let C := 76250534*4^348
      (h452FirstPeelLayout u (a::b::c::R++[x])).take 5 =
        [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
         233472*N+64*C-881249,25600*N+16*C-34801])
    (H : MacroAt n ⟨.mBR,passWidthStack (h452FirstPeelLayout u (a::b::c::R++[x]))
          [(.W,1),(.O,1)],[(.O,0)]⟩) :
    let k := R.length+3
    let D0 : Nat := 4^(k+1)
    let mark : Nat := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,2*(u-4)+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed (A++[mark,4*D0+1,48*D0+1])⟩ := by
  let V := (dTwoFloorDepositSweep 1024 R).reverse.drop 3
  let A := V.map (fun v => (v-1)/2)
  let v := (c-257)/2
  let w := (b-65)/2
  let z := (a-17)/2
  let y := u-2
  let W := A++[v,w,z,y,0]
  have Len : ∀ (k : Nat) (R : List Nat), (dTwoFloorDepositSweep k R).length=R.length := by
    intro k R
    induction R generalizing k with
    | nil => rfl
    | cons h R ih => simp [dTwoFloorDepositSweep,ih]
  have LA : A.length=R.length-3 := by simp [A,V,Len]
  have KG : 360≤A.length := by rw [LA]; omega
  have LR : 3≤R.length := by omega
  have P := ((dTwoFloorBudgetPrefix 32 (a::b::c::R) [x] (by simp)).1 B).1
  have O1 := dTwoFloorDepositBudgetAll 32 (a::b::c::R) P (by decide)
  have D := h452FirstPeelLayoutDropFive u x a b c R LR O1 (by omega)
  change ((h452FirstPeelLayout u (a::b::c::R++[x])).drop 5).map (fun v => (v-1)/2)=A++[v,w,z,y] at D
  have OB : ∀ w∈(h452FirstPeelLayout u (a::b::c::R++[x])).drop 5, w%2=1 :=
    fun w M => Odd w (List.mem_of_mem_drop M)
  have D' := h452PeelOddMapInverse _ OB
  rw [D] at D'
  have TA := List.take_append_drop 5 (h452FirstPeelLayout u (a::b::c::R++[x]))
  change (h452FirstPeelLayout u (a::b::c::R++[x])).take 5 = _ at Head
  rw [Head,←D'] at TA
  rw [←TA] at H
  have T := h452NormalizeTerminalLedger32 u (a::b::c::R) x (by omega) (by simp) B
  have LV : 3≤(dTwoFloorDepositSweep 1024 R).reverse.length := by simpa only [
    List.length_reverse,Len] using LR
  have F : (dTwoFloorDepositSweep 16 (a::b::c::R)).reverse.drop 3=
      V++[c-256,b-64,a-16] := by
    simp only [dTwoFloorDepositSweep,Nat.reduceMul,List.reverse_cons,List.append_assoc,
      List.cons_append,List.nil_append]
    rw [List.drop_append_of_le_length LV]
  rw [F] at T
  have TW : h452Normalize33WordThreshold W := by
    have H1 : (c-256-1)/2=v := by dsimp only [v]; omega
    have H2 : (b-64-1)/2=w := by dsimp only [w]; omega
    have H3 : (a-16-1)/2=z := by dsimp only [z]; omega
    simpa only [W,A,y,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append,H1,H2,H3] using T
  obtain ⟨V0,W0,X0,Y0⟩ := h452PeelTerminalBottomBounds32 a b c u x R B A0 U
  have P0 : 881249≤(4:Nat)^A.length :=
    Nat.le_trans (by decide : 881249≤(4:Nat)^10)
      (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega))
  have C0 : 76250534*4^348≤16*4^A.length := by
    have E : 76250534*4^348≤16*4^360 := by decide
    exact Nat.le_trans E (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) KG))
  obtain ⟨QA,QB,QC,QD⟩ := h452NormalizeCalibratedInitialNeeds A.length (76250534*4^348) P0 C0
  have Nw : W.length=A.length+5 := by simp [W]
  have Pay := h452Normalize33LedgerOfThreshold _ _ _ _ W (by rw [Nw]; exact QA)
    (by rw [Nw]; exact QB) (by rw [Nw]; exact QC) (by rw [Nw]; exact QD) TW
  have S := bH452NormalizeCalibratedPeelThroughSecondCut A v w z y V0 W0 X0 Y0 KG Pay
    (by simpa only [LA] using H)
  have LK : A.length+6=R.length+3 := by rw [LA]; omega
  have EY : y-2=u-4 := by dsimp only [y]; omega
  simpa only [LK,EY] using S
#print axioms bH452CalibratedPeelThroughSecondCutOfTerminal32
end
section
set_option exponentiation.threshold 4096
/-- The guarded second cut depends on the terminal reserve and
the calibrated tape at the first peel, not on how the middle
of the older terminal packet is represented. -/
theorem bH452SecondCutOfCalibratedTerminal32 {n : Nat}
    (j u : Nat) (cS : List Nat)
    (U : 4≤u) (L : cS.length=j+367)
    (B : ClockBudget 32 cS) (Top : 35≤cS.head?.getD 0)
    (Odd : ∀ w∈h452FirstPeelLayout u cS, w%2=1)
    (Head :
      let N := 4^(j+360)
      let C := 76250534*4^348
      (h452FirstPeelLayout u cS).take 5 =
        [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
         233472*N+64*C-881249,25600*N+16*C-34801])
    (H : MacroAt n ⟨.mBR,passWidthStack (h452FirstPeelLayout u cS)
          [(.W,1),(.O,1)],[(.O,0)]⟩) :
    let k := j+366
    let D0 : Nat := 4^(k+1)
    let mark : Nat := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,2*(u-4)+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed (A++[mark,4*D0+1,48*D0+1])⟩ := by
  rcases List.eq_nil_or_concat cS with E | ⟨V,x,E⟩
  · simp [E] at L
  · rw [List.concat_eq_append] at E
    have VL := congrArg List.length E
    simp only [L,List.length_append,List.length_cons,List.length_nil] at VL
    cases V with
    | nil => simp at VL
    | cons a V =>
      cases V with
      | nil => simp at VL
      | cons b V =>
        cases V with
        | nil => simp at VL
        | cons c R =>
          have RL : R.length=j+363 := by
            simp only [List.length_cons] at VL
            omega
          rw [E] at B Top Odd Head H
          have HA : 35≤a := by simpa only [List.cons_append,List.head?_cons,Option.getD_some] using Top
          have K : R.length-3=j+360 := by omega
          have Head' :
              let N := 4^(R.length-3)
              let C := 76250534*4^348
              (h452FirstPeelLayout u (a::b::c::R++[x])).take 5 =
                [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
                  233472*N+64*C-881249,25600*N+16*C-34801] := by
            simpa only [K] using Head
          have O := bH452CalibratedPeelThroughSecondCutOfTerminal32 u a b c x R U HA (by omega) B Odd Head' H
          simpa only [show R.length+3=j+366 by omega] using O
#print axioms bH452SecondCutOfCalibratedTerminal32
end
section
set_option exponentiation.threshold 4096
/-- Reach the marked second cut directly from reset seven.
On this branch all intervening execution guards are supplied
by two raw geometrically bounded packets and inherited anchors. -/
theorem bH452LaterBuriedResetSevenThroughMarkedSecondCut {n : Nat}
    (j m a p q f u b0 b1 b2 b3 : Nat) (U P Q : List Nat)
    (W : 3*m+76250530=136*4^(j+14)) (LU : U.length=j+361) (LP : P.length=j+12)
    (Real : (peelDonors p q (b0::b1::b2::b3::U)).reverse=P++(m-44*4^(j+14)-3)::Q)
    (PRaw : dTwoFloorDepositBudget 192 P)
    (QRaw : dTwoFloorDepositBudget (64*4^(j+13)-28) Q)
    (A0 : 2*a+3=64*4^(b0::b1::b2::b3::U).length+2783241)
    (P0 : 2*p+3=61440*4^U.length-881249)
    (Q0 : 2*q+3=7168*4^U.length-34801)
    (B0 : 2*b0+3=2304*4^U.length-317)
    (B1 : 2*b1+3=64*4^U.length-25)
    (End : peelEnd p q (b0::b1::b2::b3::U)=(f,u+1)) (F : 24≤f) (UP : 4≤u) (Ju : 1≤j)
    (H : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
         peelLeft [(.Z,1),(.W,1),(.O,1)] (b0::b1::b2::b3::U),[(.O,0)]⟩) :
    let k := j+366
    let D0 : Nat := 4^(k+1)
    let mark : Nat := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,2*(u-4)+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed (A++[mark,4*D0+1,48*D0+1])⟩ := by
  obtain ⟨t,cS,Pos,Len,B32,Top,Head,Odd,At⟩ := bH452LaterBuriedResetSevenToCalibratedPeel32
    j m a p q f u b0 b1 b2 b3 U P Q W LU LP Real PRaw QRaw A0 P0 Q0 B0 B1 End F UP Ju H
  obtain ⟨r,A,Pos',AL,Out⟩ := bH452SecondCutOfCalibratedTerminal32 j u cS UP Len B32 Top Odd Head At
  exact ⟨r,A,by omega,AL,Out⟩

#print axioms bH452LaterBuriedResetSevenThroughMarkedSecondCut
end
section
/-- Look ahead four shifts. Each currently visible half-count and
each future input word has an independent geometric threshold. -/
def h452Normalize33NeedA252 : Nat → Nat
  | 0 => 0
  | k+1 => 128*4^k-2
def h452Normalize33NeedB252 : Nat → Nat
  | 0 => 0
  | k+1 => 1+h452Normalize33NeedA252 k
def h452Normalize33NeedC252 : Nat → Nat
  | 0 => 0
  | k+1 => h452Normalize33NeedB252 k
def h452Normalize33NeedD252 : Nat → Nat
  | 0 => 0
  | k+1 => 1+h452Normalize33NeedC252 k
def h452Normalize33WordThreshold252 : List Nat → Prop
  | [] => True
  | h::W => h452Normalize33NeedD252 W.length≤h ∧ h452Normalize33WordThreshold252 W

theorem h452Normalize33LedgerOfThreshold252 (a b c d : Nat) (W : List Nat)
    (A : h452Normalize33NeedA252 W.length≤a) (B : h452Normalize33NeedB252 W.length≤b)
    (C : h452Normalize33NeedC252 W.length≤c) (D : h452Normalize33NeedD252 W.length≤d)
    (T : h452Normalize33WordThreshold252 W) :
    h452Normalize33LeftPaidTo 252 a b c d W := by
  induction W generalizing a b c d with
  | nil => trivial
  | cons e W ih =>
    obtain ⟨H,T⟩ := T
    simp only [List.length_cons,h452Normalize33NeedA252] at A
    simp only [List.length_cons,h452Normalize33NeedB252] at B
    simp only [List.length_cons,h452Normalize33NeedC252] at C
    simp only [List.length_cons,h452Normalize33NeedD252] at D
    have N : 1≤(4:Nat)^W.length := Nat.one_le_pow _ _ (by decide)
    have P := h452Normalize33ReserveClosed W.length
    exact ⟨by omega,by omega,by omega,by omega,ih _ _ _ _ (by omega) C (by omega) H T⟩

theorem h452Normalize33NeedD252Explicit :
    h452Normalize33NeedD252 0=0 ∧ h452Normalize33NeedD252 1=1 ∧ h452Normalize33NeedD252 2=1 ∧
    h452Normalize33NeedD252 3=2 ∧ ∀ k, h452Normalize33NeedD252 (k+4)=128*4^k := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro k
  simp only [h452Normalize33NeedD252,h452Normalize33NeedC252,h452Normalize33NeedB252,h452Normalize33NeedA252]
  have N : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
  omega

#print axioms h452Normalize33LedgerOfThreshold252
#print axioms h452Normalize33NeedD252Explicit
end
section
theorem h452NormalizeWordThresholdOfIndex252 (W : List Nat)
    (H : ∀ (i : Nat) (I : i<W.length), h452Normalize33NeedD252 (W.length-1-i)≤W[i]) :
    h452Normalize33WordThreshold252 W := by
  induction W with
  | nil => trivial
  | cons w W ih =>
    refine ⟨?_,ih ?_⟩
    · have P := H 0 (by simp)
      change h452Normalize33NeedD252 W.length≤w at P
      exact P
    · intro i I
      have P := H (i+1) (by simp only [List.length_cons]; omega)
      have E : (w::W).length-1-(i+1)=W.length-1-i := by
        simp only [List.length_cons]
        omega
      simpa only [E,List.getElem_cons_succ] using P

private theorem h452NormalizeNeedDTwoBound252 (i : Nat) :
    h452Normalize33NeedD252 (i+2)≤8*4^i := by
  obtain ⟨_,_,D2,D3,D4⟩ := h452Normalize33NeedD252Explicit
  cases i with
  | zero => rw [D2]; decide
  | succ i =>
    cases i with
    | zero => rw [D3]; decide
    | succ i =>
      change h452Normalize33NeedD252 (i+4)≤8*4^(i+2)
      rw [D4,Nat.pow_add,show (4:Nat)^2=16 by decide]
      omega

theorem h452NormalizeThresholdFromSurvivingTerminal252 (A : List Nat) (u : Nat)
    (B : dTwoFloorDepositBudget 16 A) (U : 3≤u) :
    h452Normalize33WordThreshold252 ((A.reverse.map (fun v => (v-1)/2))++[u-2,0]) := by
  apply h452NormalizeWordThresholdOfIndex252
  intro i I
  have E : (A.reverse.map (fun v => (v-1)/2)).length=A.length := by simp
  by_cases L : i<A.length
  · have K : A.length-1-i<A.length := by omega
    rw [List.getElem_append_left (by simpa only [E] using L),List.getElem_map,List.getElem_reverse]
    have Q := h452DepositBudgetAt 16 A B (A.length-1-i) K
    have H : ((A.reverse.map (fun v => (v-1)/2))++[u-2,0]).length-1-i=
        (A.length-1-i)+2 := by simp only [List.length_append,E,List.length_cons,List.length_nil]; omega
    rw [H]
    exact Nat.le_trans (h452NormalizeNeedDTwoBound252 _) (by omega)
  · have P : i=A.length ∨ i=A.length+1 := by
      simp only [List.length_append,E,List.length_cons,List.length_nil] at I
      omega
    rcases P with rfl | rfl
    · rw [List.getElem_append_right (by rw [E]; exact Nat.le_refl _)]
      simp only [List.length_append,E,List.length_cons,List.length_nil,Nat.sub_self,List.getElem_cons_zero]
      have S : A.length+2-1-A.length=1 := by omega
      rw [S,h452Normalize33NeedD252]
      change 1≤u-2
      omega
    · rw [List.getElem_append_right (by rw [E]; omega)]
      simp only [List.length_append,E,List.length_cons,List.length_nil,Nat.add_sub_cancel_left,
        List.getElem_cons_succ,List.getElem_cons_zero]
      have S : A.length+2-1-(A.length+1)=0 := by omega
      rw [S,h452Normalize33NeedD252]
      exact Nat.le_refl _
#print axioms h452NormalizeWordThresholdOfIndex252
#print axioms h452NormalizeThresholdFromSurvivingTerminal252
end
section
theorem h452NormalizeTerminalLedger32252 (u : Nat) (V : List Nat) (x : Nat)
    (U : 3≤u) (L : 3≤V.length) (B : ClockBudget 32 (V++[x])) :
    h452Normalize33WordThreshold252
      (((dTwoFloorDepositSweep 16 V).reverse.drop 3).map (fun n => (n-1)/2)++[u-2,0]) := by
  let A := dTwoFloorDepositSweep 16 V
  have K : dTwoFloorDepositBudget 16 A := h452FirstPeelProperEnvelope32 V x B
  have Len : ∀ (k : Nat) (V : List Nat), (dTwoFloorDepositSweep k V).length=V.length := by
    intro k V
    induction V generalizing k with
    | nil => rfl
    | cons h V ih => simp [dTwoFloorDepositSweep,ih]
  have LA : 3≤A.length := by simpa only [A,Len] using L
  let P := A.take (A.length-3)
  have BP : dTwoFloorDepositBudget 16 P := h452DepositBudgetTake 16 A K _
  have E : A.reverse.drop 3=P.reverse := by
    dsimp only [P]
    rw [List.reverse_take]
    have R : A.length-(A.length-3)=3 := by omega
    rw [R]
  change h452Normalize33WordThreshold252 (((A.reverse.drop 3).map (fun n => (n-1)/2))++[u-2,0])
  rw [E]
  exact h452NormalizeThresholdFromSurvivingTerminal252 P u BP U
#print axioms h452NormalizeTerminalLedger32252
end
section
theorem h452NormalizeCalibratedInitialNeeds252 (m : Nat) (C : Nat)
    (M : 881249≤(4:Nat)^m) (C0 : C≤16*4^m) :
    let N := 4^m
    h452Normalize33NeedA252 (m+5)≤32768*N-2 ∧
    h452Normalize33NeedB252 (m+5)≤8192*N+128*C+1391619 ∧
    h452Normalize33NeedC252 (m+5)≤116736*N+32*C-440626 ∧
    h452Normalize33NeedD252 (m+5)≤12800*N+8*C-17401 := by
  dsimp only
  simp only [h452Normalize33NeedA252,h452Normalize33NeedB252,h452Normalize33NeedC252,
    h452Normalize33NeedD252,Nat.pow_add,show (4:Nat)^4=256 by decide,
    show (4:Nat)^3=64 by decide,show (4:Nat)^2=16 by decide,Nat.pow_one]
  repeat' apply And.intro
  all_goals omega
#print axioms h452NormalizeCalibratedInitialNeeds252
end
section
theorem h452NormalizeThreeCutRailsOfDeficit (k a C : Nat) (P : List Nat)
    (K0 : 1≤k) (L : P.length+1=k) (CP0 : C+2≤4^(k+1))
    (A : 2*a+1=64*4^(k-1)-C-3) :
    let D : Nat := 4^(k+1)
    let w : Nat := D-C+1
    clockSweep 44
      ((P++[2*a+1-h452Normalize33Reserve (k-1)])++
        clockSweep (h452Normalize33Reserve k) [16*D-3,17]) =
      sweepOlderPrefix 44 P++[w,4*D+1,48*D+1] := by
  let D : Nat := 4^(k+1)
  let q := 4^(k-1)
  have KP : k-1+1=k := by omega
  have Pq : (4:Nat)^k=4*q := calc
    (4:Nat)^k = 4^(k-1+1) := congrArg (fun z : Nat => (4:Nat)^z) KP.symm
    _ = 4*q := by simp only [q,Nat.pow_succ,Nat.mul_comm]
  have Dq : D=16*q := by
    dsimp [D]
    rw [Nat.pow_succ,Pq]
    omega
  have CP : C+2≤D := CP0
  have qpos : 1≤q := Nat.one_le_pow _ _ (by decide)
  have F := h452Normalize33ReserveClosed k
  have G : h452Normalize33Reserve (k-1)+4=4*q := h452Normalize33ReserveClosed (k-1)
  have U : clockSweep (h452Normalize33Reserve k) [16*D-3,17]=[15*D+1,4*D+1] := by
    simp only [clockSweep,List.cons.injEq,and_true]
    constructor <;> omega
  have LL : P.length=k-1 := by omega
  change clockSweep 44
      ((P++[2*a+1-h452Normalize33Reserve (k-1)])++
        clockSweep (h452Normalize33Reserve k) [16*D-3,17]) =
      sweepOlderPrefix 44 P++[D-C+1,4*D+1,48*D+1]
  rw [U,List.append_assoc,List.singleton_append,h452NormalizeCutSweepMiddle,LL]
  simp only [clockSweep,List.cons.injEq,List.append_assoc]
  have E1 : 2*a+1-h452Normalize33Reserve (k-1)-44*4^(k-1)=D-C+1 := by
    change 2*a+1=64*q-C-3 at A
    change 2*a+1-h452Normalize33Reserve (k-1)-44*q=D-C+1
    omega
  have E2 : 15*D+1-4*(44*4^(k-1))=4*D+1 := by
    change 15*D+1-4*(44*q)=4*D+1
    omega
  have E3 : 4*D+1+4*(4*(44*4^(k-1)))=48*D+1 := by
    change 4*D+1+4*(4*(44*q))=48*D+1
    omega
  rw [E1,E2,E3]
#print axioms h452NormalizeThreeCutRailsOfDeficit
end
section
theorem h452Normalize33InitialBudget252 (p k : Nat) (E : 2*p+13=16*4^(k+2)-3) :
    ClockBudget (h452Normalize33Reserve k+252*4^k) [2*p+13,17] := by
  have B := h452Normalize33ReserveClosed k
  have P : 16*4^(k+2)=256*4^k := by
    rw [Nat.pow_add,show (4:Nat)^2=16 by decide]
    omega
  have N : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
  change (2*p+13)%2=1 ∧ h452Normalize33Reserve k+252*4^k+1≤2*p+13 ∧ 17%2=1
  omega

theorem h452NormalizeTopOutputVirtualBudget (a b p : Nat) (R : List Nat)
    (N : R≠[]) (B : ClockBudget 1008 R) (P : 120≤p) :
    ClockBudget 4 ((2*b+7)::(2*a+17)::clockSweep 176 ((2*p+1)::clockSweep 48 R)) := by
  have T : ClockBudget 960 (clockSweep 48 R) := clockBudgetSweep 48 960 R (by decide) B
  have NT : clockSweep 48 R≠[] := by
    intro E
    have L := clockSweep_length 48 R
    rw [E] at L
    exact N (List.length_eq_zero_iff.mp L.symm)
  have V : ClockBudget 240 ((2*p+1)::clockSweep 48 R) := by
    cases C : clockSweep 48 R with
    | nil => exact (NT C).elim
    | cons h R => exact ⟨by omega,by omega,C ▸ T⟩
  have S := clockBudgetSweep 176 64 ((2*p+1)::clockSweep 48 R) (by decide) V
  have NS : clockSweep 176 ((2*p+1)::clockSweep 48 R)≠[] := by
    intro E
    have L := clockSweep_length 176 ((2*p+1)::clockSweep 48 R)
    rw [E] at L
    simp at L
  cases E : clockSweep 176 ((2*p+1)::clockSweep 48 R) with
  | nil => exact (NS E).elim
  | cons h R => exact ⟨by omega,by omega,by omega,by omega,E ▸ S⟩

theorem h452PeelTerminalBottomBounds252 (a b c u x : Nat) (R : List Nat)
    (B : ClockBudget 32 (a::b::c::R++[x])) (A : 35≤a) (U : 4≤u) :
    let aa := (a-17)/2
    let bb := (b-65)/2
    let cc := (c-257)/2
    128≤cc ∧ 32≤bb ∧ 9≤aa ∧ 2≤u-2 := by
  have H := ((dTwoFloorBudgetPrefix 32 (a::b::c::R) [x] (by simp)).1 B).1
  change a%2=1 ∧ 33≤a ∧ b%2=1 ∧ 129≤b ∧ c%2=1 ∧ 513≤c ∧
    dTwoFloorDepositBudget 2048 R at H
  obtain ⟨_,_,_,B0,_,C0,_⟩ := H
  dsimp only
  exact ⟨by omega,by omega,by omega,by omega⟩

#print axioms h452Normalize33InitialBudget252
#print axioms h452NormalizeTopOutputVirtualBudget
#print axioms h452PeelTerminalBottomBounds252
end
section
set_option exponentiation.threshold 4096
set_option maxHeartbeats 6000000
theorem bH452NormalizeRestartThroughSecondCutWithVirtualBudget {n : Nat}
    (X Xv : H452Normalize33Tape) (W : List Nat) (a b p : Nat)
    (Same : Xv.b=X.b ∧ Xv.c=X.c ∧ Xv.d=X.d)
    (GV : h452Normalize33Guards Xv W)
    (DV : let Y := h452Normalize33Result Xv W
       Y.a=p+30 ∧ 120≤Y.p ∧ ClockBudget 1008 Y.R ∧ Y.R≠[])
    (P0v : (2*Xv.p+13)::Xv.R=[16*4^(W.length+2)-3,17])
    (MV : 2*Xv.a+1=64*4^W.length-3)
    (G : h452Normalize33Guards X W)
    (D : let Y := h452Normalize33Result X W
      Y.a=p+30 ∧ Y.b=b+8 ∧ Y.c=a+1 ∧ Y.d=0 ∧ 88≤Y.p ∧
        ClockBudget 752 Y.R ∧ Y.R≠[])
    (K0 : 366≤W.length+1)
    (P0 : (2*X.p+13)::X.R=[16*4^(W.length+2)-3,17])
    (M0 : 2*X.a+1=64*4^W.length-76250534*4^353-3)
    (H : MacroAt n (h452Normalize33Frame X W [(.O,1)])) :
    let k := W.length+1
    let D0 : Nat := 4^(k+1)
    let w : Nat := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
      ClockBudget 4 (A++[D0+1,4*D0+1,48*D0+1]) ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed (A++[w,4*D0+1,48*D0+1])⟩ := by
  let Y := h452Normalize33Result X W
  let U := (2*Y.p+1)::clockSweep 48 Y.R
  let k := W.length+1
  let D0 : Nat := 4^(k+1)
  let w : Nat := D0-76250534*4^353+1
  obtain ⟨A,B,C,DD,HY,HR,NY⟩ := D
  change Y.a=p+30 at A
  change Y.b=b+8 at B
  change Y.c=a+1 at C
  change Y.d=0 at DD
  change 88≤Y.p at HY
  obtain ⟨t,Eq,J⟩ := bH452NormalizeTallShortSweep X W [(.O,1)] G H
  have K := bH452NormalizeTallShort33 Y.a Y.b Y.c Y.d Y.p Y.R [(.O,1)] NY
    (clockBudgetMono (by decide : 48≤752) _ HR) J
  have SU : ClockBudget 704 (clockSweep 48 Y.R) := clockBudgetSweep 48 704 Y.R (by decide) HR
  have NU : clockSweep 48 Y.R≠[] := by
    intro E
    have L := clockSweep_length 48 Y.R
    rw [E] at L
    exact NY (List.length_eq_zero_iff.mp L.symm)
  have U176 : ClockBudget 176 U := by
    dsimp [U]
    cases E : clockSweep 48 Y.R with
    | nil => exact (NU E).elim
    | cons h R => exact ⟨by omega,by omega,E ▸ SU⟩
  have A' : 2*Y.a+1=2*p+61 := by omega
  have B' : 2*Y.b+2=2*b+18 := by omega
  have C' : 2*Y.c+3=2*a+5 := by omega
  have D' : 2*Y.d=0 := by omega
  have Turn := bH452NormalizeTopThroughSecondCut b a p U (by simp [U]) U176 (by
      simpa only [A',B',C',D',U,Nat.add_assoc] using K)
  have NX : X.R≠[] := by
    intro E
    simp [E] at P0
  have AX : 6≤Y.a := by omega
  have V := h452Normalize33VectorOfAnchor X (W++[0]) NX (h452Normalize33AnchorSnoc X W 0 G AX)
  rw [h452Normalize33ResultSnoc] at V
  change (2*(Y.a-6)+13)::U =
    h452Normalize33Age 0 (h452Normalize33Writes X.a X.b X.c X.d (W++[0])).reverse ++
    clockSweep (h452Normalize33Reserve (W++[0]).length) ((2*X.p+13)::X.R) at V
  have KW : List.length (List.append W [0])=k := by simp [k]
  have WV : 2*(Y.a-6)+13=2*p+61 := by omega
  rw [WV,P0] at V
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at V
  obtain ⟨S,LS,HS⟩ : ∃ S, S.length=W.length ∧
     h452Normalize33Writes X.a X.b X.c X.d (W++[0])=(2*X.a+1)::S := by
    cases W with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons e W =>
      exact ⟨_,by simp [h452Normalize33WritesLength],rfl⟩
  rw [HS,List.reverse_cons,h452Normalize33AgeSnoc,List.length_reverse,LS,Nat.zero_add]
    at V
  let P := h452Normalize33Age 0 S.reverse
  have PL : P.length+1=k := by
    have LL : ∀ i V, (h452Normalize33Age i V).length=V.length := by
      intro i V
      induction V generalizing i with
      | nil => rfl
      | cons h V ih => simp only [h452Normalize33Age,List.length_cons,ih]
    simp only [P,LL,List.length_reverse,LS,k]
  have F := h452NormalizeThreeCutRails k X.a P K0 PL (by
    have E : k-1=W.length := by simp [k]
    rw [E]
    exact M0)
  have YL : W.length=k-1 := by simp [k]
  rw [show h452Normalize33Reserve W.length=h452Normalize33Reserve (k-1) by rw [←YL]] at V
  change (2*p+61)::U =
    ((P++[2*X.a+1-h452Normalize33Reserve (k-1)])++
      clockSweep (h452Normalize33Reserve k) [16*D0-3,17]) at V
  let Head := (2*b+7)::sweepOlderPrefix 44 P
  have V' : clockSweep 44 ((2*p+61)::U)=
      (2*p+17)::clockSweep 176 U := by
    cases E : U with
    | nil => simp [U] at E
    | cons h R =>
      simp only [clockSweep,Nat.reduceMul,List.cons.injEq,and_true]
      omega
  have E : (2*p+17)::clockSweep 176 U=sweepOlderPrefix 44 P++[w,4*D0+1,48*D0+1] := by
    rw [←V',V]
    exact F
  have OP : (2*b+7)::(2*p+17)::clockSweep 176 U=Head++[w,4*D0+1,48*D0+1] := by
    rw [E]
    rfl
  have Laux (d : Nat) (R : List Nat) : (sweepOlderPrefix d R).length=R.length := by
    induction R generalizing d with
    | nil => rfl
    | cons h R ih => simp only [sweepOlderPrefix,List.length_cons,ih]
  have Len : Head.length=k := by
    simp only [Head,List.length_cons,Laux]
    omega
  let Yv := h452Normalize33Result Xv W
  let Uv := (2*Yv.p+1)::clockSweep 48 Yv.R
  obtain ⟨VA,VP,VRight,VNR⟩ := DV
  change Yv.a=p+30 at VA
  have XVN : Xv.R≠[] := by intro E; simp [E] at P0v
  have YA : 6≤Yv.a := by omega
  have VW := h452Normalize33VectorOfAnchor Xv (W++[0]) XVN (h452Normalize33AnchorSnoc Xv W 0 GV YA)
  rw [h452Normalize33ResultSnoc] at VW
  change (2*(Yv.a-6)+13)::Uv =
    h452Normalize33Age 0 (h452Normalize33Writes Xv.a Xv.b Xv.c Xv.d (W++[0])).reverse ++
    clockSweep (h452Normalize33Reserve (W++[0]).length) ((2*Xv.p+13)::Xv.R) at VW
  obtain ⟨SB,SC,SD⟩ := Same
  have HH : h452Normalize33Writes Xv.a Xv.b Xv.c Xv.d (W++[0])=(2*Xv.a+1)::S := by
    cases W with
    | nil =>
      simp only [List.nil_append,h452Normalize33Writes,List.cons.injEq,true_and] at HS ⊢
      exact HS
    | cons h W =>
      simp only [List.cons_append,h452Normalize33Writes,List.cons.injEq,true_and] at HS ⊢
      rw [SB,SC,SD]
      exact HS
  have WVA : 2*(Yv.a-6)+13=2*p+61 := by omega
  rw [WVA,P0v,HH,List.reverse_cons,h452Normalize33AgeSnoc,List.length_reverse,LS,Nat.zero_add] at VW
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at VW
  rw [show h452Normalize33Reserve W.length=h452Normalize33Reserve (k-1) by rw [←YL]] at VW
  change (2*p+61)::Uv = ((P++[2*Xv.a+1-h452Normalize33Reserve (k-1)])++
      clockSweep (h452Normalize33Reserve k) [16*D0-3,17]) at VW
  have FV := h452NormalizeThreeCutRailsOfDeficit k Xv.a 0 P (by omega) PL (by
    have H : 1≤(4:Nat)^(k+1) := Nat.one_le_pow _ _ (by decide)
    have H' : (4:Nat)^1≤4^(k+1) := Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega)
    omega) (by rw [←YL,Nat.sub_zero]; exact MV)
  have VUv : Uv≠[] := by simp [Uv]
  have VF : clockSweep 44 ((2*p+61)::Uv)=(2*p+17)::clockSweep 176 Uv := by
    cases E : Uv with
    | nil => exact (VUv E).elim
    | cons h R =>
      simp only [clockSweep,Nat.reduceMul,List.cons.injEq,and_true]
      omega
  have VE : (2*p+17)::clockSweep 176 Uv=sweepOlderPrefix 44 P++[D0+1,4*D0+1,48*D0+1] := by
    rw [←VF,VW]
    simpa only [Nat.sub_zero] using FV
  have VB := h452NormalizeTopOutputVirtualBudget p b Yv.p Yv.R VNR VRight VP
  change ClockBudget 4 ((2*b+7)::(2*p+17)::clockSweep 176 Uv) at VB
  rw [VE] at VB
  rw [OP] at Turn
  exact ⟨_,Head,by omega,Len,VB,Turn⟩
#print axioms bH452NormalizeRestartThroughSecondCutWithVirtualBudget
end
section
set_option exponentiation.threshold 4096
/-- The actual first word is deliberately short. A mathematically
raised copy, used only to prove the reserve of the surrounding
rails, projects the exact virtual buffer at the second cut. -/
theorem bH452NormalizeBareThroughVirtualSecondCut {n : Nat}
    (a av b c d p : Nat) (V : List Nat) (v w x y : Nat)
    (V0 : 128≤v) (W0 : 32≤w) (X0 : 9≤x) (Y0 : 2≤y)
    (K0 : 366≤V.length+6)
    (P0 : 2*p+13=16*4^(V.length+7)-3)
    (M0 : 2*a+1=64*4^(V.length+5)-76250534*4^353-3)
    (MV : 2*av+1=64*4^(V.length+5)-3)
    (L : h452Normalize33LeftPaidTo 188 a b c d (V++[v,w,x,y,0]))
    (LV : h452Normalize33LeftPaidTo 252 av b c d (V++[v,w,x,y,0]))
    (H : MacroAt n ⟨.mBR,passWidthStack
      ([2*p+17,2*a+5,2*b+3,2*c+3,2*d+1]++(V++[v,w,x,y]).map (fun v => 2*v+1))
      [(.W,1),(.O,1)],[(.O,0)]⟩) :
    let k := V.length+6
    let D0 : Nat := 4^(k+1)
    let mark : Nat := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
      ClockBudget 4 (A++[D0+1,4*D0+1,48*D0+1]) ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,2*(y-2)+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed (A++[mark,4*D0+1,48*D0+1])⟩ := by
  let X : H452Normalize33Tape := ⟨a,b,c,d,p,[17]⟩
  let Xv : H452Normalize33Tape := ⟨av,b,c,d,p,[17]⟩
  let W := V++[v,w,x,y,0]
  have Len : W.length=V.length+5 := by simp [W]
  have K := bH452NormalizePeelToTallShortFrame a b c d p (V++[v,w,x,y]) H
  have K' : MacroAt (n+332) (h452Normalize33Frame X W [(.O,1)]) := by
    simpa only [X,W,List.append_assoc,List.cons_append,List.nil_append] using K
  have E : 2*p+13=16*4^(W.length+2)-3 := by rwa [Len]
  have NN : X.R≠[] := by simp [X]
  have NV : Xv.R≠[] := by simp [Xv]
  obtain ⟨G,NY,HR⟩ := h452Normalize33GuardsAndEndBudget 188 X W NN
    (h452Normalize33InitialBudget188 p W.length E) L
  obtain ⟨GV,NYV,HRV⟩ := h452Normalize33GuardsAndEndBudget 252 Xv W NV
    (h452Normalize33InitialBudget252 p W.length E) LV
  obtain ⟨EA,EB,EC,ED,EP⟩ := h452Normalize33FiveFinalReady X V v w x y (by omega) W0 X0 Y0
  obtain ⟨EV,_,_,_,EVP⟩ := h452Normalize33FiveFinal Xv V v w x y 0
  have W0' : 366≤W.length+1 := by rw [Len]; omega
  have M0' : 2*X.a+1=64*4^W.length-76250534*4^353-3 := by rwa [Len]
  have MV' : 2*Xv.a+1=64*4^W.length-3 := by rwa [Len]
  have pv : 120≤(h452Normalize33Result Xv W).p := by change (h452Normalize33Result Xv W).p=v-8 at EVP; omega
  have va : (h452Normalize33Result Xv W).a=(w-32)+30 := by
    change (h452Normalize33Result Xv W).a=w-2 at EV
    omega
  have P0' : (2*X.p+13)::X.R=[16*4^(W.length+2)-3,17] := by simp only [X,E]
  have P0v : (2*Xv.p+13)::Xv.R=[16*4^(W.length+2)-3,17] := by simp only [Xv,E]
  obtain ⟨t,A,Pos,AL,AB,At⟩ := bH452NormalizeRestartThroughSecondCutWithVirtualBudget X Xv W
    (y-2) (x-9) (w-32) ⟨rfl,rfl,rfl⟩ GV ⟨va,pv,HRV,NYV⟩ P0v MV'
    G ⟨EA,EB,EC,ED,EP,HR,NY⟩ W0' P0' M0' K'
  exact ⟨t,A,by omega,by simpa only [Len] using AL,by simpa only [Len] using AB,by simpa only [Len] using At⟩
#print axioms bH452NormalizeBareThroughVirtualSecondCut
end
section
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
/-- From a calibrated first-peel tape, the terminal budget 32
and its first word pay every early normalization guard. The
specific left payment ledger is no longer an independent premise. -/
theorem bH452CalibratedPeelThroughVirtualSecondCutOfTerminal32 {n : Nat}
    (u a b c x : Nat) (R : List Nat)
    (U : 4≤u) (A0 : 35≤a) (L : 363≤R.length)
    (B : ClockBudget 32 (a::b::c::R++[x]))
    (Odd : ∀ w∈h452FirstPeelLayout u (a::b::c::R++[x]), w%2=1)
    (Head :
      let N := 4^(R.length-3)
      let C := 76250534*4^348
      (h452FirstPeelLayout u (a::b::c::R++[x])).take 5 =
        [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
         233472*N+64*C-881249,25600*N+16*C-34801])
    (H : MacroAt n ⟨.mBR,passWidthStack (h452FirstPeelLayout u (a::b::c::R++[x]))
          [(.W,1),(.O,1)],[(.O,0)]⟩) :
    let k := R.length+3
    let D0 : Nat := 4^(k+1)
    let mark : Nat := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
      ClockBudget 4 (A++[D0+1,4*D0+1,48*D0+1]) ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,2*(u-4)+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed (A++[mark,4*D0+1,48*D0+1])⟩ := by
  let V := (dTwoFloorDepositSweep 1024 R).reverse.drop 3
  let A := V.map (fun v => (v-1)/2)
  let v := (c-257)/2
  let w := (b-65)/2
  let z := (a-17)/2
  let y := u-2
  let W := A++[v,w,z,y,0]
  have Len : ∀ (k : Nat) (R : List Nat), (dTwoFloorDepositSweep k R).length=R.length := by
    intro k R
    induction R generalizing k with
    | nil => rfl
    | cons h R ih => simp [dTwoFloorDepositSweep,ih]
  have LA : A.length=R.length-3 := by simp [A,V,Len]
  have KG : 360≤A.length := by rw [LA]; omega
  have LR : 3≤R.length := by omega
  have P := ((dTwoFloorBudgetPrefix 32 (a::b::c::R) [x] (by simp)).1 B).1
  have O1 := dTwoFloorDepositBudgetAll 32 (a::b::c::R) P (by decide)
  have D := h452FirstPeelLayoutDropFive u x a b c R LR O1 (by omega)
  change ((h452FirstPeelLayout u (a::b::c::R++[x])).drop 5).map (fun v => (v-1)/2)=A++[v,w,z,y] at D
  have OB : ∀ w∈(h452FirstPeelLayout u (a::b::c::R++[x])).drop 5, w%2=1 :=
    fun w M => Odd w (List.mem_of_mem_drop M)
  have D' := h452PeelOddMapInverse _ OB
  rw [D] at D'
  have TA := List.take_append_drop 5 (h452FirstPeelLayout u (a::b::c::R++[x]))
  change (h452FirstPeelLayout u (a::b::c::R++[x])).take 5 = _ at Head
  rw [Head,←D'] at TA
  rw [←TA] at H
  have T := h452NormalizeTerminalLedger32 u (a::b::c::R) x (by omega) (by simp) B
  have LV : 3≤(dTwoFloorDepositSweep 1024 R).reverse.length := by simpa only [
    List.length_reverse,Len] using LR
  have F : (dTwoFloorDepositSweep 16 (a::b::c::R)).reverse.drop 3=
      V++[c-256,b-64,a-16] := by
    simp only [dTwoFloorDepositSweep,Nat.reduceMul,List.reverse_cons,List.append_assoc,
      List.cons_append,List.nil_append]
    rw [List.drop_append_of_le_length LV]
  rw [F] at T
  have TW : h452Normalize33WordThreshold W := by
    have H1 : (c-256-1)/2=v := by dsimp only [v]; omega
    have H2 : (b-64-1)/2=w := by dsimp only [w]; omega
    have H3 : (a-16-1)/2=z := by dsimp only [z]; omega
    simpa only [W,A,y,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append,H1,H2,H3] using T
  have TV := h452NormalizeTerminalLedger32252 u (a::b::c::R) x (by omega) (by simp) B
  rw [F] at TV
  have TVW : h452Normalize33WordThreshold252 W := by
    have H1 : (c-256-1)/2=v := by dsimp only [v]; omega
    have H2 : (b-64-1)/2=w := by dsimp only [w]; omega
    have H3 : (a-16-1)/2=z := by dsimp only [z]; omega
    simpa only [W,A,y,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append,H1,H2,H3] using TV
  obtain ⟨V0,W0,X0,Y0⟩ := h452PeelTerminalBottomBounds252 a b c u x R B A0 U
  have P0 : 881249≤(4:Nat)^A.length :=
    Nat.le_trans (by decide : 881249≤(4:Nat)^10)
      (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega))
  have C0 : 76250534*4^348≤16*4^A.length := by
    have E : 76250534*4^348≤16*4^360 := by decide
    exact Nat.le_trans E (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) KG))
  obtain ⟨QA,QB,QC,QD⟩ := h452NormalizeCalibratedInitialNeeds A.length (76250534*4^348) P0 C0
  have Nw : W.length=A.length+5 := by simp [W]
  have Pay := h452Normalize33LedgerOfThreshold _ _ _ _ W (by rw [Nw]; exact QA)
    (by rw [Nw]; exact QB) (by rw [Nw]; exact QC) (by rw [Nw]; exact QD) TW
  obtain ⟨QAV,QBV,QCV,QDV⟩ := h452NormalizeCalibratedInitialNeeds252 A.length (76250534*4^348) P0 C0
  have PayV := h452Normalize33LedgerOfThreshold252 _ _ _ _ W (by rw [Nw]; exact QAV)
    (by rw [Nw]; exact QBV) (by rw [Nw]; exact QCV) (by rw [Nw]; exact QDV) TVW
  let N := 4^A.length
  let C := 76250534*4^348
  let p := 131072*N-8
  let av := 32768*N-2
  let aa := 32768*N-512*C-2
  let bb := 8192*N+128*C+1391619
  let cc := 116736*N+32*C-440626
  let dd := 12800*N+8*C-17401
  obtain ⟨HE,E0,E1⟩ := h452PeelHeadHalfCounts N C P0 C0 (by dsimp only [C])
  have J := congrArg (List.take 5) HE
  change [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
    233472*N+64*C-881249,25600*N+16*C-34801]=[2*p+17,2*aa+5,2*bb+3,2*cc+3,2*dd+1] at J
  have At : MacroAt n ⟨.mBR,passWidthStack
      ([2*p+17,2*aa+5,2*bb+3,2*cc+3,2*dd+1]++(A++[v,w,z,y]).map (fun d => 2*d+1))
        [(.W,1),(.O,1)],[(.O,0)]⟩ := by
    rw [←J]
    simpa only [N,LA,C] using H
  change 2*p+13=262144*N-3 at E0
  change 2*aa+1=65536*N-1024*C-3 at E1
  have PP : 2*p+13=16*4^(A.length+7)-3 := by
    rw [E0,Nat.pow_add,show (4:Nat)^7=16384 by decide]
    change 262144*N-3=16*(N*16384)-3
    rw [show ∀ x : Nat, 16*(x*16384)=262144*x by intro x; omega]
  have FF : 1024*C=76250534*4^353 := by dsimp only [C]
  have MM : 2*aa+1=64*4^(A.length+5)-76250534*4^353-3 := by
    rw [E1,FF,Nat.pow_add,show (4:Nat)^5=1024 by decide]
    change 65536*N-76250534*4^353-3=64*(N*1024)-76250534*4^353-3
    rw [show ∀ x : Nat, 64*(x*1024)=65536*x by intro x; omega]
  have MV : 2*av+1=64*4^(A.length+5)-3 := by
    rw [Nat.pow_add,show (4:Nat)^5=1024 by decide]
    change 2*(32768*N-2)+1=64*(N*1024)-3
    have LL : 881249≤N := P0
    omega
  have S := bH452NormalizeBareThroughVirtualSecondCut aa av bb cc dd p A v w z y
    V0 W0 X0 Y0 (by omega) PP MM MV Pay PayV At
  have LK : A.length+6=R.length+3 := by rw [LA]; omega
  have EY : y-2=u-4 := by dsimp only [y]; omega
  simpa only [LK,EY] using S
#print axioms bH452CalibratedPeelThroughVirtualSecondCutOfTerminal32
end
section
set_option exponentiation.threshold 4096
/-- The guarded second cut depends on the terminal reserve and
the calibrated tape at the first peel, not on how the middle
of the older terminal packet is represented. -/
theorem bH452VirtualSecondCutOfCalibratedTerminal32 {n : Nat}
    (j u : Nat) (cS : List Nat)
    (U : 4≤u) (L : cS.length=j+367)
    (B : ClockBudget 32 cS) (Top : 35≤cS.head?.getD 0)
    (Odd : ∀ w∈h452FirstPeelLayout u cS, w%2=1)
    (Head :
      let N := 4^(j+360)
      let C := 76250534*4^348
      (h452FirstPeelLayout u cS).take 5 =
        [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
         233472*N+64*C-881249,25600*N+16*C-34801])
    (H : MacroAt n ⟨.mBR,passWidthStack (h452FirstPeelLayout u cS)
          [(.W,1),(.O,1)],[(.O,0)]⟩) :
    let k := j+366
    let D0 : Nat := 4^(k+1)
    let mark : Nat := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
      ClockBudget 4 (A++[D0+1,4*D0+1,48*D0+1]) ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,2*(u-4)+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed (A++[mark,4*D0+1,48*D0+1])⟩ := by
  rcases List.eq_nil_or_concat cS with E | ⟨V,x,E⟩
  · simp [E] at L
  · rw [List.concat_eq_append] at E
    have VL := congrArg List.length E
    simp only [L,List.length_append,List.length_cons,List.length_nil] at VL
    cases V with
    | nil => simp at VL
    | cons a V =>
      cases V with
      | nil => simp at VL
      | cons b V =>
        cases V with
        | nil => simp at VL
        | cons c R =>
          have RL : R.length=j+363 := by
            simp only [List.length_cons] at VL
            omega
          rw [E] at B Top Odd Head H
          have HA : 35≤a := by simpa only [List.cons_append,List.head?_cons,Option.getD_some] using Top
          have K : R.length-3=j+360 := by omega
          have Head' :
              let N := 4^(R.length-3)
              let C := 76250534*4^348
              (h452FirstPeelLayout u (a::b::c::R++[x])).take 5 =
                [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
                  233472*N+64*C-881249,25600*N+16*C-34801] := by
            simpa only [K] using Head
          have O := bH452CalibratedPeelThroughVirtualSecondCutOfTerminal32 u a b c x R U HA (by omega) B Odd Head' H
          simpa only [show R.length+3=j+366 by omega] using O
#print axioms bH452VirtualSecondCutOfCalibratedTerminal32
end
section
set_option exponentiation.threshold 4096
/-- Reach the marked second cut directly from reset seven.
On this branch all intervening execution guards are supplied
by two raw geometrically bounded packets and inherited anchors. -/
theorem bH452LaterBuriedResetSevenThroughVirtualSecondCut {n : Nat}
    (j m a p q f u b0 b1 b2 b3 : Nat) (U P Q : List Nat)
    (W : 3*m+76250530=136*4^(j+14)) (LU : U.length=j+361) (LP : P.length=j+12)
    (Real : (peelDonors p q (b0::b1::b2::b3::U)).reverse=P++(m-44*4^(j+14)-3)::Q)
    (PRaw : dTwoFloorDepositBudget 192 P)
    (QRaw : dTwoFloorDepositBudget (64*4^(j+13)-28) Q)
    (A0 : 2*a+3=64*4^(b0::b1::b2::b3::U).length+2783241)
    (P0 : 2*p+3=61440*4^U.length-881249)
    (Q0 : 2*q+3=7168*4^U.length-34801)
    (B0 : 2*b0+3=2304*4^U.length-317)
    (B1 : 2*b1+3=64*4^U.length-25)
    (End : peelEnd p q (b0::b1::b2::b3::U)=(f,u+1)) (F : 24≤f) (UP : 4≤u) (Ju : 1≤j)
    (H : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
         peelLeft [(.Z,1),(.W,1),(.O,1)] (b0::b1::b2::b3::U),[(.O,0)]⟩) :
    let k := j+366
    let D0 : Nat := 4^(k+1)
    let mark : Nat := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
      ClockBudget 4 (A++[D0+1,4*D0+1,48*D0+1]) ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,2*(u-4)+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed (A++[mark,4*D0+1,48*D0+1])⟩ := by
  obtain ⟨t,cS,Pos,Len,B32,Top,Head,Odd,At⟩ := bH452LaterBuriedResetSevenToCalibratedPeel32
    j m a p q f u b0 b1 b2 b3 U P Q W LU LP Real PRaw QRaw A0 P0 Q0 B0 B1 End F UP Ju H
  obtain ⟨r,A,Pos',AL,VB,Out⟩ := bH452VirtualSecondCutOfCalibratedTerminal32 j u cS UP Len B32 Top Odd Head At
  exact ⟨r,A,by omega,AL,VB,Out⟩

#print axioms bH452LaterBuriedResetSevenThroughVirtualSecondCut
end
end BB6.H452
