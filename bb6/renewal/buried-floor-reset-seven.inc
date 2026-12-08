section
private theorem dTwoLaterPeelChargeTurn (k j : Nat) :
    peelCharge (6+4*j) k=6+4*peelCharge j k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [peelCharge,ih]

theorem dTwoLaterDebitPrefixAppend (j : Nat) (A B : List Nat) :
    debitPrefix j (A++B)=debitPrefix j A++debitPrefix (peelCharge j A.length) B := by
  induction A generalizing j with
  | nil => simp [debitPrefix,peelCharge]
  | cons a A ih =>
    simp [debitPrefix,ih,peelCharge,dTwoLaterPeelChargeTurn]

/-- A peel pays exactly the widths of its eventual deposits.
Checking all deposits at the final reserve is equivalent to
checking the older prefix plan. -/
theorem dTwoLaterPeelInsertIff (j p q : Nat) (U : List Nat) :
    p7PeelInsert j p q U ↔
      ∀ w∈debitPrefix j (peelDonors p q U).reverse, 1≤w := by
  induction U generalizing p q with
  | nil => simp [p7PeelInsert,peelDonors,debitPrefix]
  | cons a U ih =>
    simp only [p7PeelInsert,ih,peelDonors,List.reverse_cons,dTwoLaterDebitPrefixAppend,
      List.length_reverse,peelDonors_length,debitPrefix,List.mem_append,List.mem_singleton]
    constructor
    · rintro ⟨A,B⟩ w (H|rfl)
      · exact B w H
      · omega
    · intro H
      exact ⟨by have E := H _ (Or.inr rfl); omega,fun w W => H _ (Or.inl W)⟩

/-- If only one final deposited width was lowered, only that
width must be shown positive for the truncated peel to work. -/
theorem dTwoLaterPeelReplaceOne (j p q p' q' v w : Nat) (U U' P Q : List Nat)
    (I : p7PeelInsert j p q U)
    (V : debitPrefix j (peelDonors p q U).reverse=P++v::Q)
    (E : debitPrefix j (peelDonors p' q' U').reverse=P++w::Q)
    (W : 1≤w) : p7PeelInsert j p' q' U' := by
  have B := (dTwoLaterPeelInsertIff j p q U).1 I
  rw [V] at B
  apply (dTwoLaterPeelInsertIff j p' q' U').2
  rw [E]
  intro a M
  simp only [List.mem_append,List.mem_cons] at M
  rcases M with M | rfl | M
  · exact B _ (by simp [M])
  · exact W
  · exact B _ (by simp [M])

/-- The restarted packet consists of already debited deposits, so
a later sweep simply adds its charge to their debit. -/
theorem dTwoLaterSweepDebitPrefix (k j : Nat) (A R : List Nat) (N : R≠[]) :
    clockSweep k (debitPrefix j A++R)=
      debitPrefix (j+k) A ++ clockSweep (k*4^A.length) R := by
  induction A generalizing k j with
  | nil => simp [debitPrefix]
  | cons a A ih =>
    have H : debitPrefix (6+4*j) A++R≠[] := by simp [N]
    have X : clockSweep k ((a-j)::(debitPrefix (6+4*j) A++R)) =
      (a-j-k)::clockSweep (4*k) (debitPrefix (6+4*j) A++R) := by
      cases E : debitPrefix (6+4*j) A++R with
      | nil => exact (H E).elim
      | cons h U => rfl
    simp only [debitPrefix,List.cons_append,List.length_cons]
    rw [X,ih,Nat.sub_sub,show 6+4*j+4*k=6+4*(j+k) by omega]
    rw [show (4*k)*4^A.length=k*4^(A.length+1) by rw [Nat.pow_succ]; ac_rfl]

/-- Mechanical split of the verified cut feed at a marked deposit. -/
theorem dTwoLaterRestartFeedMark (a p q v : Nat) (U P Q : List Nat)
    (E : (peelDonors p q U).reverse=P++v::Q) :
    clockSweep 14 (fourthRestartRight a p q U) =
      debitPrefix 14 P ++ (v-peelCharge 14 P.length)::
        (debitPrefix (6+4*peelCharge 14 P.length) Q ++
          clockSweep (16*4^U.length-2) [2*a+1,9]) := by
  unfold fourthRestartRight
  have N : clockSweep (peelCharge 0 U.length) [2*a+1,9]≠[] := by
    intro Z
    have H := clockSweep_length (peelCharge 0 U.length) [2*a+1,9]
    rw [Z] at H
    simp at H
  rw [dTwoLaterSweepDebitPrefix 14 0 _ _ N,clockSweep_add,List.length_reverse,peelDonors_length]
  have F : peelCharge 0 U.length+14*4^U.length=16*4^U.length-2 := by
    rw [peelCharge_formula]
    have K : 1≤4^U.length := Nat.pow_pos (by decide)
    omega
  rw [F,E,dTwoLaterDebitPrefixAppend]
  simp only [debitPrefix,Nat.zero_add,List.append_assoc,List.cons_append]

#print axioms dTwoLaterPeelInsertIff
#print axioms dTwoLaterPeelReplaceOne
#print axioms dTwoLaterSweepDebitPrefix
#print axioms dTwoLaterRestartFeedMark
end
section
private theorem dTwoLaterDebitPrefixLength (j : Nat) (A : List Nat) :
    (debitPrefix j A).length=A.length := by
  induction A generalizing j with
  | nil => rfl
  | cons a A ih => simp only [debitPrefix,List.length_cons,ih]

private theorem dTwoLaterChargeEven (lo n : Nat) (E : lo%2=0) :
    peelCharge lo n%2=0 := by
  induction n with
  | zero => exact E
  | succ n ih =>
    rw [peelCharge]
    omega

private theorem dTwoLaterChargeSpread (hi lo n : Nat) (E : lo≤hi) :
    peelCharge hi n=peelCharge lo n+(hi-lo)*4^n := by
  induction n with
  | zero => simp [peelCharge]; omega
  | succ n ih =>
    rw [peelCharge,peelCharge,ih,Nat.pow_succ]
    rw [show (hi-lo)*(4^n*4)=4*((hi-lo)*4^n) by ac_rfl]
    omega

/-- Saving hi-lo at the seal leaves a geometric rebate on each
unchanged deposited rail. The marked exception can be handled
separately by the one-rail replacement theorem. -/
theorem dTwoLaterPeelRebate (hi lo p q : Nat) (U : List Nat)
    (E : lo≤hi) (O : lo%2=0) (I : p7PeelInsert hi p q U) :
    dTwoFloorDepositBudget (hi-lo) (debitPrefix lo (peelDonors p q U).reverse) := by
  induction U generalizing p q with
  | nil => trivial
  | cons a U ih =>
    obtain ⟨B,C⟩ := I
    have H := ih q a C
    let P := (peelDonors q a U).reverse
    have L : P.length=U.length := by simp [P]
    have X : (debitPrefix lo P).length=U.length := (dTwoLaterDebitPrefixLength _ _).trans L
    simp only [peelDonors,List.reverse_cons]
    change dTwoFloorDepositBudget (hi-lo) (debitPrefix lo (P++[2*p+1]))
    rw [dTwoLaterDebitPrefixAppend,L]
    apply (dTwoFloorDepositAppend _ _ _).2
    refine ⟨H,?_⟩
    change (2*p+1-peelCharge lo U.length)%2=1 ∧
      (hi-lo)*4^(debitPrefix lo P).length+1≤2*p+1-peelCharge lo U.length ∧ True
    rw [X]
    have W := dTwoLaterChargeSpread hi lo U.length E
    have P := dTwoLaterChargeEven lo U.length O
    exact ⟨by omega,by omega,trivial⟩

/-- The factor on the marked restart deposit is independent of
the remaining peel words. Its stored width at the first tall
guard is exactly the residue of the verified cut family. -/
theorem dTwoLaterResetMarkedWidth (j m : Nat)
    (H : 3*m+76250530=136*4^(j+14)) :
    let donated := m-44*4^(j+14)-3
    let cut := donated-peelCharge 14 (j+12)
    1≤cut ∧ cut=m-45*4^(j+14)-1 := by
  obtain ⟨A,_,_⟩ := dTwoLaterBuriedCutInterval j m H
  have P : 1≤(4:Nat)^(j+12) := Nat.pow_pos (by decide)
  have V : (4:Nat)^(j+14)=16*4^(j+12) := by
    rw [show j+14=j+12+2 by omega,Nat.pow_add,show (4:Nat)^2=16 by decide,Nat.mul_comm]
  -- Keep the cutoff shift and the two stored-width conversions explicit.
  change 1≤(m-44*4^(j+14)-3)-peelCharge 14 (j+12) ∧
    (m-44*4^(j+14)-3)-peelCharge 14 (j+12)=m-45*4^(j+14)-1
  rw [peelCharge_formula,V]
  omega

#print axioms dTwoLaterPeelRebate
#print axioms dTwoLaterResetMarkedWidth
end
section
theorem dTwoFloorDepositBudgetMono {a b : Nat} (H : a≤b) (A : List Nat)
    (B : dTwoFloorDepositBudget b A) : dTwoFloorDepositBudget a A := by
  induction A generalizing a b with
  | nil => trivial
  | cons h A ih =>
    obtain ⟨O,C,B⟩ := B
    exact ⟨O,by omega,ih (by omega) B⟩

/-- Starting at the real reset-seven tape, the one marked rail
can be lowered without requiring it to pay the whole virtual
seal. Only the truncated peel and short core are executed before
the actual buried recovery. The preceding D2-to-reset transport
is a separate obligation. -/
theorem bH452LaterBuriedResetSevenThroughRestart {n : Nat}
    (j m a p q pv qv f u v : Nat) (U Uv P Q : List Nat)
    (W : 3*m+76250530=136*4^(j+14)) (LU : U.length=j+365) (LP : P.length=j+12)
    (Real : (peelDonors p q U).reverse=P++(m-44*4^(j+14)-3)::Q)
    (Virtual : (peelDonors pv qv Uv).reverse=P++v::Q)
    (Iv : p7PeelInsert 62 pv qv Uv)
    (Bv : ClockBudget (peelCharge 62 U.length) [2*a+1,9])
    (End : peelEnd p q U=(f,u+1)) (F : 7≤f)
    (H : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
         peelLeft [(.Z,1),(.W,1),(.O,1)] U,[(.O,0)]⟩) :
    ∃ (t x y z u' : Nat) (S : List Nat), n≤t ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*y+1)::(.O,0)::(.W,2*z)::
        (.Z,1)::passWidthStack (S++[2*u'+1]) [(.W,1),(.O,1)],
        [(.O,0),(.Z,0),(.O,0),(.W,2*x+1),(.O,1),(.W,9)]⟩ := by
  let old := 16*4^U.length-2
  let head := (2*f+1)-2
  let X := debitPrefix 14 P
  let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
  let w := (m-44*4^(j+14)-3)-peelCharge 14 P.length
  let rail := v-peelCharge 14 P.length
  let A := head::X
  let R := Y++clockSweep old [2*a+1,9]
  have LX : X.length=P.length := dTwoLaterDebitPrefixLength _ _
  have LY : Y.length=Q.length := dTwoLaterDebitPrefixLength _ _
  have LQ : Q.length=352 := by
    have H := congrArg List.length Real
    simp only [List.length_reverse,peelDonors_length,List.length_append,List.length_cons] at H
    omega
  have LA : A.length=j+13 := by simp only [A,List.length_cons,LX,LP]
  have LR : R.length=354 := by simp only [R,List.length_append,LY,LQ,clockSweep_length,List.length_cons,List.length_nil]
  have W' : 1≤w ∧ w=m-45*4^(j+14)-1 := by
    dsimp only [w]
    rw [LP]
    exact dTwoLaterResetMarkedWidth j m W
  have Residue : 3*(w+1)+76250530=4^(j+14) := by
    rw [W'.2]
    exact (dTwoLaterBuriedCutInterval j m W).2.2
  have VR : debitPrefix 14 (peelDonors pv qv Uv).reverse=X++rail::Y := by
    rw [Virtual,dTwoLaterDebitPrefixAppend]
    rfl
  have RR : debitPrefix 14 (peelDonors p q U).reverse=X++w::Y := by
    rw [Real,dTwoLaterDebitPrefixAppend]
    rfl
  have VB : dTwoFloorDepositBudget 48 (X++rail::Y) := by
    have V0 := dTwoLaterPeelRebate 62 14 pv qv Uv (by decide) (by decide) Iv
    rw [VR] at V0
    exact V0
  have VI : p7PeelInsert 14 pv qv Uv :=
    (dTwoLaterPeelInsertIff 14 pv qv Uv).2 (by
      rw [VR]
      intro h M
      have P := dTwoFloorDepositBudgetAll 48 _ VB (by decide) h M
      omega)
  have IA := dTwoLaterPeelReplaceOne 14 pv qv p q rail w Uv U X Y VI VR RR W'.1
  have B14 : ClockBudget (peelCharge 14 U.length) [2*a+1,9] := by
    apply clockBudgetMono _ _ Bv
    rw [peelCharge_formula,peelCharge_formula]
    omega
  have B48 : ClockBudget (48*4^U.length) (clockSweep old [2*a+1,9]) := by
    apply clockBudgetSweep old (48*4^U.length) _
    · dsimp only [old]
      have K : 1≤4^U.length := Nat.pow_pos (by decide)
      omega
    · have E : old+48*4^U.length=peelCharge 62 U.length := by
        dsimp only [old]
        rw [peelCharge_formula]
        have K : 1≤4^U.length := Nat.pow_pos (by decide)
        omega
      rwa [E]
  have VX := (dTwoFloorDepositAppend 48 X _).1 VB
  have BA : dTwoFloorDepositBudget 12 A := by
    change head%2=1 ∧ 13≤head ∧ dTwoFloorDepositBudget (4*12) X
    exact ⟨by dsimp only [head]; omega,by dsimp only [head]; omega,VX.1⟩
  let z := 16*4^X.length+1
  have VG : dTwoFloorDepositBudget 16 (X++z::Y) := by
    apply (dTwoFloorDepositAppend 16 X _).2
    refine ⟨dTwoFloorDepositBudgetMono (by decide : 16≤48) _ VX.1,?_⟩
    change z%2=1 ∧ 16*4^X.length+1≤z ∧ dTwoFloorDepositBudget (4*(16*4^X.length)) Y
    have W : dTwoFloorDepositBudget (4*(48*4^X.length)) Y := VX.2.2.2
    exact ⟨by dsimp only [z]; omega,Nat.le_refl _,dTwoFloorDepositBudgetMono (by omega) _ W⟩
  have VN : clockSweep old [2*a+1,9]≠[] := by
    intro N
    have W := clockSweep_length old [2*a+1,9]
    simp [N] at W
  have VG' : ClockBudget 16 ((X++z::Y)++clockSweep old [2*a+1,9]) := by
    apply (dTwoFloorBudgetPrefix 16 _ _ VN).2
    have LK : (X++z::Y).length=U.length := by
      simp only [List.length_append,List.length_cons,LX,LY,LQ,LP,LU]
    exact ⟨VG,clockBudgetMono (by rw [LK]; omega) _ B48⟩
  have Vactual : ClockBudget 4 (A++(4*4^A.length+1)::R) := by
    have E : 4*4^A.length+1=z := by
      dsimp only [A,z]
      rw [List.length_cons,Nat.pow_succ]
      omega
    rw [E]
    change ClockBudget 4 (head::(X++z::R))
    have VT : ClockBudget 16 (X++z::R) := by
      simpa only [R,List.append_assoc,List.cons_append] using VG'
    have D : X++z::R≠[] := by simp
    cases C : X++z::R with
    | nil => exact (D C).elim
    | cons h T =>
      rw [C] at VT
      exact ⟨by dsimp only [head]; omega,by dsimp only [head]; omega,VT⟩
  have Cut := bFourthRestartToFirstTall a p q f u U IA B14 End (by omega) H
  rw [dTwoLaterRestartFeedMark a p q _ U P Q Real] at Cut
  change MacroAt (n+(1152*arcPow U+40-U.length))
    ⟨.mBR,(.O,2)::(.W,2*u+4)::[(.Z,0),(.W,0)],oddRelayFeed (A++w::R)⟩ at Cut
  obtain ⟨t,x,y,z,u',S,Pos,At⟩ :=
    bH452LaterBuriedCutThroughRestart j u w A R LA (by omega) Residue Vactual BA Cut
  exact ⟨t,x,y,z,u',S,by omega,At⟩

#print axioms dTwoFloorDepositBudgetMono
#print axioms bH452LaterBuriedResetSevenThroughRestart
end
section
/-- Use the exact reserve on either side of the mark; the older
right tail need not meet the stronger ordinary return guard. -/
theorem bH452LaterBuriedResetSevenThroughRestartDirect {n : Nat}
    (j m a p q f u : Nat) (U P Q : List Nat)
    (W : 3*m+76250530=136*4^(j+14)) (LU : U.length=j+365) (LP : P.length=j+12)
    (Real : (peelDonors p q U).reverse=P++(m-44*4^(j+14)-3)::Q)
    (BP : dTwoFloorDepositBudget 48 (debitPrefix 14 P))
    (BQ : dTwoFloorDepositBudget (64*4^P.length)
      (debitPrefix (6+4*peelCharge 14 P.length) Q))
    (Bv : ClockBudget (peelCharge 30 U.length) [2*a+1,9])
    (End : peelEnd p q U=(f,u+1)) (F : 7≤f)
    (H : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
         peelLeft [(.Z,1),(.W,1),(.O,1)] U,[(.O,0)]⟩) :
    ∃ (t x y z u' : Nat) (S : List Nat), n≤t ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*y+1)::(.O,0)::(.W,2*z)::
        (.Z,1)::passWidthStack (S++[2*u'+1]) [(.W,1),(.O,1)],
        [(.O,0),(.Z,0),(.O,0),(.W,2*x+1),(.O,1),(.W,9)]⟩ := by
  let old := 16*4^U.length-2
  let head := (2*f+1)-2
  let X := debitPrefix 14 P
  let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
  let w := (m-44*4^(j+14)-3)-peelCharge 14 P.length
  let A := head::X
  let R := Y++clockSweep old [2*a+1,9]
  have LX : X.length=P.length := dTwoLaterDebitPrefixLength _ _
  have LY : Y.length=Q.length := dTwoLaterDebitPrefixLength _ _
  have LQ : Q.length=352 := by
    have H := congrArg List.length Real
    simp only [List.length_reverse,peelDonors_length,List.length_append,List.length_cons] at H
    omega
  have LA : A.length=j+13 := by simp only [A,List.length_cons,LX,LP]
  have LR : R.length=354 := by simp only [R,List.length_append,LY,LQ,clockSweep_length,List.length_cons,List.length_nil]
  have W' : 1≤w ∧ w=m-45*4^(j+14)-1 := by
    dsimp only [w]
    rw [LP]
    exact dTwoLaterResetMarkedWidth j m W
  have Residue : 3*(w+1)+76250530=4^(j+14) := by
    rw [W'.2]
    exact (dTwoLaterBuriedCutInterval j m W).2.2
  have RR : debitPrefix 14 (peelDonors p q U).reverse=X++w::Y := by
    rw [Real,dTwoLaterDebitPrefixAppend]
    rfl
  have IA : p7PeelInsert 14 p q U := by
    apply (dTwoLaterPeelInsertIff 14 p q U).2
    rw [RR]
    intro b M
    simp only [List.mem_append,List.mem_cons] at M
    rcases M with M | rfl | M
    · exact Nat.le_trans (by decide : 1≤3) (dTwoFloorDepositBudgetAll 48 _ BP (by decide) b M).2
    · exact W'.1
    · have P0 : 1≤(4:Nat)^P.length := Nat.one_le_pow _ _ (by decide)
      exact Nat.le_trans (by decide : 1≤3) (dTwoFloorDepositBudgetAll _ _ BQ (by omega) b M).2
  have B14 : ClockBudget (peelCharge 14 U.length) [2*a+1,9] := by
    apply clockBudgetMono _ _ Bv
    rw [peelCharge_formula,peelCharge_formula]
    omega
  have B16 : ClockBudget (16*4^U.length) (clockSweep old [2*a+1,9]) := by
    apply clockBudgetSweep old (16*4^U.length) _
    · dsimp only [old]
      have K : 1≤4^U.length := Nat.pow_pos (by decide)
      omega
    · have E : old+16*4^U.length=peelCharge 30 U.length := by
        dsimp only [old]
        rw [peelCharge_formula]
        have K : 1≤4^U.length := Nat.pow_pos (by decide)
        omega
      rwa [E]
  have BA : dTwoFloorDepositBudget 12 A := by
    change head%2=1 ∧ 13≤head ∧ dTwoFloorDepositBudget (4*12) X
    exact ⟨by dsimp only [head]; omega,by dsimp only [head]; omega,BP⟩
  let z := 16*4^X.length+1
  have VG : dTwoFloorDepositBudget 16 (X++z::Y) := by
    apply (dTwoFloorDepositAppend 16 X _).2
    refine ⟨dTwoFloorDepositBudgetMono (by decide : 16≤48) _ BP,?_⟩
    change z%2=1 ∧ 16*4^X.length+1≤z ∧ dTwoFloorDepositBudget (4*(16*4^X.length)) Y
    have W : dTwoFloorDepositBudget (4*(16*4^X.length)) Y := by
      rw [LX, ←Nat.mul_assoc]
      exact BQ
    exact ⟨by dsimp only [z]; omega,Nat.le_refl _,W⟩
  have VN : clockSweep old [2*a+1,9]≠[] := by
    intro N
    have W := clockSweep_length old [2*a+1,9]
    simp [N] at W
  have VG' : ClockBudget 16 ((X++z::Y)++clockSweep old [2*a+1,9]) := by
    apply (dTwoFloorBudgetPrefix 16 _ _ VN).2
    have LK : (X++z::Y).length=U.length := by
      simp only [List.length_append,List.length_cons,LX,LY,LQ,LP,LU]
    exact ⟨VG,clockBudgetMono (by rw [LK]; omega) _ B16⟩
  have Vactual : ClockBudget 4 (A++(4*4^A.length+1)::R) := by
    have E : 4*4^A.length+1=z := by
      dsimp only [A,z]
      rw [List.length_cons,Nat.pow_succ]
      omega
    rw [E]
    change ClockBudget 4 (head::(X++z::R))
    have VT : ClockBudget 16 (X++z::R) := by
      simpa only [R,List.append_assoc,List.cons_append] using VG'
    have D : X++z::R≠[] := by simp
    cases C : X++z::R with
    | nil => exact (D C).elim
    | cons h T =>
      rw [C] at VT
      exact ⟨by dsimp only [head]; omega,by dsimp only [head]; omega,VT⟩
  have Cut := bFourthRestartToFirstTall a p q f u U IA B14 End (by omega) H
  rw [dTwoLaterRestartFeedMark a p q _ U P Q Real] at Cut
  change MacroAt (n+(1152*arcPow U+40-U.length))
    ⟨.mBR,(.O,2)::(.W,2*u+4)::[(.Z,0),(.W,0)],oddRelayFeed (A++w::R)⟩ at Cut
  obtain ⟨t,x,y,z,u',S,Pos,At⟩ :=
    bH452LaterBuriedCutThroughRestart j u w A R LA (by omega) Residue Vactual BA Cut
  exact ⟨t,x,y,z,u',S,by omega,At⟩

#print axioms bH452LaterBuriedResetSevenThroughRestartDirect
end
