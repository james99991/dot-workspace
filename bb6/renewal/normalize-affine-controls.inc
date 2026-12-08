section
set_option maxHeartbeats 3000000
theorem bH452LaterBuriedResetSevenToFirstCut {n : Nat}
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
    let X := debitPrefix 14 P
    let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
    let w := (m-44*4^(j+14)-3)-peelCharge 14 P.length
    let A := ((2*f+1)-2)::X
    let R := Y++clockSweep (16*4^U.length-2) [2*a+1,9]
    A.length=j+13 ∧ R.length=354 ∧ 3*(w+1)+76250530=4^(j+14) ∧
    ClockBudget 4 (A++(4*4^A.length+1)::R) ∧
    dTwoFloorDepositBudget 12 A ∧
    MacroAt (n+(1152*arcPow U+40-U.length))
      ⟨.mBR,(.O,2)::(.W,2*u+4)::[(.Z,0),(.W,0)],oddRelayFeed (A++w::R)⟩ := by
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
  exact ⟨LA,LR,Residue,Vactual,BA,Cut⟩

#print axioms bH452LaterBuriedResetSevenToFirstCut

end
section
/-- Physical-width debit over the homogeneous tall/short sweep
followed by its 60-unit top connector. -/
def h452LateRoundDebit (k : Nat) : Nat := 64*4^k-4

theorem h452LateRoundDebitPlusFour (k : Nat) :
    h452LateRoundDebit k+4=64*4^k := by
  have P : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
  unfold h452LateRoundDebit
  omega

/-- After two restarts, the first incoming width of round three
forces its penultimate exit to be W2. The scale of the final
normalized frame is independent of the other incoming widths. -/
theorem h452LateThreeRoundEdges (r k last : Nat) (R : 2≤r)
    (H : 4^r+16*4^(r+k)+2≤last) :
    let q := r+k
    let d := h452LateRoundDebit
    let right1 := last+d k*4^(r-1)-4
    let edge2 := right1-d (q-1)
    let terminal2 := 18+4*d (q-1)
    let right3 := terminal2-4
    edge2=last-4^r ∧ terminal2=64*4^q+2 ∧ right3=64*4^q-2 ∧
      right3-d q=2 ∧ (18+4*d q)-2=4^(q+4) := by
  dsimp only
  let q := r+k
  have Q : 1≤q := by dsimp [q]; omega
  have R' : 1≤r := by omega
  have F : 4^r=(4:Nat)^(r-1)*4 := by
    conv => lhs; rw [show r=r-1+1 by omega,Nat.pow_succ]
  have F' : 4^q=(4:Nat)^(q-1)*4 := by
    conv => lhs; rw [show q=q-1+1 by omega,Nat.pow_succ]
  have E : 4^q=(4:Nat)^k*4^(r-1)*4 := by
    rw [show q=k+(r-1+1) by dsimp [q]; omega,Nat.pow_add,Nat.pow_succ]
    ac_rfl
  have L : 4^q=(4:Nat)^r*4^k := by dsimp [q]; rw [Nat.pow_add]
  have PR : 1≤(4:Nat)^r := Nat.one_le_pow _ _ (by decide)
  have PQ : 1≤(4:Nat)^q := Nat.one_le_pow _ _ (by decide)
  have E1 : h452LateRoundDebit k*4^(r-1)+4^r=16*4^q := by
    have X := congrArg (fun d : Nat => d*4^(r-1)) (h452LateRoundDebitPlusFour k)
    have F0 : 4*4^(r-1)=4^r := by rw [F,Nat.mul_comm]
    have T : 64*4^k*4^(r-1)=16*4^q := calc
      _ = 64*(4^k*4^(r-1)) := Nat.mul_assoc _ _ _
      _ = (16*4)*(4^k*4^(r-1)) := congrArg (fun z : Nat => z*(4^k*4^(r-1))) (by decide)
      _ = 16*(4^k*4^(r-1)*4) := by
        rw [Nat.mul_assoc,Nat.mul_comm 4 (4^k*4^(r-1))]
      _ = _ := congrArg (fun z : Nat => 16*z) E.symm
    rw [Nat.add_mul,F0,T] at X
    exact X
  have E2 : h452LateRoundDebit (q-1)+4=16*4^q := by
    rw [h452LateRoundDebitPlusFour,F']
    omega
  have E3 := h452LateRoundDebitPlusFour q
  have E4 : (4:Nat)^(q+4)=256*4^q := by rw [Nat.pow_add]; omega
  change 4^r+16*4^q+2≤last at H
  change last+h452LateRoundDebit k*4^(r-1)-4-h452LateRoundDebit (q-1)=last-4^r ∧
      18+4*h452LateRoundDebit (q-1)=64*4^q+2 ∧
      18+4*h452LateRoundDebit (q-1)-4=64*4^q-2 ∧
      18+4*h452LateRoundDebit (q-1)-4-h452LateRoundDebit q=2 ∧
      18+4*h452LateRoundDebit q-2=4^(q+4)
  omega

/-- The first deposit of the final round pays precisely this
ancestral headroom. It is not enough merely to trigger restart. -/
theorem h452LateMarkedDepositIff (q r last : Nat) (Q : 1≤q)
    (H : 4^r+4≤last) :
    2≤last-4^r-4-h452LateRoundDebit (q-1) ↔
      4^r+16*4^q+2≤last := by
  have E := h452LateRoundDebitPlusFour (q-1)
  have P : (4:Nat)^q=4^(q-1)*4 := by
    conv => lhs; rw [show q=q-1+1 by omega,Nat.pow_succ]
  omega

/-- Elapsed from the first late tall/short entrance; the turns
have 7 macro transitions per right width, not per interior rail. -/
theorem h452LateThreeRoundClock (r k : Nat) (R : 2≤r) :
    let q := r+k
    let t1 := (288*4^q+7*(q+1)+14+331)-(18*4^r+k)
    let t2 := (288*4^(q+1)+7*(q+2)+14+331)-(18*4^2+(q-1))
    let t3 := (288*4^(q+2)+7*(q+3)+14+183)-(18*4^2+q)
    t1+t2+t3=(6048*4^q+19*r+18*k+354)-18*4^r := by
  let q := r+k
  have Q : 2≤q := by dsimp [q]; omega
  have P : (4:Nat)^r≤4^q := Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by dsimp [q]; omega)
  have PQ : (16:Nat)≤4^q := Nat.pow_le_pow_right (by decide : 0<(4:Nat)) Q
  have E1 : (4:Nat)^(q+1)=4*4^q := by rw [Nat.pow_succ,Nat.mul_comm]
  have E2 : (4:Nat)^(q+2)=16*4^q := by rw [Nat.pow_add]; omega
  change (288*4^q+7*(q+1)+14+331-(18*4^r+k))+
    (288*4^(q+1)+7*(q+2)+14+331-(18*4^2+(q-1)))+
    (288*4^(q+2)+7*(q+3)+14+183-(18*4^2+q))=_
  rw [E1,E2]
  change (_+_+_)=(6048*4^q+19*r+18*k+354)-18*4^r
  have Qdef : q=r+k := rfl
  omega
#print axioms h452LateThreeRoundEdges
#print axioms h452LateMarkedDepositIff
#print axioms h452LateThreeRoundClock
end
section
/-- The two intermediate F banks and the left fuel of the last A bank
cancel from the final width at the eleven-step sweep entrance. -/
theorem h452UpperLastRailCancellation (c f j1 j5 j3 j2 : Nat)
    (E : 6*j2+200+2*j1+96*j5+6*j3=c) :
    f+4032+96*j1+1536*j5+96*j3+96*j2=f+832+64*j1+16*c := by
  omega

set_option exponentiation.threshold 4096 in
/-- A sufficient ancestral guard at the first peel. A factor of
two on its fourth physical width pays the terminal guard later
required by the marked third-round deposit. The other rail
guards are not asserted here. -/
theorem h452LateAncestralTerminalHeadroom (k w f j1 : Nat)
    (K : 366≤k) (W : 2*4^k≤w) :
    let bill : Nat := 4^364+2340267520*4^347+592*4+43596*16-16*4^4
    let third := w-4^k-bill
    let last := f+832+64*j1+16*third+3074958752*4^347
    4^363+16*4^(k-4)+2≤last := by
  let bill : Nat := 4^364+2340267520*4^347+592*4+43596*16-16*4^4
  have B : bill≤4^365 := by decide
  have N : 4^365≤(4:Nat)^(k-1) := Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega)
  have V : (4:Nat)^k=4*4^(k-1) := calc
    (4:Nat)^k=4^(k-1+1) := congrArg (fun z : Nat => (4:Nat)^z) (by omega)
    _ = _ := by rw [Nat.pow_succ,Nat.mul_comm]
  have F : (4:Nat)^363≤4^(k-1) := Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega)
  have P : (4:Nat)^(k-4)≤4^(k-1) := Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega)
  have One : 1≤(4:Nat)^(k-1) := Nat.one_le_pow _ _ (by decide)
  change 4^363+16*4^(k-4)+2≤f+832+64*j1+16*(w-4^k-bill)+3074958752*4^347
  omega
#print axioms h452UpperLastRailCancellation
#print axioms h452LateAncestralTerminalHeadroom
end
section
set_option exponentiation.threshold 4096
/-- The reset-seven ancestry and all fixed debits cancel the
large second-cut deficit from the first three upper widths. -/
theorem h452UpperThreeAffineWidths (m : Nat) (M : 1000000≤m) :
    let N := 4*m
    let C : Nat := 76250534*4^353
    let bare3 := 228*N+C/16-881248
    let bare4 := 25*N+C/64-34800
    let bare5 := 33*m+C/256-316
    let pred2 := bare3-N*4+C/16-1-305002136*4^350
    let pred3 := bare4-N+C/64-1-305002136*4^349
    let pred4 := bare5-m+C/256-1-305002136*4^348
    let c := pred2-(4^364+2340267520*4^347+592*4+43596*16-16*4^4)+1
    let b := pred3-(4^363+2340267520*4^346+592+43596*4-16*4^3)+1
    let a := pred4-(4^362+2340267520*4^345+148+43596-16*4^2)+1
    a=8*N-43804 ∧ b=24*N-208752 ∧ c=224*N-1577056 := by
  let C : Nat := 76250534*4^353
  let N := 4*m
  let a0 : Nat := 4^362+2340267520*4^345+148+43596-16*4^2
  let b0 : Nat := 4^363+2340267520*4^346+592+43596*4-16*4^3
  let c0 : Nat := 4^364+2340267520*4^347+592*4+43596*16-16*4^4
  have C2 : C/16=305002136*4^350 := by decide
  have C3 : C/64=305002136*4^349 := by decide
  have C4 : C/256=305002136*4^348 := by decide
  have A0 : a0=C/256+43488 := by decide
  have B0 : b0=C/64+173952 := by decide
  have C0 : c0=C/16+695808 := by decide
  have E : N=4*m := rfl
  change (33*m+C/256-316-m+C/256-1-305002136*4^348)-a0+1=8*N-43804 ∧
    (25*N+C/64-34800-N+C/64-1-305002136*4^349)-b0+1=24*N-208752 ∧
    (228*N+C/16-881248-N*4+C/16-1-305002136*4^350)-c0+1=224*N-1577056
  rw [A0,B0,C0,←C2,←C3,←C4]
  omega
#print axioms h452UpperThreeAffineWidths
end
section
theorem h452DebitPrefixLast (j : Nat) (A : List Nat) :
    (debitPrefix j A).getLast?=A.getLast?.map (fun h => h-peelCharge j (A.length-1)) := by
  induction A generalizing j with
  | nil => rfl
  | cons h A ih =>
    cases A with
    | nil => simp [debitPrefix,peelCharge_formula]
    | cons c A =>
      have N : debitPrefix (6+4*j) (c::A)≠[] := by simp [debitPrefix]
      change ((h-j)::debitPrefix (6+4*j) (c::A)).getLast?=_
      rw [List.getLast?_cons_of_ne_nil N,ih,List.getLast?_cons_cons]
      simp only [List.length_cons,Nat.add_sub_cancel,peelCharge_formula,Nat.pow_succ]
      have E : (6+4*j+2)*4^A.length=(j+2)*(4^A.length*4) := by
        rw [show 6+4*j+2=(j+2)*4 by omega]
        ac_rfl
      rw [E]

/-- The third-from-last old first-cut rail comes from the
second reset-seven width and pays the preceding ordinary insert. -/
theorem h452FirstCutThirdInherited (p q : Nat) (U : List Nat) (L : 10≤U.length)
    (P : 2*p+3=240*4^U.length-881249) :
    (debitPrefix 14 (peelDonors p q U).reverse).getLast?=some (236*4^U.length-881249) := by
  cases U with
  | nil => simp at L
  | cons u U =>
    rw [h452DebitPrefixLast,List.length_reverse,peelDonors_length,←List.head?_reverse,List.reverse_reverse]
    simp only [peelDonors,List.head?_cons,Option.map_some,List.length_cons,Nat.add_sub_cancel,peelCharge_formula,Option.some.injEq]
    change 2*p+1-(16*4^U.length-2)=236*4^(U.length+1)-881249
    simp only [List.length_cons, Nat.pow_succ] at P ⊢
    have PC : 1≤(4:Nat)^U.length := Nat.one_le_pow _ _ (by decide)
    have Q : 4^9≤(4:Nat)^U.length := Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by simp at L; omega)
    omega

/-- The last two old first-cut rails come from the first reset-seven
width and the fixed terminal word W10. -/
theorem h452FirstCutLastInherited (a m : Nat)
    (A : 2*a+3=64*4^m+2783241) :
    clockSweep (16*4^m-2) [2*a+1,9]=[48*4^m+2783241,64*4^m+1] := by
  have P : 1≤(4:Nat)^m := Nat.one_le_pow _ _ (by decide)
  simp only [clockSweep,List.cons.injEq,and_true]
  constructor <;> omega

set_option exponentiation.threshold 4096 in
/-- Combining the penultimate old-terminal debit and the first peel
gives the fourth physical width at the entrance to the late cut path. -/
theorem h452FirstPeelFourthWidth (k old debit : Nat) (K : 366≤k)
    (Old : old=236*4^(k-1)-881248)
    (Paid : debit+76250534*4^351=4^k) :
    let w := old-debit-4^k
    w=228*4^(k-1)+76250534*4^351-881248 ∧ 2*4^k≤w := by
  have V : (4:Nat)^k=(4:Nat)^(k-1)*4 := calc
    (4:Nat)^k=4^(k-1+1) := congrArg (fun z : Nat => (4:Nat)^z) (by omega)
    _ = _ := Nat.pow_succ _ _
  have P : 4^365≤(4:Nat)^(k-1) := Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega)
  have PP : 881248≤(4:Nat)^365 := by decide
  dsimp only
  constructor <;> omega
#print axioms h452DebitPrefixLast
#print axioms h452FirstCutThirdInherited
#print axioms h452FirstCutLastInherited
#print axioms h452FirstPeelFourthWidth
end
section
/-- The oldest six stored first-cut widths, swept by the exact
buried-floor bill, become the next peel's six physical widths.
The ordinary peel debits are in reverse order after rotation. -/
theorem h452FirstPeelSixWidths (n c : Nat) (N : 881249≤n) (C : c≤64*n) :
    let V := clockSweep (64*n-c)
      [192*n-25,8960*n-317,27648*n-34801,241664*n-881249,
       49152*n+2783241,65536*n+1]
    let old := V.reverse
    [old[0]!.succ-65536*n,old[1]!.succ-16384*n,
      old[2]!.succ-4096*n,old[3]!.succ-1024*n,
      old[4]!.succ-256*n,old[5]!.succ-64*n] =
      [65536*n+2-1024*c,16384*n+256*c+2783242,
       233472*n+64*c-881248,25600*n+16*c-34800,
       8448*n+4*c-316,64*n+c-24] := by
  have K : clockSweep (64*n-c)
      [192*n-25,8960*n-317,27648*n-34801,241664*n-881249,
       49152*n+2783241,65536*n+1] =
      [128*n+c-25,8704*n+4*c-317,26624*n+16*c-34801,237568*n+64*c-881249,
       32768*n+256*c+2783241,131072*n+1-1024*c] := by
    simp only [clockSweep,List.cons.injEq,and_true]
    omega
  dsimp only
  rw [K]
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,
    List.getElem!_cons_zero,List.getElem!_cons_succ,List.cons.injEq,and_true,Nat.succ_eq_add_one]
  omega
#print axioms h452FirstPeelSixWidths
end
section
set_option exponentiation.threshold 4096
set_option maxRecDepth 32768
def h452UpperFirstControl : Nat := 39040273408*4^349-11132928
def h452UpperFirstCount : Nat := (h452UpperFirstControl-46)/6

theorem h452UpperFixedControl :
    h452UpperFirstControl=6*h452UpperFirstCount+46 ∧
    h452UpperFirstCount%3=1 ∧ 1≤h452UpperFirstCount := by decide

theorem h452UpperControlBelowScale (h : Nat) (H : 392≤h) :
    100*(h452UpperFirstCount+1)+200000≤4^h :=
  Nat.le_trans (by decide : 100*(h452UpperFirstCount+1)+200000≤4^392)
    (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) H)

/-- All early upper-bank tests follow from the three affine rail
formulas, the fixed W6 controller, and loose headroom bounds.
The machine ancestry of the rail formulas is a separate premise. -/
theorem h452UpperAffineGuards (N e d s j1 : Nat)
    (N0 : 100*(j1+1)+200000≤N) (N3 : N%3=1) (J1 : j1%3=1)
    (E : 1023*N≤e) (D : 64*N+1≤d) (S : 4≤s) :
    let a := 8*N-43804
    let b := 24*N-208752
    let c := 224*N-1577056
    let j5 := N-8700
    let j3 := N+4192
    let j2 := (61*N-383604-j1)/3
    let x := c-4-2*j1
    let y := e-178-24*j1
    1≤j5 ∧ 1≤j3 ∧ 1≤j2 ∧
    b=24*j5+48 ∧ a=2*j3+6*j5+12 ∧ c=6*j2+200+2*j1+96*j5+6*j3 ∧
    8≤a ∧ 26≤b ∧ 2*j1+6≤c ∧ 24*j1+558≤e ∧
    92≤x ∧ 380≤y ∧
    2*j5+3≤d ∧ 6*j5+14≤a ∧ 96*j5+176≤x ∧ 384*j5+894≤e-24*j1 ∧
    6*j3+196≤x-96*j5 ∧ 24*j3+970≤e-24*j1-384*j5 ∧
    2*j5+2*j2+11≤d ∧
    24*j2+1010≤e-24*j1-384*j5-24*j3 ∧ 4≤s := by
  let j2 := (61*N-383604-j1)/3
  have Div : (61*N-383604-j1)%3=0 := by omega
  have J2 : 3*j2=61*N-383604-j1 := by dsimp [j2]; omega
  clear N3 J1 Div
  dsimp only
  change 1≤N-8700 ∧ 1≤N+4192 ∧ 1≤j2 ∧
    24*N-208752=24*(N-8700)+48 ∧
    8*N-43804=2*(N+4192)+6*(N-8700)+12 ∧
    224*N-1577056=6*j2+200+2*j1+96*(N-8700)+6*(N+4192) ∧ _
  repeat' apply And.intro
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact S

#print axioms h452UpperFixedControl
#print axioms h452UpperControlBelowScale
#print axioms h452UpperAffineGuards
end
section
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
/-- Reduce the sharper first peel's downstream bill to one weighted
prefix bound, leaving the marked-word deficit explicit. -/
theorem h452FirstPeelExactBill (j w : Nat)
    (E : 3*(w+1)+76250530=4^(j+14)) :
    4*(w-1)+(70156090+dTwoShortWithResidual 26 j*4^13)+76250534=
      32*4^(j+13) := by
  have P : ∀ i, dTwoShortWithResidual 26 i=dTwoShortWithResidual 10 i+16*4^i := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => rw [dTwoShortWithResidual,dTwoShortWithResidual,ih,Nat.pow_succ]; omega
  have B := dTwoFloorVirtualReserveSlack j w E
  have F : (dTwoShortWithResidual 10 j+16*4^j)*4^13=
      dTwoShortWithResidual 10 j*4^13+16*4^(j+13) := by
    rw [Nat.add_mul,Nat.pow_add,←Nat.mul_assoc]
  rw [P,F]
  calc
    _ = (4*(w-1)+(70156090+dTwoShortWithResidual 10 j*4^13)+76250534)+16*4^(j+13) := by ac_rfl
    _ = 16*4^(j+13)+16*4^(j+13) := by rw [B]
    _ = _ := by rw [←Nat.add_mul]

theorem h452FirstPeelRightTailBudget (j bill : Nat) (Y : List Nat)
    (L : Y.length=352) (B : bill≤32*4^(j+13))
    (BY : dTwoFloorDepositBudget bill Y) :
    let N := 4^(j+365)
    let R := Y++[48*N+2783241,64*N+1]
    ClockBudget bill R ∧ 16*4^(R.length+j+12)+1≤R.getLast?.getD 0 := by
  let N := 4^(j+365)
  have D : bill*4^Y.length≤32*N := by
    rw [L,show N=4^(j+365) from rfl,show j+365=j+13+352 by omega,Nat.pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ B
  constructor
  · apply (dTwoFloorBudgetPrefix bill Y [48*N+2783241,64*N+1] (by simp)).2
    exact ⟨BY,by
      change (48*N+2783241)%2=1 ∧ bill*4^Y.length+1≤48*N+2783241 ∧ (64*N+1)%2=1
      omega⟩
  · simp only [List.length_append,L,List.length_cons,List.length_nil]
    have K : 352+2+j+12=j+365+1 := by omega
    rw [K,Nat.pow_succ]
    have H : (Y++[48*N+2783241,64*N+1]).getLast?=some (64*N+1) := by
      simp
    rw [H]
    change 16*(N*4)+1≤64*N+1
    omega

/-- Raw width >= 832*4^i+2 at offset i of the inherited left tape
pays both the first restart insertion and the sharper 112-unit
guard on the surviving deposited prefix. -/
theorem h452FirstPeelRawPrefix (i width : Nat)
    (W : 832*4^i+2≤width) (O : width%2=0) :
    let cost := 704*4^i+3
    let x := width-cost-(16*4^i-2)
    x%2=1 ∧ 112*4^i+1≤x := by
  have P : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
  dsimp only
  constructor <;> omega

#print axioms h452FirstPeelExactBill
#print axioms h452FirstPeelRightTailBudget
#print axioms h452FirstPeelRawPrefix
end
section
/-- Removing the predictable restart charge leaves a uniform
geometric deposit budget. The extra two in the input is carried
exactly by the recurrence j ↦ 6+4j. -/
theorem h452DebitPrefixBudgetGeometric (j s : Nat) (A : List Nat)
    (J : j%2=0) (B : dTwoFloorDepositBudget (s+j+2) A) :
    dTwoFloorDepositBudget s (debitPrefix j A) := by
  induction A generalizing j s with
  | nil => trivial
  | cons a A ih =>
    change a%2=1 ∧ s+j+3≤a ∧ dTwoFloorDepositBudget (4*(s+j+2)) A at B
    change (a-j)%2=1 ∧ s+1≤a-j ∧
      dTwoFloorDepositBudget (4*s) (debitPrefix (6+4*j) A)
    refine ⟨by omega,by omega,ih _ _ (by omega) ?_⟩
    rw [show 4*s+(6+4*j)+2=4*(s+j+2) by omega]
    exact B.2.2

/-- At the marked split the raw newer and older packets have
simple sufficient budgets: 128 at the head, and 48 times the
positional multiplier on the other side. -/
theorem h452FirstPeelGuardFromRaw (j : Nat) (P Q : List Nat)
    (LP : P.length=j+12)
    (BP : dTwoFloorDepositBudget 128 P)
    (BQ : dTwoFloorDepositBudget (48*4^(j+13)) Q) :
    dTwoFloorDepositBudget 112 (debitPrefix 14 P) ∧
    dTwoFloorDepositBudget (32*4^(j+13)-76250534)
      (debitPrefix (6+4*peelCharge 14 P.length) Q) := by
  refine ⟨h452DebitPrefixBudgetGeometric 14 112 P (by decide) BP,?_⟩
  let c := 6+4*peelCharge 14 P.length
  have E : c+2=16*4^(j+13) := by
    have N : 1≤(4:Nat)^P.length := Nat.one_le_pow _ _ (by decide)
    dsimp only [c]
    rw [peelCharge_formula,←show P.length+1=j+13 by omega,Nat.pow_succ]
    omega
  have M : c%2=0 := by dsimp only [c]; omega
  have K : 32*4^(j+13)+c+2=48*4^(j+13) := by omega
  have U := h452DebitPrefixBudgetGeometric c (32*4^(j+13)) Q M (by rwa [K])
  exact dTwoFloorDepositBudgetMono (Nat.sub_le ..) _ U
#print axioms h452DebitPrefixBudgetGeometric
#print axioms h452FirstPeelGuardFromRaw
end
section
/-- Four inherited reset rails survive in their exact reverse order.
The other donors, including the marked one, can be arbitrary. -/
theorem h452PeelDonorsReverseFour (p q a b c d : Nat) (U : List Nat) :
    (peelDonors p q (a::b::c::d::U)).reverse =
      (peelDonors c d U).reverse++[2*b+1,2*a+1,2*q+1,2*p+1] := by
  simp only [peelDonors,List.reverse_cons,List.nil_append,List.append_assoc,
    List.cons_append]

theorem h452FirstCutInheritsFour (p q a b c d : Nat) (U : List Nat)
    (PP : 2*p+3=61440*4^U.length-881249)
    (PQ : 2*q+3=7168*4^U.length-34801)
    (PA : 2*a+3=2304*4^U.length-317)
    (PB : 2*b+3=64*4^U.length-25) :
    ∃ V, debitPrefix 14 (peelDonors p q (a::b::c::d::U)).reverse=
      V++[48*4^U.length-25,2240*4^U.length-317,
          6912*4^U.length-34801,60416*4^U.length-881249] := by
  rw [h452PeelDonorsReverseFour,dTwoLaterDebitPrefixAppend]
  let Z := (peelDonors c d U).reverse
  refine ⟨debitPrefix 14 Z,?_⟩
  have E : Z.length=U.length := by simp [Z]
  have N : 1≤(4:Nat)^U.length := Nat.one_le_pow _ _ (by decide)
  change debitPrefix 14 Z++_ = debitPrefix 14 Z++_
  apply (List.append_right_inj (debitPrefix 14 Z)).2
  rw [E,peelCharge_formula]
  simp only [debitPrefix,List.cons.injEq,and_true]
  omega

/-- If two prefixes share an exactly positioned trailing list then
the tail of the shorter prefix still ends in that trailing list. -/
theorem h452TailSharesSuffix {α : Type} (P Q V S : List α)
    (E : P++Q=V++S) (L : P.length≤V.length) :
    Q=V.drop P.length++S := by
  have D := congrArg (List.drop P.length) E
  simpa only [List.drop_left,List.drop_append_of_le_length L] using D

#print axioms h452PeelDonorsReverseFour
#print axioms h452FirstCutInheritsFour
#print axioms h452TailSharesSuffix
end
section
/-- The first three post-peel widths depend only on the two oldest
terminal rails and the total size, even if the remaining rails
have no closed coordinate expression. -/
theorem h452FirstPeelLayoutTakeThree (u x y : Nat) (V : List Nat)
    (NV : V≠[]) (Y : y%2=1) (Y3 : 3≤y) :
    let N := 4^V.length
    (h452FirstPeelLayout u (V++[y,x])).take 3 =
      [256*N+1,(x-2)-(64*N-2),y-16*N] := by
  have NV' : V.reverse≠[] := by simpa using NV
  cases E : V.reverse with
  | nil => exact (NV' E).elim
  | cons z T =>
    have L' := congrArg List.length E
    simp only [List.length_reverse,List.length_cons] at L'
    have LX : ((T.map (fun v => (v-3)/2))++[u-1]).length=V.length := by simpa only
      [List.length_append,List.length_map,List.length_cons,List.length_nil] using L'.symm
    rw [h452FirstPeelLayout]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,List.append_assoc,E]
    rw [sealedDebit,LX,show 2*((y-3)/2)+3=y by omega]
    rfl
#print axioms h452FirstPeelLayoutTakeThree
end
section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
/-- The first three words on the bare-peel tape, including both
controlling widths for the second cut, are determined by the
oldest reset-seven pair, independently of the untracked middle. -/
theorem h452FirstPeelHeadFromResetTail (j u : Nat) (Y cS : List Nat)
    (LY : Y.length=352)
    (Ancestor : cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
      (Y++[48*4^(j+365)+2783241,64*4^(j+365)+1])).drop 2) :
    let N := 4^(j+365)
    let C := 76250534*4^352
    (h452FirstPeelLayout u cS).take 3 =
      [256*N+1,64*N+1-4*C,16*N+C+2783241] := by
  let N := 4^(j+365)
  let C := 76250534*4^352
  let bill := 16*4^(j+13)-76250534
  let V := (cS.take (j+15))++(dTwoFloorDepositSweep bill Y).drop 2
  have P13 : 76250534≤16*4^(j+13) :=
    Nat.le_trans (by decide : 76250534≤16*4^13)
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega)))
  have P : 16*N=16*4^(j+13)*4^352 := by
    dsimp only [N]
    rw [show j+365=(j+13)+352 by omega,Nat.pow_add,←Nat.mul_assoc]
  have E : bill*4^Y.length=16*N-C := by
    rw [LY,P]
    dsimp only [bill,C]
    rw [Nat.sub_mul]
  have CC : C≤16*N := by
    rw [P]
    exact Nat.mul_le_mul_right _ P13
  have P' : clockSweep (bill*4^Y.length) [48*N+2783241,64*N+1]
      =[32*N+C+2783241,128*N+1-4*C] := by
    rw [E]
    simp only [clockSweep,List.cons.injEq,and_true]
    constructor <;> omega
  have Q : ∀ (k : Nat) (A : List Nat), (dTwoFloorDepositSweep k A).length=A.length := by
    intro k A
    induction A generalizing k with
    | nil => rfl
    | cons a A ih => simp [dTwoFloorDepositSweep,ih]
  have AA : cS.drop (j+15)=
      (dTwoFloorDepositSweep bill Y).drop 2++[32*N+C+2783241,128*N+1-4*C] := by
    change cS.drop (j+15)=(clockSweep bill (Y++[48*N+2783241,64*N+1])).drop 2 at Ancestor
    rw [dTwoFloorSweepPrefix _ _ _ (by simp),P',List.drop_append_of_le_length (by rw [Q,LY]; decide)] at Ancestor
    exact Ancestor
  have L : cS.length=j+367 := by
    have H := congrArg List.length AA
    simp only [List.length_drop,List.length_append,List.length_cons,List.length_nil,Q,LY] at H
    omega
  have Form : cS=V++[32*N+C+2783241,128*N+1-4*C] := by
    calc
      _ = cS.take (j+15)++cS.drop (j+15) := (List.take_append_drop _ _).symm
      _ = _ := by rw [AA]; simp only [V,List.append_assoc]
  have VLen : V.length=j+365 := by
    have S := congrArg List.length Form
    simp only [List.length_append,List.length_cons,List.length_nil,L] at S
    omega
  have NV : V≠[] := by intro Z; simp [Z] at VLen
  have CE : C%2=0 := by dsimp only [C]
  have Out := h452FirstPeelLayoutTakeThree u (128*N+1-4*C) (32*N+C+2783241) V NV
    (by omega) (by omega)
  change (h452FirstPeelLayout u cS).take 3 = _
  rw [Form,Out,VLen]
  change [256*N+1,((128*N+1-4*C)-2)-(64*N-2),32*N+C+2783241-16*N]=_
  simp only [List.cons.injEq,and_true]
  have N0 : 1≤N := Nat.one_le_pow _ _ (by decide)
  constructor <;> omega

#print axioms h452FirstPeelHeadFromResetTail
end
section
/-- The remaining leading normalization coefficients depend only on
these four further inherited rails. The rest of the tape stays
opaque while the first seven coordinates are identified exactly. -/
theorem h452FirstPeelLayoutTakeSeven (u x y z r s t : Nat) (V : List Nat)
    (HY : y%2=1 ∧ 3≤y) (HZ : z%2=1 ∧ 3≤z)
    (HR : r%2=1 ∧ 3≤r) (HS : s%2=1 ∧ 3≤s) (HT : t%2=1 ∧ 3≤t) :
    let N := 4^V.length
    (h452FirstPeelLayout u (V++[t,s,r,z,y,x])).take 7 =
      [65536*N+1,(x-2)-(16384*N-2),y-4096*N,z-1024*N,
        r-256*N,s-64*N,t-16*N] := by
  let U := (V.reverse.map (fun v => (v-3)/2))++[u-1]
  have L : U.length=V.length+1 := by simp [U]
  have E : (V++[t,s,r,z,y,x]).reverse=x::y::z::r::s::t::V.reverse := by simp
  rw [h452FirstPeelLayout,E]
  simp only [List.map_cons,List.cons_append,List.length_cons]
  change ((256*4^(U.length+3)+1)::((x-2)-(64*4^(U.length+3)-2))::
      sealedDebit (((y-3)/2)::((z-3)/2)::((r-3)/2)::((s-3)/2)::((t-3)/2)::U)).take 7 = _
  have K : U≠[] := by simp [U]
  obtain ⟨a,A,EU⟩ := List.exists_cons_of_ne_nil K
  rw [EU] at L
  simp only [List.length_cons,Nat.add_right_cancel_iff] at L
  rw [EU]
  simp only [sealedDebit,List.take_succ_cons,List.take_zero,List.length_cons,List.cons.injEq,and_true]
  simp only [L,Nat.pow_succ]
  repeat' apply And.intro
  all_goals omega
#print axioms h452FirstPeelLayoutTakeSeven
end
section
/-- Full seven-coordinate entrance vector in the units of the
oldest inherited reset-seven suffix. -/
theorem h452FirstPeelSevenArithmetic (n c u : Nat) (V : List Nat)
    (N : 881249≤n) (C : c≤64*n) (Even : c%2=0) (NV : 4^V.length=4*n) :
    let S := clockSweep (64*n-c)
      [192*n-25,8960*n-317,27648*n-34801,241664*n-881249,
       49152*n+2783241,65536*n+1]
    (h452FirstPeelLayout u (V++S)).take 7 =
      [262144*n+1,65536*n+1-1024*c,16384*n+256*c+2783241,
       233472*n+64*c-881249,25600*n+16*c-34801,8448*n+4*c-317,64*n+c-25] := by
  have E : clockSweep (64*n-c)
      [192*n-25,8960*n-317,27648*n-34801,241664*n-881249,
       49152*n+2783241,65536*n+1] =
      [128*n+c-25,8704*n+4*c-317,26624*n+16*c-34801,
       237568*n+64*c-881249,32768*n+256*c+2783241,131072*n+1-1024*c] := by
    simp only [clockSweep,List.cons.injEq,and_true]
    omega
  dsimp only
  rw [E,h452FirstPeelLayoutTakeSeven,NV]
  · simp only [List.cons.injEq,and_true]
    omega
  all_goals constructor <;> omega
#print axioms h452FirstPeelSevenArithmetic
end
section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
/-- Use the four inherited reset rails together with the old terminal
pair to identify all seven controlling words, despite an arbitrary
remaining packet at the cut. -/
theorem h452FirstPeelFullHeadFromResetTail (j u : Nat) (Y0 cS : List Nat)
    (LY : Y0.length=348)
    (Ancestor :
      let n := 4^(j+360)
      let Y := Y0++[192*n-25,8960*n-317,27648*n-34801,241664*n-881249]
      cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
        (Y++[48*4^(j+365)+2783241,64*4^(j+365)+1])).drop 2) :
    let n := 4^(j+360)
    let c := 76250534*4^348
    (h452FirstPeelLayout u cS).take 7 =
      [262144*n+1,65536*n+1-1024*c,16384*n+256*c+2783241,
       233472*n+64*c-881249,25600*n+16*c-34801,8448*n+4*c-317,64*n+c-25] := by
  let n := 4^(j+360)
  let c := 76250534*4^348
  let b := 16*4^(j+13)-76250534
  let Old := [192*n-25,8960*n-317,27648*n-34801,241664*n-881249,
       49152*n+2783241,65536*n+1]
  let V := (cS.take (j+15))++(dTwoFloorDepositSweep b Y0).drop 2
  have P : 4^(j+365)=1024*n := by
    dsimp only [n]
    rw [show j+365=(j+360)+5 by omega,Nat.pow_add,show (4:Nat)^5=1024 by decide,Nat.mul_comm]
  have EE : b*4^Y0.length=64*n-c := by
    rw [LY]
    dsimp only [n,c,b]
    rw [Nat.sub_mul,Nat.mul_assoc 16,←Nat.pow_add,
      show j+13+348=(j+360)+1 by omega,Nat.pow_succ,
      show ∀ a : Nat, 16*(a*4)=64*a by intro a; omega]
  change cS.drop (j+15)=(clockSweep b
      ((Y0++[192*n-25,8960*n-317,27648*n-34801,241664*n-881249])++
        [48*4^(j+365)+2783241,64*4^(j+365)+1])).drop 2 at Ancestor
  have A : (Y0++[192*n-25,8960*n-317,27648*n-34801,241664*n-881249])++
        [48*4^(j+365)+2783241,64*4^(j+365)+1]=Y0++Old := by
    have P48 : 48*4^(j+365)=49152*n := by rw [P,←Nat.mul_assoc]
    have P64 : 64*4^(j+365)=65536*n := by rw [P,←Nat.mul_assoc]
    simp only [P48,P64,List.append_assoc,List.cons_append,List.nil_append,Old]
  have Q : ∀ (k : Nat) (A : List Nat), (dTwoFloorDepositSweep k A).length=A.length := by
    intro k A
    induction A generalizing k with
    | nil => rfl
    | cons a A ih => simp [dTwoFloorDepositSweep,ih]
  rw [A,dTwoFloorSweepPrefix _ _ _ (by simp [Old]),EE,
    List.drop_append_of_le_length (by rw [Q,LY]; decide)] at Ancestor
  have L : cS.length=j+367 := by
    have H := congrArg List.length Ancestor
    simp only [List.length_drop,List.length_append,clockSweep_length,Old,List.length_cons,
      List.length_nil,Q,LY] at H
    omega
  have Form : cS=V++clockSweep (64*n-c) Old := by
    calc
      _ = cS.take (j+15)++cS.drop (j+15) := (List.take_append_drop _ _).symm
      _ = _ := by rw [Ancestor]; simp only [V,List.append_assoc]
  have LL : V.length=j+361 := by
    have S := congrArg List.length Form
    simp only [List.length_append,clockSweep_length,Old,List.length_cons,List.length_nil,L] at S
    omega
  have NV : 4^V.length=4*n := by simpa only [LL,Nat.pow_succ,n] using Nat.mul_comm (4^(j+360)) 4
  have NN : 881249≤n := Nat.le_trans (by decide : 881249≤(4:Nat)^10)
    (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega))
  have CC : c≤64*n := by
    dsimp only [n,c]
    rw [show j+360=(j+12)+348 by omega,Nat.pow_add,←Nat.mul_assoc]
    apply Nat.mul_le_mul_right _
    exact Nat.le_trans (by decide : 76250534≤64*4^12)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega)))
  have Even : c%2=0 := by dsimp only [c]
  change (h452FirstPeelLayout u cS).take 7 = _
  rw [Form]
  exact h452FirstPeelSevenArithmetic n c u V NN CC Even NV
#print axioms h452FirstPeelFullHeadFromResetTail
end
section
set_option maxRecDepth 8192
/-- Expose the calibrated suffix of the actual first-cut older
packet, even though its marked cut changes the inner position. -/
theorem h452FirstCutOlderDepositSuffix (j p q a b c d mark : Nat)
    (U P Q : List Nat) (LU : U.length=j+361) (LP : P.length=j+12)
    (Real : (peelDonors p q (a::b::c::d::U)).reverse=P++mark::Q)
    (PP : 2*p+3=61440*4^U.length-881249)
    (PQ : 2*q+3=7168*4^U.length-34801)
    (PA : 2*a+3=2304*4^U.length-317)
    (PB : 2*b+3=64*4^U.length-25) :
    let n := 4^(j+360)
    ∃ B, B.length=348 ∧
      debitPrefix (6+4*peelCharge 14 P.length) Q=
        B++[192*n-25,8960*n-317,27648*n-34801,241664*n-881249] := by
  let n := 4^(j+360)
  let X := debitPrefix 14 P
  let w := mark-peelCharge 14 P.length
  let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
  let S := [192*n-25,8960*n-317,27648*n-34801,241664*n-881249]
  obtain ⟨V,V0⟩ := h452FirstCutInheritsFour p q a b c d U PP PQ PA PB
  have E : 4^U.length=4*n := by
    calc
      _ = 4^((j+360)+1) := congrArg (fun m : Nat => 4^m) LU
      _ = _ := by rw [Nat.pow_succ]; exact Nat.mul_comm n 4
  rw [E,show ∀ x : Nat, 48*(4*x)=192*x by intro x; omega,
    show ∀ x : Nat, 2240*(4*x)=8960*x by intro x; omega,
    show ∀ x : Nat, 6912*(4*x)=27648*x by intro x; omega,
    show ∀ x : Nat, 60416*(4*x)=241664*x by intro x; omega] at V0
  have R : debitPrefix 14 (peelDonors p q (a::b::c::d::U)).reverse=(X++[w])++Y := by
    rw [Real,dTwoLaterDebitPrefixAppend,List.append_assoc]
    rfl
  have DLen : (debitPrefix 14 (peelDonors p q (a::b::c::d::U)).reverse).length=j+365 := by
    rw [dTwoLaterDebitPrefixLength,List.length_reverse,peelDonors_length]
    simp only [List.length_cons,LU]
  have XLen : (X++[w]).length=j+13 := by
    simp only [X,dTwoLaterDebitPrefixLength,List.length_append,List.length_cons,List.length_nil,LP]
  have VLen : V.length=j+361 := by
    rw [V0] at DLen
    simp only [List.length_append,List.length_cons,List.length_nil] at DLen
    omega
  have Suf : Y=V.drop (X++[w]).length++S :=
    h452TailSharesSuffix (X++[w]) Y V S (R.symm.trans V0) (by omega)
  refine ⟨V.drop (X++[w]).length,?_ ,Suf⟩
  rw [List.length_drop,VLen,XLen]
  omega
#print axioms h452FirstCutOlderDepositSuffix
end
section
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
/-- Reset seven through the first peel under bounds on its two raw
deposited packets. The old terminal rail supplies the pivot exactly,
rather than requiring another independent entrance guard. -/
theorem bH452LaterBuriedResetSevenThroughFirstPeelExact {n : Nat}
    (j m a p q f u : Nat) (U P Q : List Nat)
    (W : 3*m+76250530=136*4^(j+14)) (LU : U.length=j+365) (LP : P.length=j+12)
    (Real : (peelDonors p q U).reverse=P++(m-44*4^(j+14)-3)::Q)
    (PRaw : dTwoFloorDepositBudget 128 P)
    (QRaw : dTwoFloorDepositBudget (48*4^(j+13)) Q)
    (A0 : 2*a+3=64*4^U.length+2783241)
    (End : peelEnd p q U=(f,u+1)) (F : 15≤f) (UP : 2≤u)
    (H : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
         peelLeft [(.Z,1),(.W,1),(.O,1)] U,[(.O,0)]⟩) :
    let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
    ∃ (t : Nat) (cS : List Nat), n≤t ∧
      cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
        (Y++[48*4^(j+365)+2783241,64*4^(j+365)+1])).drop 2 ∧
      (h452FirstPeelLayout u cS).take 3 =
        [256*4^(j+365)+1,64*4^(j+365)+1-4*(76250534*4^352),
          16*4^(j+365)+76250534*4^352+2783241] ∧
      (∀ w∈h452FirstPeelLayout u cS, w%2=1) ∧
      MacroAt t ⟨.mBR,passWidthStack (h452FirstPeelLayout u cS) [(.W,1),(.O,1)],[(.O,0)]⟩ := by
  let X := debitPrefix 14 P
  let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
  let w := (m-44*4^(j+14)-3)-peelCharge 14 P.length
  let A := ((2*f+1)-2)::X
  let R := Y++clockSweep (16*4^U.length-2) [2*a+1,9]
  let bill := 32*4^(j+13)-76250534
  obtain ⟨BP,BQ⟩ := h452FirstPeelGuardFromRaw j P Q LP PRaw QRaw
  have SC : 64*4^P.length≤bill := by
    have N0 : 1191415≤(4:Nat)^(j+12) :=
      Nat.le_trans (by decide : 1191415≤(4:Nat)^12)
        (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega))
    have E : (4:Nat)^(j+13)=4^(j+12)*4 := by
      exact Nat.pow_succ 4 (j+12)
    change 64*4^P.length≤32*4^(j+13)-76250534
    rw [LP,E]
    exact (by omega : 64*4^(j+12)≤32*(4^(j+12)*4)-76250534)
  have Bv : ClockBudget (peelCharge 30 U.length) [2*a+1,9] := by
    rw [peelCharge_formula]
    change (2*a+1)%2=1 ∧ (30+2)*4^U.length-2+1≤2*a+1 ∧ 9%2=1
    omega
  have FI := bH452LaterBuriedResetSevenToFirstCut j m a p q f u U P Q W LU LP Real
    (dTwoFloorDepositBudgetMono (by decide : 48≤112) _ BP)
    (dTwoFloorDepositBudgetMono SC Y BQ) Bv End (by omega) H
  change A.length=j+13 ∧ R.length=354 ∧ 3*(w+1)+76250530=4^(j+14) ∧
    ClockBudget 4 (A++(4*4^A.length+1)::R) ∧ dTwoFloorDepositBudget 12 A ∧
    MacroAt (n+(1152*arcPow U+40-U.length))
      ⟨.mBR,(.O,2)::(.W,2*u+4)::[(.Z,0),(.W,0)],oddRelayFeed (A++w::R)⟩ at FI
  obtain ⟨LA,LR,Residue,V,_,Cut⟩ := FI
  have BA : dTwoFloorDepositBudget 28 A := by
    change ((2*f+1)-2)%2=1 ∧ 29≤(2*f+1)-2 ∧ dTwoFloorDepositBudget 112 X
    exact ⟨by omega,by omega,BP⟩
  have LY : Y.length=352 := by
    have H := congrArg List.length Real
    simp only [List.length_reverse,peelDonors_length,List.length_append,List.length_cons,LU,LP] at H
    exact (dTwoLaterDebitPrefixLength _ _).trans (by omega)
  have RV : R=Y++[48*4^(j+365)+2783241,64*4^(j+365)+1] := by
    dsimp only [R]
    rw [h452FirstCutLastInherited _ _ A0,LU]
  obtain ⟨RB,PV⟩ := h452FirstPeelRightTailBudget j bill Y LY (by dsimp only [bill]; omega) BQ
  rw [←RV] at RB PV
  have CB := h452FirstPeelExactBill j w Residue
  have B : bill=4*(w-1)+(70156090+dTwoShortWithResidual 26 j*4^13) := by
    dsimp only [bill]
    omega
  rw [B] at RB
  obtain ⟨t,L,Time,Anc,Odd,At⟩ := bH452LaterBuriedCutThroughFirstPeel j u w A R LA (by omega)
    Residue V BA RB UP PV Cut
  have T := dTwoFloorVirtualReserveSlack j w Residue
  have E : 4*(w-1)+(70156090+dTwoShortWithResidual 10 j*4^13)=16*4^(j+13)-76250534 := by omega
  rw [E,RV] at Anc
  exact ⟨t,L,by omega,Anc,h452FirstPeelHeadFromResetTail j u Y L LY Anc,Odd,At⟩

#print axioms bH452LaterBuriedResetSevenThroughFirstPeelExact
end
section
theorem h452FirstPeelLayoutLength (u : Nat) (R : List Nat) (N : 3≤R.length) :
    (h452FirstPeelLayout u R).length=R.length+2 := by
  have K : 3≤R.reverse.length := by simpa only [List.length_reverse] using N
  cases E : R.reverse with
  | nil => simp [E] at K
  | cons x S =>
    cases S with
    | nil => simp [E] at K
    | cons y S =>
      cases S with
      | nil => simp [E] at K
      | cons z S =>
        have Q := congrArg List.length E
        simp only [List.length_reverse,List.length_cons] at Q
        rw [h452FirstPeelLayout,E]
        have LL : ∀ A : List Nat, (sealedDebit A).length=A.length := by
          intro A
          induction A with
          | nil => rfl
          | cons x A ih =>
            cases A with
            | nil => rfl
            | cons y T => simp only [sealedDebit,List.length_cons,ih]
        simp only [List.length_cons,LL,List.length_append,List.length_map,List.length_nil]
        omega
#print axioms h452FirstPeelLayoutLength
end
section
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000
/-- With the four ancient reset widths calibrated, the sharp first
peel preserves every coordinate needed at the next entry. -/
theorem bH452LaterBuriedResetSevenThroughFirstPeelFullHead {n : Nat}
    (j m a p q f u b0 b1 b2 b3 : Nat) (U P Q : List Nat)
    (W : 3*m+76250530=136*4^(j+14)) (LU : U.length=j+361) (LP : P.length=j+12)
    (Real : (peelDonors p q (b0::b1::b2::b3::U)).reverse=P++(m-44*4^(j+14)-3)::Q)
    (PRaw : dTwoFloorDepositBudget 128 P)
    (QRaw : dTwoFloorDepositBudget (48*4^(j+13)) Q)
    (A0 : 2*a+3=64*4^(b0::b1::b2::b3::U).length+2783241)
    (P0 : 2*p+3=61440*4^U.length-881249)
    (Q0 : 2*q+3=7168*4^U.length-34801)
    (B0 : 2*b0+3=2304*4^U.length-317)
    (B1 : 2*b1+3=64*4^U.length-25)
    (End : peelEnd p q (b0::b1::b2::b3::U)=(f,u+1)) (F : 15≤f) (UP : 2≤u)
    (H : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
         peelLeft [(.Z,1),(.W,1),(.O,1)] (b0::b1::b2::b3::U),[(.O,0)]⟩) :
    let N := 4^(j+360)
    let C := 76250534*4^348
    let Head := [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
                 233472*N+64*C-881249,25600*N+16*C-34801,8448*N+4*C-317,64*N+C-25]
    ∃ (t : Nat) (V : List Nat), n≤t ∧ V.length=j+362 ∧
      MacroAt t ⟨.mBR,passWidthStack (Head++V.map (fun d => 2*d+1))
        [(.W,1),(.O,1)],[(.O,0)]⟩ := by
  let U' := b0::b1::b2::b3::U
  have LU' : U'.length=j+365 := by simp only [U',List.length_cons,LU]
  obtain ⟨t,cS,Pos,Anc,_,Odd,At⟩ := bH452LaterBuriedResetSevenThroughFirstPeelExact
    j m a p q f u U' P Q W LU' LP Real PRaw QRaw A0 End F UP H
  obtain ⟨B,LB,YS⟩ := h452FirstCutOlderDepositSuffix j p q b0 b1 b2 b3
    (m-44*4^(j+14)-3) U P Q LU LP Real P0 Q0 B0 B1
  rw [YS] at Anc
  have Head := h452FirstPeelFullHeadFromResetTail j u B cS LB Anc
  have Len : cS.length=j+367 := by
    have H := congrArg List.length Anc
    simp only [List.length_drop,clockSweep_length,List.length_append,LB,List.length_cons,List.length_nil] at H
    omega
  have LayoutLen : (h452FirstPeelLayout u cS).length=j+369 := by
    rw [h452FirstPeelLayoutLength u cS (by omega),Len]
  let Rest := (h452FirstPeelLayout u cS).drop 7
  have O : ∀ w∈Rest, w%2=1 := by
    intro w M
    exact Odd w (List.mem_of_mem_drop M)
  obtain ⟨V,VLen,VE⟩ := h452OddWidthsAreDoublings Rest O
  have LL : V.length=j+362 := by
    rw [VLen]
    dsimp only [Rest]
    rw [List.length_drop,LayoutLen]
    omega
  refine ⟨t,V,Pos,LL,?_⟩
  have TA := List.take_append_drop 7 (h452FirstPeelLayout u cS)
  rw [Head,show (h452FirstPeelLayout u cS).drop 7=V.map (fun d => 2*d+1) from VE] at TA
  rw [TA]
  exact At
#print axioms bH452LaterBuriedResetSevenThroughFirstPeelFullHead
end
