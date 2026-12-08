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
