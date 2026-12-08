/-- Coordinate of the retired head in the exceptional-width family,
    at a fixed width scale. Later ordinary cycles keep that scale. -/
def agedHeadWidth (D age : Nat) : Nat :=
  (2932*D+15250106)/3-age*(7*D/2)

/-- The selected word first falls below the ordinary whole-arc
    reserve at age 279, but remains above the three-sweep reserve. -/
theorem agedHeadFirstShort (D : Nat) (D0 : 30500218≤D) (he : D%4=0) :
    (∀ a, a≤278 → D+2≤agedHeadWidth D a) ∧
    agedHeadWidth D 279=(5*D/2+15250106)/3 ∧
    3*D/4+2≤agedHeadWidth D 279 ∧ agedHeadWidth D 279<D+2 := by
  have E : agedHeadWidth D 279=(5*D/2+15250106)/3 := by
    unfold agedHeadWidth
    omega
  refine ⟨?_, E, ?_, ?_⟩
  · intro a ha
    unfold agedHeadWidth
    have H := Nat.mul_le_mul_right (7*D/2) ha
    omega
  · rw [E]
    omega
  · rw [E]
    omega

/-- The selected word after exactly three low-reserve sweeps.
    The deposition form loses a further three units in stored width. -/
def agedFourthStored (P : Nat) : Nat :=
  (16*P+15250106)/3-3

/-- At scale D=64P, the historical width pays a complete earlier
    debit 2P−2 and the following short-core debit 2P. The following
    tall-core debit 4P cannot then be paid. This arithmetic isolates
    the first unpaid core if the trajectory stays in the normal
    peel up to these charges. -/
theorem agedFourthShortFitsTallFails (P : Nat) (HP : 7625054≤P) :
    agedHeadWidth (64*P) 279-48*P-3=agedFourthStored P ∧
    2*P-2+1≤agedFourthStored P ∧
    2*P+1≤agedFourthStored P-(2*P-2) ∧
    agedFourthStored P-(2*P-2)-2*P<4*P+1 := by
  unfold agedHeadWidth agedFourthStored
  have E : 7*(64*P)/2=224*P := by omega
  rw [E]
  exact ⟨by omega,by omega,by omega,by omega⟩

/-- Each ordinary cycle that advances the index and quadruples N
    preserves this old word's width scale. -/
theorem donorWidthPlace (D j : Nat) :
    (4*(D*4^(j+1)))/4^(j+2)=D := by
  have P : 0<4^(j+2) := Nat.pow_pos (by decide)
  rw [show 4*(D*4^(j+1))=D*4^(j+2) by
    change 4*(D*4^(j+1))=D*4^((j+1)+1)
    rw [Nat.pow_succ 4 (j+1)]
    ac_rfl]
  exact Nat.mul_div_cancel D P

#print axioms agedHeadFirstShort
#print axioms agedFourthShortFitsTallFails
#print axioms donorWidthPlace

/-- A nonterminal right clock at a specified depth must pay the
    corresponding power-of-four charge. -/
theorem clockBudget_middle (j b c : Nat) (A R : List Nat)
    (H : ClockBudget j (A++b::c::R)) : j*4^A.length+1≤b := by
  induction A generalizing j with
  | nil =>
    change ClockBudget j (b::c::R) at H
    simpa only [List.length_nil,Nat.pow_zero,Nat.mul_one] using H.2.1
  | cons a A ih =>
    have H0 : ClockBudget (4*j) (A++b::c::R) := by
      cases A <;> exact H.2.2
    have H1 := ih (4*j) H0
    rw [List.length_cons,Nat.pow_succ]
    have K : j*(4^A.length*4)=(4*j)*4^A.length := by ac_rfl
    rwa [K]

private def sweepOlderPrefix (j : Nat) : List Nat → List Nat
  | [] => []
  | a::A => (a-j)::sweepOlderPrefix (4*j) A

private theorem sweepOlderPrefix_length (j : Nat) (A : List Nat) :
    (sweepOlderPrefix j A).length=A.length := by
  induction A generalizing j with
  | nil => rfl
  | cons a A ih => simp only [sweepOlderPrefix,List.length_cons,ih]

private theorem clockSweep_middle (j b c : Nat) (A R : List Nat) :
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

/-- At the aged packet's final seal, completing a payable short
    core leaves the old word too small for the first tall core. -/
theorem agedSealTallBudgetFails (A R : List Nat) (c : Nat)
    (HP : 7625054≤4^A.length) :
    let P := 4^A.length
    let b := agedFourthStored P-(2*P-2)
    ¬ ClockBudget 4 (clockSweep 2 (A++b::c::R)) := by
  let P := 4^A.length
  let b := agedFourthStored P-(2*P-2)
  change ¬ ClockBudget 4 (clockSweep 2 (A++b::c::R))
  intro B
  rw [clockSweep_middle] at B
  cases E : clockSweep (4*(2*4^A.length)) (c::R) with
  | nil =>
    have L := clockSweep_length (4*(2*4^A.length)) (c::R)
    rw [E,List.length_nil,List.length_cons] at L
    omega
  | cons d S =>
    rw [E] at B
    have H := clockBudget_middle 4 (b-2*P) d (sweepOlderPrefix 2 A) S B
    rw [sweepOlderPrefix_length] at H
    have D := (agedFourthShortFitsTallFails P HP).2.2.2
    exact (Nat.not_lt_of_ge H) D

#print axioms clockBudget_middle
#print axioms agedSealTallBudgetFails

/-- First D2 sweep with a twelve-unit geometric reserve. The fourth
sweep can later fail, even though this whole sweep is proved. -/
theorem dTwoLowPass1 {n : Nat} (x y : Nat) (xs : List Nat)
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,48*arcPow xs+2*x)::(.Z,1)::
        passWidthStack (geoWidths 12 (y::xs)) passBase,
      [(.W,1),(.O,1),(.W,256*arcPow xs-1),(.O,1),(.W,9)]⟩) :
    MacroAt (n+(4608*arcPow xs+6*xs.length+38))
      ⟨.mBR,passWidthStack ((256*arcPow xs+9)::(192*arcPow xs-1)::
        geoWidths 8 ((x+1)::y::xs)) passBase,[(.O,0)]⟩ := by
  let P := arcPow xs
  have Ppos : 1≤P := arcPow_pos xs
  have HG := geoWidths_peelLeft 6 xs passBase (by decide)
  have ss : geoArgs 6 ((x+1)::y::xs)=(24*P+x)::(6*P-1+y)::geoArgs 6 xs := by
    rw [geoArgs_twoHead]
    change (6*(4*P)-1+(x+1))::(6*P-1+y)::geoArgs 6 xs=_
    rw [show 6*(4*P)-1+(x+1)=24*P+x by omega]
  have hb : peelInsertBudget (24*P+x) (6*P-1+y) (geoArgs 6 xs) :=
    peelBudget_of_args _ _ _ (ss ▸ geoArgs_budget 6 ((x+1)::y::xs) (by decide))
  have BC : ClockBudget (peelNeed ((geoArgs 6 xs).length+1)) [256*P-3,17] := by
    rw [geoArgs_length]
    refine ⟨by omega,?_,by change 17%2=1; decide⟩
    unfold peelNeed
    rw [Nat.pow_succ]
    change 16*(P*4)-2<256*P-3
    omega
  have H := dTwoEntersPeel (n:=n) (128*P-2) (24*P-1+x) (6*P+y)
    (peelLeft ((.Z,1)::passBase) (geoArgs 6 xs))
  have h0 := H (by
    rw [←HG]
    have A : 2*(24*P-1+x)+2=48*P+2*x := by omega
    have B : 2*(6*P+y)+1=12*P+2*y+1 := by omega
    have C : 2*(128*P-2)+3=256*P-1 := by omega
    rw [A,B,C]
    simpa [passWidthStack,geoWidths,P,arcPow] using h)
  have hh : MacroAt (n+148)
       (peelFrame (24*P+x) (6*P-1+y) (peelLeft ((.Z,1)::passBase) (geoArgs 6 xs)) [256*P-3,17]) := by
    have A : 2*(24*P-1+x)+3=2*(24*P+x)+1 := by omega
    have B : 2*(6*P+y)=2*(6*P-1+y)+2 := by omega
    have C : 2*(128*P-2)+1=256*P-3 := by omega
    rw [A,B,C] at h0
    simpa [peelFrame,corePack] using h0
  have hh' := shortFrameSettles (24*P+x) (6*P-1+y) (256*P-3) (geoArgs 6 xs) [17] hb BC hh
  have V : (clockSweep (64*4^(geoArgs 6 xs).length-2) [256*P-3,17]).reverse =
      [256*P+9,192*P-1] := by
    rw [geoArgs_length]
    change [17+4*(64*P-2),(256*P-3)-(64*P-2)]=_
    rw [show 17+4*(64*P-2)=256*P+9 by omega,show 256*P-3-(64*P-2)=192*P-1 by omega]
  rw [V,←ss,geoArgs_sealed 6 _ (by decide)] at hh'
  simp only [geoArgs_length,List.length_cons,List.length_nil,Nat.zero_add] at hh'
  have T : 288*4^(1+xs.length+1)-36*4^1+6*xs.length+7*1+27=4608*P+6*xs.length+38-148 := by
    rw [show 1+xs.length+1=xs.length+2 by omega,Nat.pow_add]
    change 288*(P*16)-144+6*xs.length+7+27=_
    omega
  rw [T] at hh'
  have K : n+148+(4608*P+6*xs.length+38-148)=n+(4608*P+6*xs.length+38) := by omega
  rw [K] at hh'
  simpa [P,passBase] using hh'

#print axioms dTwoLowPass1

theorem bLowClosedThirdPass {n : Nat} (x y z : Nat) (xs : List Nat)
    (h : MacroAt n ⟨.mBR,passWidthStack ((1024*arcPow (z::xs)+1)::9::(128*arcPow (z::xs)-1)::
      ((32*arcPow (z::xs)+2*x+3)::(8*arcPow (z::xs)+2*y+1)::geoWidths 4 (z::xs))) passBase,[(.O,0)]⟩) :
    MacroAt (n+(18432*arcPow (z::xs)+6*(z::xs).length+1956))
      ⟨.mBR,passWidthStack ((1024*arcPow (z::xs)+105)::(768*arcPow (z::xs)-25)::
        (64*arcPow (z::xs)+1)::(16*arcPow (z::xs)+2*x+3)::(4*arcPow (z::xs)+2*y+1)::geoWidths 0 (z::xs)) passBase,[(.O,0)]⟩ := by
  let Q := arcPow xs
  let P := arcPow (z::xs)
  have Qp : 1≤Q := arcPow_pos xs
  have Pp : 1≤P := arcPow_pos (z::xs)
  have PP : P=4*Q := by simp [P,Q,arcPow,Nat.pow_succ,Nat.mul_comm]
  have h0 := bThirdPassBridge P x y (2*Q+z) ((.Z,1)::passWidthStack (geoWidths 4 xs) passBase)
    Pp (by omega) (by
      have CJ : 4*4^xs.length+2*z+1=2*(2*Q+z)+1 := by change 4*Q+2*z+1=_; omega
      simpa only [P,geoWidths,passWidthStack,List.foldr_cons,CJ] using h)
  let A := geoArgs 2 xs
  have HA : geoArgs 2 (y::z::xs)=(2*P-1+y)::(2*Q-1+z)::A := rfl
  have B : peelInsertBudget (4*P-1+y) (2*Q-1+z) A := by
    apply peelBudget_of_args
    have H := geoArgs_budget 2 xs (by decide)
    change peelArgsBudget ((4*P-1+y)::(2*Q-1+z)::geoArgs 2 xs)
    constructor
    · change 2*4^((2*Q-1+z)::geoArgs 2 xs).length≤(4*P-1+y)+1
      simp only [List.length_cons,geoArgs_length,Nat.pow_succ]
      change 2*(Q*4)≤_
      omega
    · constructor
      · change 2*4^(geoArgs 2 xs).length≤(2*Q-1+z)+1
        rw [geoArgs_length]
        change 2*Q≤_
        omega
      · exact H
  have C : ClockBudget (peelNeed (A.length+1)) [32*P+2*x+1,128*P-7,1024*P-57,233] := by
    have HN : peelNeed (A.length+1)=16*P-2 := by
      simp only [A,geoArgs_length,peelNeed,Nat.pow_succ]
      change 16*(Q*4)-2=_
      omega
    rw [HN]
    refine ⟨by omega,by omega,⟨by omega,by omega,⟨by omega,by omega,?_⟩⟩⟩
    change 233%2=1
    decide
  have HL := geoWidths_peelLeft 2 xs passBase (by decide)
  have h1 := shortFrameSettles (4*P-1+y) (2*Q-1+z) (32*P+2*x+1) A [128*P-7,1024*P-57,233] B C (by
    have U : 2*(4*P-1+y)+1=8*P+2*y-1 := by omega
    have V : 2*(2*Q-1+z)+2=2*(2*Q+z) := by omega
    simp only [U,V,peelFrame,corePack]
    change (.Z,1)::passWidthStack (geoWidths 4 xs) passBase=peelLeft [(.Z,1),(.W,1),(.O,1)] A at HL
    rw [← HL]
    exact h0)
  have GC : 64*4^A.length-2=16*P-2 := by
    simp only [A,geoArgs_length]; change 64*Q-2=_; omega
  have E : (clockSweep (64*4^A.length-2) [32*P+2*x+1,128*P-7,1024*P-57,233]).reverse =
      [1024*P+105,768*P-25,64*P+1,16*P+2*x+3] := by
    rw [GC]
    change [233+4*(4*(4*(16*P-2))),1024*P-57-4*(4*(16*P-2)),
      128*P-7-4*(16*P-2),32*P+2*x+1-(16*P-2)]=_
    simp only [List.cons.injEq,and_true]
    repeat' constructor <;> omega
  have HZ : geoArgs 2 (z::xs)=(2*Q-1+z)::A := rfl
  have HW : sealedDebit ((4*P-1+y)::(2*Q-1+z)::A)=
      (4*P+2*y+1)::geoWidths 0 (z::xs) := by
    rw [sealedDebit_cons_of_nonempty _ (by simp),←HZ,geoArgs_sealed 2 _ (by decide),geoArgs_length]
    change (2*(4*P-1+y)+3-16*4^xs.length)::geoWidths (2*2-4) (z::xs)=_
    have J : 2*(4*P-1+y)+3-16*Q=4*P+2*y+1 := by omega
    rw [show 4^xs.length=Q by rfl,J]
  rw [E,HW] at h1
  have K : n+4218+(288*4^((List.length [128*P-7,1024*P-57,233])+A.length+1)
        -36*4^(List.length [128*P-7,1024*P-57,233])+6*A.length+7*(List.length [128*P-7,1024*P-57,233])+27)
      = n+(18432*P+6*(z::xs).length+1956) := by
    simp only [A,geoArgs_length,List.length_cons,List.length_nil,Nat.zero_add]
    rw [show 3+xs.length+1=xs.length+4 by omega,Nat.pow_add]
    change n+4218+(288*(Q*256)-2304+6*xs.length+21+27)=_
    omega
  rw [K] at h1
  simpa only [P,passBase,List.cons_append,List.nil_append] using h1

#print axioms bLowClosedThirdPass

/-- The first three sweeps do not need the fourth-sweep guard.
The two leading reserves fund the fixed W10/W2 bridge; all deeper
words may start at only three quarters of the ordinary reserve. -/
theorem dTwoLowThroughThird {n : Nat} (x y z : Nat) (xs : List Nat)
    (hx : 8*arcPow (z::xs)≤x) (hy : 2*arcPow (z::xs)≤y)
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,48*arcPow (z::xs)+2*x)::(.Z,1)::
        passWidthStack (geoWidths 12 (y::z::xs)) passBase,
      [(.W,1),(.O,1),(.W,256*arcPow (z::xs)-1),(.O,1),(.W,9)]⟩) :
    MacroAt (n+(41472*arcPow (z::xs)+18*(z::xs).length+2078))
      ⟨.mBR,passWidthStack
        ((1024*arcPow (z::xs)+105)::(768*arcPow (z::xs)-25)::(64*arcPow (z::xs)+1)::
          geoWidths 0 ((x+1)::y::z::xs)) passBase,[(.O,0)]⟩ := by
  let P := arcPow (z::xs)
  have PP : 1≤P := arcPow_pos _
  have K := dTwoLowPass1 x y (z::xs) h
  have H := bClosedRestartGeo (128*P+3) (96*P-2) 4 (x+1) y (z::xs) (by decide)
    (by change 64*P≤2*(96*P-2)+2; omega)
    (by change 256*P≤2*(128*P+3)+2; omega) (by
      have A : 2*(128*P+3)+3=256*P+9 := by omega
      have B : 2*(96*P-2)+3=192*P-1 := by omega
      rw [A,B]
      simpa only [P,passWidthStack,List.foldr_cons] using K)
  have E2a : 2*(128*P+3)+1-(256*P-2)=9 := by omega
  have E2b : 2*(96*P-2)+3-64*P=128*P-1 := by omega
  rw [←show P=arcPow (z::xs) by rfl,E2a,E2b] at H
  have R0 : 4*4^(y::z::xs).length+2*(x+1)+1=32*P+2*(x-8*P)+3 := by
    change 4*(P*4)+2*(x+1)+1=_
    omega
  have R1 : 4*4^(z::xs).length+2*y+1=8*P+2*(y-2*P)+1 := by
    change 4*P+2*y+1=_
    omega
  have J := bLowClosedThirdPass (x-8*P) (y-2*P) z xs (by
    simpa only [geoWidths,R0,R1] using H)
  have O0 : 16*P+2*(x-8*P)+3=2*(x+1)+1 := by omega
  have O1 : 4*P+2*(y-2*P)+1=2*y+1 := by omega
  have KT : n+(4608*P+6*(z::xs).length+38)+(18432*P+6*(z::xs).length+84)+
      (18432*P+6*(z::xs).length+1956)=n+(41472*P+18*(z::xs).length+2078) := by omega
  rw [KT,O0,O1] at J
  simpa only [geoWidths,Nat.zero_mul,Nat.zero_add] using J

#print axioms dTwoLowThroughThird

/-- Only the short-core budget is needed to reach the next tall
    core, independently of whether that tall core can proceed. -/
theorem bEndEntersTallAfterShort {n : Nat} (u c : Nat) (R : List Nat)
    (B : ClockBudget 2 (c::R))
    (h : MacroAt n ⟨.mBR,[(.O,2),(.W,0),(.Z,0),(.W,2*u+3),(.O,0),(.W,0),(.O,1)],
      oddRelayFeed (c::R)⟩) :
    MacroAt (n+shortCount R.length+10)
      ⟨.mBR,[(.O,2),(.W,2*u+4),(.Z,0),(.W,0)],oddRelayFeed (clockSweep 2 (c::R))⟩ := by
  obtain ⟨d,S,DS,P⟩ := shortCorePlanOfBudget c R B
  have B0 := clockBudgetSweep 2 0 (c::R) (by decide) B
  rw [DS] at B0
  obtain ⟨b,rfl⟩ := clockOddHead 0 d S B0
  have H := (P.run (2*u+3) n [(.O,0),(.W,0),(.O,1)] h).1
  have J := (bEndBegin u b (corePack S) H).1
  rw [DS]
  exact J

#print axioms bEndEntersTallAfterShort

def fourthRestartRight (a p q : Nat) (U : List Nat) : List Nat :=
    debitPrefix 0 (peelDonors p q U).reverse++clockSweep (peelCharge 0 U.length) [2*a+1,9]

private theorem d2DebitPrefixLength (j : Nat) (U : List Nat) :
    (debitPrefix j U).length=U.length := by
  induction U generalizing j with
  | nil => rfl
  | cons u U ih => simp only [debitPrefix,List.length_cons,ih]

private theorem fourthRestartRight_length (a p q : Nat) (U : List Nat) :
    (fourthRestartRight a p q U).length=U.length+2 := by
  simp only [fourthRestartRight,List.length_append,d2DebitPrefixLength,List.length_reverse,peelDonors_length,
    clockSweep_length,List.length_cons,List.length_nil,Nat.zero_add]

private theorem fourthLenPow (m : Nat) : m≤4^m := by
  induction m with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have B0 : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
    omega

/-- Fourth-sweep restart and first short seal under a relaxed reserve.
    The returned right tape is explicit, so a failed tall-core guard
    can be localized at its exact entry rather than at an ordinary
    full-sweep endpoint. -/
theorem bFourthRestartToFirstTall {n : Nat} (a p q j u : Nat) (U : List Nat)
    (I : p7PeelInsert 14 p q U)
    (B : ClockBudget (peelCharge 14 U.length) [2*a+1,9])
    (E : peelEnd p q U=(j,u+1))
    (Hj : 2≤2*j)
    (h : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
         peelLeft [(.Z,1),(.W,1),(.O,1)] U,[(.O,0)]⟩) :
    MacroAt (n+(1152*arcPow U+40-U.length))
      ⟨.mBR,[(.O,2),(.W,2*u+4),(.Z,0),(.W,0)],
        oddRelayFeed (((2*j+1)-2)::clockSweep 14 (fourthRestartRight a p q U))⟩ := by
  let V := fourthRestartRight a p q U
  have L : V.length=U.length+2 := fourthRestartRight_length a p q U
  obtain ⟨M,C⟩ := bP7RestartPeelPrefix 14 a p q U [(.Z,1),(.W,1),(.O,1)] I B h
  change MacroAt (n+(144*arcPow U+44-U.length))
    (peelFrame (peelEnd p q U).1 (peelEnd p q U).2 [(.Z,1),(.W,1),(.O,1)] V) at M
  change ClockBudget 14 V at C
  rw [E] at M
  cases V0 : V with
  | nil => rw [V0,List.length_nil] at L; omega
  | cons c R =>
    have LR : R.length=U.length+1 := by rw [V0,List.length_cons] at L; omega
    rw [V0] at M C
    obtain ⟨d,S,DS,K,_⟩ :=
      bPeelOne j (u+1) 0 c R [(.O,1)] (clockBudgetMono (by decide : 6≤14) _ C) M
    have B8 := clockBudgetSweep 6 8 (c::R) (by decide) C
    rw [DS] at B8
    have B2 : ClockBudget 2 ((2*j+1)::d::S) := ⟨by omega,by omega,B8⟩
    have H := bEndEntersTallAfterShort u (2*j+1) (d::S) B2 (by
      simpa only [oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc] using K)
    have LS : S.length=R.length := by
      have K0 := clockSweep_length 6 (c::R)
      rw [DS,List.length_cons,List.length_cons] at K0
      omega
    have W : clockSweep 2 ((2*j+1)::d::S)=((2*j+1)-2)::clockSweep 14 V := by
      change ((2*j+1)-2)::clockSweep 8 (d::S)=_
      rw [←DS,←V0,clockSweep_add]
    rw [W,List.length_cons,LS,LR] at H
    have G1 := shortCount_formula (U.length+1)
    have G2 := coreCount_formula (U.length+1)
    have G3 := shortCount_formula (U.length+1+1)
    simp only [Nat.pow_succ,←Nat.mul_assoc,show (36:Nat)*4=144 by decide,
      show (72:Nat)*4=288 by decide,show (144:Nat)*4=576 by decide] at G1 G2 G3
    have L4 := fourthLenPow U.length
    have Kt : n+(144*arcPow U+44-U.length+
      (shortCount (U.length+1)+(coreCount (U.length+1)+31)))+shortCount (U.length+1+1)+10=
      n+(1152*arcPow U+40-U.length) := by
      unfold arcPow
      omega
    rwa [Kt] at H

#print axioms bFourthRestartToFirstTall

private theorem lowWidthTailToPeel (V : List Nat) (H : ∀ a ∈ V, 1≤a) :
    (.Z,1)::passWidthStack (geoWidths 0 V) passBase =
      peelLeft [(.Z,1),(.W,1),(.O,1)] (V.map (·-1)) := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    have H0 : 1≤a := H a (by simp)
    have H1 : ∀ b ∈ V, 1≤b := fun b hb => H b (by simp [hb])
    have W : 2*(a-1)+3=2*a+1 := by omega
    simpa only [geoWidths,Nat.zero_mul,Nat.zero_add,passWidthStack,List.foldr_cons,List.map_cons,peelLeft,W] using
      congrArg ((.Z,1)::(.W,2*a+1)::·) (ih H1)

/-- Exact D2-to-tall-entry prefix for the low-reserve fourth-sweep
    route. It reaches the tall core without requiring that core's budget. -/
theorem dTwoLowToFourthTall {n : Nat} (x y z j u : Nat) (xs : List Nat)
    (hx : 8*arcPow (z::xs)≤x) (hy : 2*arcPow (z::xs)≤y)
    (HL : ∀ a ∈ (x+1)::y::z::xs, 1≤a)
    (I : p7PeelInsert 14 (384*arcPow (z::xs)-14) (32*arcPow (z::xs)-1)
      (((x+1)::y::z::xs).map (·-1)))
    (E : peelEnd (384*arcPow (z::xs)-14) (32*arcPow (z::xs)-1) (((x+1)::y::z::xs).map (·-1))=(j,u+1))
    (Hj : 2≤2*j)
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,48*arcPow (z::xs)+2*x)::(.Z,1)::
        passWidthStack (geoWidths 12 (y::z::xs)) passBase,
      [(.W,1),(.O,1),(.W,256*arcPow (z::xs)-1),(.O,1),(.W,9)]⟩) :
    let P := arcPow (z::xs)
    let U := ((x+1)::y::z::xs).map (·-1)
    MacroAt (n+(59904*P+17*(z::xs).length+2116))
      ⟨.mBR,[(.O,2),(.W,2*u+4),(.Z,0),(.W,0)],
        oddRelayFeed (((2*j+1)-2)::clockSweep 14
          (fourthRestartRight (512*P+51) (384*P-14) (32*P-1) U))⟩ := by
  let P := arcPow (z::xs)
  let U := ((x+1)::y::z::xs).map (·-1)
  have PP : 1≤P := arcPow_pos _
  have LU : U.length=(z::xs).length+2 := by simp only [U,List.length_map,List.length_cons]
  have UP : arcPow U=16*P := by
    change 4^U.length=16*4^(z::xs).length
    rw [LU,Nat.pow_add,show (4:Nat)^2=16 by decide,Nat.mul_comm]
  have BT : ClockBudget (peelCharge 14 U.length) [2*(512*P+51)+1,9] := by
    have X : peelCharge 14 U.length=256*P-2 := by
      rw [peelCharge_formula,show 4^U.length=arcPow U by rfl,UP,←Nat.mul_assoc]
    rw [X]
    exact ⟨by omega,by omega,by change (9:Nat)%2=1; decide⟩
  have K := dTwoLowThroughThird x y z xs hx hy h
  have G := bFourthRestartToFirstTall (512*P+51) (384*P-14) (32*P-1) j u U I BT E Hj (by
    have A0 : 2*(512*P+51)+3=1024*P+105 := by omega
    have A1 : 2*(384*P-14)+3=768*P-25 := by omega
    have A2 : 2*(32*P-1)+3=64*P+1 := by omega
    rw [A0,A1,A2,←lowWidthTailToPeel ((x+1)::y::z::xs) HL]
    simpa only [P,passWidthStack,List.foldr_cons,U] using K)
  rw [UP,LU,←Nat.mul_assoc] at G
  have T : n+(41472*P+18*(z::xs).length+2078)+
      (18432*P+40-((z::xs).length+2))=n+(59904*P+17*(z::xs).length+2116) := by
    have L : (z::xs).length≤P := by
      have W : ∀ (l : Nat), l≤4^l := by
        intro l
        induction l with
        | zero => decide
        | succ k ih =>
          rw [Nat.pow_succ]
          have B : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
          omega
      exact W _
    omega
  rwa [T] at G

#print axioms dTwoLowToFourthTall

/-- A tall core can descend to its second recursive child after
    proving only the first child's budget. No whole-core guard
    is assumed. The continuation below the left clock is retained. -/
theorem bTallDescendSecond {n : Nat} (a b c : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : ClockBudget 4 (c::R))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed ((2*b+5)::c::R)⟩) :
    MacroAt (n+coreCount R.length+14)
      ⟨.mBR,(.O,2)::(.W,2*b+4)::(.Z,0)::(.W,a+2)::T,
        oddRelayFeed (clockSweep 4 (c::R))⟩ := by
  obtain ⟨d,S,DS,P⟩ := corePlanOfBudget c R B
  have H := (coreEnter a b T ((.W,c)::corePack R) h).1
  have J := (P.runWithNoEThree (2*b+3) (n+7) ((.O,1)::(.W,a+2)::T) H).1
  have K := (coreTurn (b+2) d (a+2) T (corePack S)
    (by simpa only [Nat.mul_add,Nat.add_assoc] using J)).1
  rw [DS]
  have Tm : n+7+coreCount R.length+7=n+(coreCount R.length+14) := by omega
  simp only [Nat.add_assoc] at Tm K
  rw [Tm] at K
  change MacroAt (n+(coreCount R.length+14))
    ⟨.mBR,(.O,2)::(.W,2*b+4)::(.Z,0)::(.W,a+2)::T,
      (.O,0)::(.Z,0)::(.O,0)::(.W,d)::corePack S⟩
  simpa only [Nat.mul_add,show (2:Nat)*2=4 by decide] using K

#print axioms bTallDescendSecond

def agedTallWord (P : Nat) : Nat := (4*P+15250106)/3-1

theorem agedTallWordAfterShort (P : Nat) (HP : 7625054≤P) :
    agedFourthStored P-(2*P-2)-2*P=agedTallWord P := by
  unfold agedFourthStored agedTallWord
  omega

/-- At every large remaining power-of-four place the aged word
    pays precisely one full child and retains its formula at
    one quarter of the scale in the second child. -/
theorem agedTallSecondChild (P : Nat) (HP : 7625054≤P) (H4 : P%4=0) :
    P+1≤agedTallWord P ∧ agedTallWord P<2*P+1 ∧
      agedTallWord P-P=agedTallWord (P/4) := by
  unfold agedTallWord
  omega

theorem agedTallThirdChildAtEleven :
    2*4^11+1≤agedTallWord (4^11) ∧ agedTallWord (4^11)<3*4^11+1 := by
  unfold agedTallWord
  decide

#print axioms agedTallWordAfterShort
#print axioms agedTallSecondChild
#print axioms agedTallThirdChildAtEleven

/-- Enter the third child when exactly the first two required
    child budgets are supplied. -/
theorem bTallDescendThird {n : Nat} (a b c : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : ClockBudget 8 (c::R))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed ((2*b+5)::c::R)⟩) :
    MacroAt (n+(2*coreCount R.length+39))
      ⟨.mBR,(.O,2)::(.W,2*b+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,
        oddRelayFeed (clockSweep 8 (c::R))⟩ := by
  have H := bTallDescendSecond a b c R T (clockBudgetMono (by decide : 4≤8) _ B) h
  have D := clockBudgetSweep 4 4 (c::R) (by decide) B
  have L := clockSweep_length 4 (c::R)
  cases E : clockSweep 4 (c::R) with
  | nil => rw [E,List.length_nil,List.length_cons] at L; omega
  | cons d S =>
    rw [E] at H D L
    obtain ⟨e,U,EU,P⟩ := corePlanOfBudget d S D
    have H2 := (P.runWithNoEThree (2*b+2) _ ((.Z,0)::(.W,a+2)::T) H).1
    have K := (coreMiddle a b e T (corePack U) H2).1
    have LS : S.length=R.length := by simp only [List.length_cons] at L; omega
    have Tm : n+(coreCount R.length+14)+coreCount S.length+25=n+(2*coreCount R.length+39) := by rw [LS]; omega
    simp only [Nat.add_assoc] at Tm K
    rw [Tm] at K
    rw [show (8:Nat)=4+4 by decide,←clockSweep_add,E,EU]
    exact K

/-- Enter the fourth child when the first three child budgets
    are supplied. The fourth budget can still fail. -/
theorem bTallDescendFourth {n : Nat} (a b c : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : ClockBudget 12 (c::R))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed ((2*b+5)::c::R)⟩) :
    MacroAt (n+(3*coreCount R.length+46))
      ⟨.mBR,(.O,2)::(.W,2*b+2)::(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,
        oddRelayFeed (clockSweep 12 (c::R))⟩ := by
  have H := bTallDescendThird a b c R T (clockBudgetMono (by decide : 8≤12) _ B) h
  have D := clockBudgetSweep 8 4 (c::R) (by decide) B
  have L := clockSweep_length 8 (c::R)
  cases E : clockSweep 8 (c::R) with
  | nil => rw [E,List.length_nil,List.length_cons] at L; omega
  | cons d S =>
    rw [E] at H D L
    obtain ⟨e,U,EU,P⟩ := corePlanOfBudget d S D
    have H2 := (P.runWithNoEThree (2*b+1) _ ((.O,1)::(.W,0)::(.Z,0)::(.W,a)::T) H).1
    have K := (coreTurn (b+1) e 0 ((.Z,0)::(.W,a)::T) (corePack U)
      (by simpa only [Nat.mul_add,Nat.add_assoc] using H2)).1
    have LS : S.length=R.length := by simp only [List.length_cons] at L; omega
    have Tm : n+(2*coreCount R.length+39)+coreCount S.length+7=n+(3*coreCount R.length+46) := by rw [LS]; omega
    simp only [Nat.add_assoc] at Tm K
    rw [Tm] at K
    rw [show (12:Nat)=8+4 by decide,←clockSweep_add,E,EU]
    change MacroAt (n+(3*coreCount R.length+46))
      ⟨.mBR,(.O,2)::(.W,2*b+2)::(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,
        (.O,0)::(.Z,0)::(.O,0)::(.W,e)::corePack U⟩
    simpa only [Nat.mul_add,Nat.mul_one] using K

#print axioms bTallDescendThird
#print axioms bTallDescendFourth

/-- The arithmetic itinerary: each digit counts the completed
    children before descending into the unpaid one. -/
def agedTallDigits : Nat → Nat → List Nat × Nat
  | 0,w => ([],w)
  | n+1,w =>
    let P := 4^(n+1)
    let k := if 3*P+1≤w then 3 else if 2*P+1≤w then 2 else if P+1≤w then 1 else 0
    let T := agedTallDigits n (w-k*P)
    (k::T.1,T.2)

theorem agedTallDigitsEleven :
    agedTallDigits 11 (agedTallWord (4^11))=([2,2,0,2,3,2,1,2,0,3,3],1) := by
  decide

/-- All sufficiently deep instances have the same finite suffix,
    preceded by as many second-child descents as the depth allows. -/
theorem agedTallDigitsFull (n : Nat) :
    agedTallDigits (n+11) (agedTallWord (4^(n+11)))=
      (List.replicate n 1++[2,2,0,2,3,2,1,2,0,3,3],1) := by
  induction n with
  | zero => exact agedTallDigitsEleven
  | succ n ih =>
    let P := 4^(n+11+1)
    have EP : P=4^(n+11)*4 := by dsimp [P]; rw [Nat.pow_succ]
    have HP : 7625054≤P := by
      exact Nat.le_trans (by decide : 7625054≤4^12)
        (Nat.pow_le_pow_right (by decide : 0<4) (by omega))
    have PM : P%4=0 := by rw [EP,Nat.mul_comm,Nat.mul_mod_right]
    obtain ⟨A,B,C⟩ := agedTallSecondChild P HP PM
    have PD : P/4=4^(n+11) := by rw [EP,Nat.mul_div_cancel _ (by decide : 0<4)]
    have BN : ¬3*P+1≤agedTallWord P := by omega
    change agedTallDigits (n+11+1) (agedTallWord P)=_
    have T : agedTallDigits (n+11+1) (agedTallWord P)=
        (let k := if 3*P+1≤agedTallWord P then 3 else
                  if 2*P+1≤agedTallWord P then 2 else if P+1≤agedTallWord P then 1 else 0
         let F := agedTallDigits (n+11) (agedTallWord P-k*P)
         (k::F.1,F.2)) := rfl
    rw [T]
    simp only [if_neg BN,if_neg (Nat.not_le_of_gt B),if_pos A,Nat.one_mul,C,PD,ih,
      List.replicate_succ,List.cons_append]

#print axioms agedTallDigitsEleven
#print axioms agedTallDigitsFull

/-- The aged clock's raw position before the marker plus short
    seal, and its exact width at the first tall entry. -/
theorem agedRawFourthToTallWidth (Q : Nat) (HQ : 7625054≤4*Q) :
    agedFourthStored (4*Q)-(2*Q-2)-14*Q=agedTallWord (4*Q) := by
  unfold agedFourthStored agedTallWord
  omega

/-- A raw fourth-sweep packet with the aged width cannot pay the
    first tall seal after the marker and short-core debits. This
    locates the failed budget in the real post-peel packet shape. -/
theorem agedRawFourthTallGuardFails (j c : Nat) (A R : List Nat)
    (HP : 7625054≤4^(A.length+1)) :
    let Q := 4^A.length
    let w := agedFourthStored (4*Q)-(2*Q-2)
    ¬ ClockBudget 4 (((2*j+1)-2)::clockSweep 14 (A++w::c::R)) := by
  let Q := 4^A.length
  let w := agedFourthStored (4*Q)-(2*Q-2)
  change ¬ ClockBudget 4 (((2*j+1)-2)::clockSweep 14 (A++w::c::R))
  intro B
  rw [clockSweep_middle] at B
  cases E : clockSweep (4*(14*4^A.length)) (c::R) with
  | nil =>
    have L := clockSweep_length (4*(14*4^A.length)) (c::R)
    rw [E,List.length_nil,List.length_cons] at L
    omega
  | cons d S =>
    rw [E] at B
    have B0 : ClockBudget 4 ((((2*j+1)-2)::sweepOlderPrefix 14 A)++
      (w-14*4^A.length)::d::S) := B
    have G := clockBudget_middle 4 (w-14*4^A.length) d
      (((2*j+1)-2)::sweepOlderPrefix 14 A) S B0
    rw [List.length_cons,sweepOlderPrefix_length] at G
    have P4 : 4^(A.length+1)=4*Q := by rw [Nat.pow_succ,Nat.mul_comm]
    rw [P4] at HP G
    have W : w-14*4^A.length=agedTallWord (4*Q) := agedRawFourthToTallWidth Q HP
    rw [W] at G
    have M : (4*Q)%4=0 := Nat.mul_mod_right 4 Q
    have C := (agedTallSecondChild (4*Q) HP M).2.1
    omega

#print axioms agedRawFourthToTallWidth
#print axioms agedRawFourthTallGuardFails

/-- Track the aged donor through the reverse-deposition update.
    The number of younger prefix words is unchanged by the debit. -/
theorem agedFourthFeedSplit (a p q s g l : Nat) (Before After : List Nat)
    (Hs : 2*s+1=agedFourthStored (4^(After.length+1))) :
    ∃ A c R, A.length=After.length ∧
      fourthRestartRight a p q ((Before++s::After)++[g,l])=
        A++(agedFourthStored (4^(After.length+1))-(2*4^After.length-2))::c::R := by
  let V := Before++s::After
  let U := V++[g,l]
  let P := After.reverse.map (fun x => 2*x+1)
  let Q := (p::q::Before).reverse.map (fun x => 2*x+1)
  let W := clockSweep (peelCharge 0 U.length) [2*a+1,9]
  have LP : P.length=After.length := by simp only [P,List.length_map,List.length_reverse]
  have X : (peelDonors p q U).reverse=P++(2*s+1)::Q := by
    rw [show peelDonors p q U=(p::q::V).map (fun v => 2*v+1) by exact (p6GeoPeelLast p q g l V).2]
    simp only [V,P,Q,←List.cons_append,List.map_reverse,List.reverse_append,List.reverse_cons,
      List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
  let Tail := debitPrefix (6+4*peelCharge 0 P.length) Q++W
  have LT : 2≤Tail.length := by
    have H := clockSweep_length (peelCharge 0 U.length) [2*a+1,9]
    simp only [Tail,List.length_append,show W.length=2 by exact H]
    omega
  cases E : Tail with
  | nil => rw [E,List.length_nil] at LT; omega
  | cons c R =>
    refine ⟨debitPrefix 0 P,c,R,by rw [d2DebitPrefixLength,LP],?_⟩
    change fourthRestartRight a p q U=_
    unfold fourthRestartRight
    rw [X,debitPrefix_append]
    simp only [debitPrefix,List.append_assoc,List.cons_append,List.nil_append]
    change debitPrefix 0 P++((2*s+1)-peelCharge 0 P.length)::Tail=_
    rw [Hs,LP,peelCharge_formula,E]

#print axioms agedFourthFeedSplit

/-- The guarded fourth prefix reaches the failed tall guard at the
    exact macro boundary. The aged word is a specified old left
    word, not an arbitrary smaller right clock. -/
theorem bFourthAgedTallGuardAt {n : Nat} (a p q s g l : Nat) (Before After : List Nat)
    (Hs : 2*s+1=agedFourthStored (4^(After.length+1)))
    (HP : 7625054≤4^(After.length+1))
    (I : p7PeelInsert 14 p q ((Before++s::After)++[g,l]))
    (B : ClockBudget (peelCharge 14 ((Before++s::After)++[g,l]).length) [2*a+1,9])
    (Hl : 1≤l) (Hg : 2≤2*g)
    (h : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
         peelLeft [(.Z,1),(.W,1),(.O,1)] ((Before++s::After)++[g,l]),[(.O,0)]⟩) :
    let U := (Before++s::After)++[g,l]
    let r := ((2*g+1)-2)::clockSweep 14 (fourthRestartRight a p q U)
    MacroAt (n+(1152*arcPow U+40-U.length))
      ⟨.mBR,[(.O,2),(.W,2*(l-1)+4),(.Z,0),(.W,0)],oddRelayFeed r⟩ ∧ ¬ ClockBudget 4 r := by
  let U := (Before++s::After)++[g,l]
  have E : peelEnd p q U=(g,(l-1)+1) := by
    rw [(p6GeoPeelLast p q g l (Before++s::After)).1,show l-1+1=l by omega]
  have H := bFourthRestartToFirstTall a p q g (l-1) U I B E Hg h
  obtain ⟨A,c,R,LA,F⟩ := agedFourthFeedSplit a p q s g l Before After Hs
  refine ⟨H,?_⟩
  change ¬ ClockBudget 4 (((2*g+1)-2)::clockSweep 14 (fourthRestartRight a p q U))
  rw [F,←LA]
  rw [show (4:Nat)^(A.length+1)=4*4^A.length by rw [Nat.pow_succ,Nat.mul_comm]]
  exact agedRawFourthTallGuardFails g c A R (by rwa [LA])

#print axioms bFourthAgedTallGuardAt

set_option maxRecDepth 8192 in
theorem bAgedHeadTwoEntersFirstCore {n : Nat} (a b c : Nat)
    (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+2)::(.Z,0)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩) :
    MacroAt (n+14) ⟨.mBR,(.O,2)::(.W,2*b+3)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*c+1)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+2)::(.Z,0)::T,(.O,0)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+2)::(.Z,0)::T,(.Z,0)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mBR,(.O,3)::(.W,2*a+2)::(.Z,0)::T,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.Z,0)::(.O,0)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.O,0)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.O,0)::(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mAR,(.O,0)::(.W,2*b+4)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.O,1)::(.W,2*c+1)::R⟩ := .next h11 (by core_step)
  have h13 : MacroAt (n+13) ⟨.mFL,(.O,0)::(.W,2*b+4)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.Z,0)::(.O,0)::(.W,2*c+1)::R⟩ := .next h12 (by core_step)
  have h14 : MacroAt (n+14) ⟨.mBR,(.O,2)::(.W,2*b+3)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*c+1)::R⟩ := .next h13 (by core_step)
  exact h14

#print axioms bAgedHeadTwoEntersFirstCore

set_option maxRecDepth 8192 in
theorem bAgedHeadTwoTurnsSecondCore {n : Nat} (a b c : Nat)
    (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b+2)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.W,2*c+2)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+2)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*c+1)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b+2)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.O,2)::(.W,2*c+1)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*b+2)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.W,0)::(.O,1)::(.W,2*c+1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*b+3)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.O,1)::(.W,2*c+1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*b+3)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.Z,0)::(.O,0)::(.W,2*c+1)::R⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+2)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*c+1)::R⟩ := .next h6 (by core_step)
  exact h7

#print axioms bAgedHeadTwoTurnsSecondCore

set_option maxRecDepth 8192 in
theorem bAgedHeadTwoLeavesAtF {n : Nat} (a b c : Nat)
    (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.W,2*c+2)::R⟩) :
    MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,2*c+1)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.O,2)::(.W,2*c+1)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*b+1)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.W,0)::(.O,1)::(.W,2*c+1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.W,2*b+2)::(.O,1)::(.W,2*c+1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,2*c+1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,0)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,2*c+1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,2*c+1)::R⟩ := .next h5 (by core_step)
  exact h6

#print axioms bAgedHeadTwoLeavesAtF


/-- The unpaid W2 leaf does not halt. It bypasses that word, runs
    two payable shorter cores, and reaches the shared F split.
    Only the right tail after the two exposed words needs budget. -/
theorem bAgedHeadTwoToFSplit {n : Nat} (a b c : Nat)
    (T : List (TokL × Nat)) (R : List Nat)
    (B : ClockBudget 8 ((2*c+1)::R))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+2)::(.Z,0)::T,
      oddRelayFeed (1::(2*b+3)::(2*c+1)::R)⟩) :
    ∃ d S, clockSweep 8 ((2*c+1)::R)=d::S ∧
      MacroAt (n+(2*coreCount R.length+27))
        ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,2*a+2)::(.Z,0)::T,
          (.Z,0)::(.W,2*b+2)::(.O,1)::(.W,d)::corePack S⟩ := by
  have H := bAgedHeadTwoEntersFirstCore a b c T (corePack R) h
  obtain ⟨d,S,E,P⟩ := corePlanOfBudget (2*c+1) R (clockBudgetMono (by decide : 4≤8) _ B)
  have D := clockBudgetSweep 4 4 ((2*c+1)::R) (by decide) B
  rw [E] at D
  obtain ⟨e,rfl⟩ := clockOddHead 4 d S D
  have H1 := (P.runWithNoEThree (2*b+1) _ ((.O,1)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T) H).1
  have H2 := bAgedHeadTwoTurnsSecondCore a b e T (corePack S) H1
  obtain ⟨d,U,EU,Q⟩ := corePlanOfBudget (2*e+1) S D
  have D0 := clockBudgetSweep 4 0 ((2*e+1)::S) (by decide) D
  rw [EU] at D0
  obtain ⟨f,rfl⟩ := clockOddHead 0 d U D0
  have H3 := (Q.runWithNoEThree (2*b) _ ((.Z,0)::(.W,1)::(.O,1)::(.W,2*a+2)::(.Z,0)::T) H2).1
  have H4 := bAgedHeadTwoLeavesAtF a b f T (corePack U) H3
  have L := clockSweep_length 4 ((2*c+1)::R)
  rw [E,List.length_cons,List.length_cons] at L
  have LS : S.length=R.length := by omega
  have K : n+14+coreCount R.length+7+coreCount S.length+6=n+(2*coreCount R.length+27) := by
    rw [LS]
    omega
  simp only [Nat.add_assoc] at K H4
  rw [K] at H4
  rw [show (8:Nat)=4+4 by decide,←clockSweep_add,E,EU]
  exact ⟨2*f+1,U,rfl,H4⟩

#print axioms bAgedHeadTwoToFSplit

/-- The shared F connector rejoins a tall-core packet after the
    W2 detour. The rest of the exceptional D2 return is separate. -/
theorem bAgedHeadTwoRejoinsTall {n : Nat} (a b c : Nat)
    (T : List (TokL × Nat)) (R : List Nat)
    (B : ClockBudget 8 ((2*c+1)::R))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+2)::(.Z,0)::T,
      oddRelayFeed (1::(2*b+3)::(2*c+1)::R)⟩) :
    MacroAt (n+(2*coreCount R.length+39))
      ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::T,
        oddRelayFeed ((2*b+1)::clockSweep 8 ((2*c+1)::R))⟩ := by
  obtain ⟨d,S,DS,H⟩ := bAgedHeadTwoToFSplit a b c T R B h
  have K := fDepletedWordSeedsSharedCore b (2*a+2) ((.Z,0)::T) ((.O,1)::(.W,d)::corePack S) H
  have W : n+(2*coreCount R.length+27)+12=n+(2*coreCount R.length+39) := by omega
  rw [W] at K
  rw [DS]
  exact K

#print axioms bAgedHeadTwoRejoinsTall
