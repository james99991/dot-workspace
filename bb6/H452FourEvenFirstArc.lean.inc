/-- Prepend all these stored left word widths without changing the trailer. -/
def passWidthStack (W : List Nat) (T : List (TokL × Nat)) : List (TokL × Nat) :=
  W.foldr (fun b L => (.W,b)::(.Z,1)::L) T

@[simp] theorem passWidthStack_append (A B : List Nat) (T : List (TokL × Nat)) :
    passWidthStack (A++B) T=passWidthStack A (passWidthStack B T) := by
  simp [passWidthStack,List.foldr_append]

theorem redistributeLeft_widths (a : Nat) (T : List (TokL × Nat)) (W : List Nat) :
    redistributeLeft a T W=passWidthStack (W.reverse.map (fun k => 2*k+1)) ((.W,a)::T) := by
  induction W generalizing a T with
  | nil => rfl
  | cons w W ih => rw [redistributeLeft,ih,List.reverse_cons,List.map_append,passWidthStack_append]; rfl

private theorem restoreHalf_map (j : Nat) (W : List Nat) (h : ClockBudget j W) :
    W.map (fun k => 2*(k/2)+1)=W := by
  induction W generalizing j with
  | nil => rfl
  | cons b W ih =>
    cases W with
    | nil =>
      change b%2=1 at h
      simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
      omega
    | cons c R =>
      obtain ⟨hb,_,ht⟩ := h
      change (2*(b/2)+1)::List.map (fun k => 2*(k/2)+1) (c::R)=b::c::R
      rw [ih (4*j) ht,show 2*(b/2)+1=b by omega]

/-- Geometric spend attached to one left word while it is still
listed in left-to-right order, rather than in deposited order. -/
def forwardPeelDebit (j : Nat) : List Nat → List Nat
  | [] => []
  | b::R => (b-peelCharge j R.length)::forwardPeelDebit j R

private theorem passPeelCharge_turn (j k : Nat) :
    peelCharge (6+4*j) k = 6+4*peelCharge j k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [peelCharge,ih]

private theorem passDebitPrefix_append (j : Nat) (A B : List Nat) :
    debitPrefix j (A++B)=debitPrefix j A++debitPrefix (peelCharge j A.length) B := by
  induction A generalizing j with
  | nil => simp [debitPrefix,peelCharge]
  | cons a A ih =>
    simp [debitPrefix,ih,peelCharge,passPeelCharge_turn]

theorem debitPrefix_reverse (j : Nat) (W : List Nat) :
    (debitPrefix j W.reverse).reverse=forwardPeelDebit j W := by
  induction W with
  | nil => rfl
  | cons w W IH =>
    rw [List.reverse_cons,passDebitPrefix_append,List.reverse_append,debitPrefix,List.length_reverse,IH]
    rfl

/-- The sealed budget gives the exact output widths of a whole pass,
without access to its execution witness. The shifted parameters are
the half-counts used by the short-frame interface. -/
def passSurvivors (p q : Nat) (xs : List Nat) : List Nat :=
  let (f,g) := peelEnd p q xs
  forwardPeelDebit 62 (peelDonors p q xs) ++ [2*f+1-14,2*g-1]

/-- Each upper word pays sixteen times the power of four indexed by
its depth from the bottom. The last non-marker word has the distinct
sealed-end debit. -/
def sealedDebit : List Nat → List Nat
  | [] => []
  | [g] => [2*g-1]
  | p::q::xs => (2*p+3-16*4^xs.length)::sealedDebit (q::xs)

theorem passSurvivors_closed (p q : Nat) (xs : List Nat) :
    passSurvivors p q xs=sealedDebit (p::q::xs) := by
  induction xs generalizing p q with
  | nil =>
    simp [passSurvivors,peelEnd,peelDonors,forwardPeelDebit,sealedDebit]
  | cons s xs ih =>
    have hh : (64:Nat)*4^xs.length=16*4^(xs.length+1) := by rw [Nat.pow_succ]; omega
    have H : peelCharge 62 xs.length=16*4^(xs.length+1)-2 := by rw [peelCharge_formula]; exact congrArg (· - 2) hh
    simp [passSurvivors,peelEnd,peelDonors,forwardPeelDebit,H,peelDonors_length,sealedDebit] at ⊢
    have K : 2*p+1-(16*4^(xs.length+1)-2)=2*p+3-16*4^(xs.length+1) := by
      have pos : 1≤4^(xs.length+1) := Nat.one_le_pow _ _ (by decide)
      omega
    rw [K]
    simp only [true_and]
    rw [show 2*(peelEnd q s xs).fst-13=2*(peelEnd q s xs).fst+1-14 by omega]
    simpa only [passSurvivors,Prod.fst,Prod.snd,sealedDebit] using ih q s

/-- Complete normal short-frame pass, with the exact returned list of
widths and no existential tape. Its tick formula is in terms of the
starting right arity and the number of unpeeled left words. -/
theorem shortFrameSettles {n : Nat} (p q c : Nat) (xs R : List Nat)
    (hI : peelInsertBudget p q xs)
    (hB : ClockBudget (peelNeed (xs.length+1)) (c::R))
    (h : MacroAt n (peelFrame p q (peelLeft [(.Z,1),(.W,1),(.O,1)] xs) (c::R))) :
    MacroAt (n+(288*4^(R.length+xs.length+1)-36*4^R.length+6*xs.length+7*R.length+27))
      ⟨.mBR,passWidthStack
        ((clockSweep (64*4^xs.length-2) (c::R)).reverse ++ sealedDebit (p::q::xs))
        [(.W,1),(.O,1)],[(.O,0)]⟩ := by
  obtain ⟨f,u,a,A,k,P,h6,h14⟩ := mintPeelPlan xs p q c R hI hB
  obtain ⟨h0,_⟩ := P.run _ [(.Z,1),(.W,1),(.O,1)] h
  obtain ⟨d,S,hs,h1,_⟩ := bPeelOne f (u+1) 0 a A [(.O,1)] h6
    (by simpa [peelFrame,Nat.mul_add,Nat.add_assoc] using h0)
  rw [hs] at h14
  obtain ⟨e,U,hU,h2,_⟩ := bEndFirstPeelToLeft u (2*f+1) (d::S) h14
    (by simpa [corePack,Nat.mul_add,Nat.add_assoc] using h1)
  have LW : ClockBudget 0 (e::U) := by
    have T := clockBudgetSweep 14 0 ((2*f+1)::d::S) (by decide) h14
    rwa [hU] at T
  have B : List.map (fun k => 2*(k/2)+1) (e::U)=e::U := restoreHalf_map 0 _ LW
  have E : e::U = ((2*f+1)-14)::(debitPrefix 62 (peelDonors p q xs).reverse ++
        clockSweep (64*4^xs.length-2) (c::R)) := by
    have H := P.finishedWidths
    rw [hs,hU] at H
    exact H
  have ee : peelEnd p q xs=(f,u+1) := P.endParameters
  have left : redistributeLeft 1 [(.O,1)] (u::e/2::U.map (· /2)) =
      passWidthStack ((clockSweep (64*4^xs.length-2) (c::R)).reverse ++ sealedDebit (p::q::xs))
        [(.W,1),(.O,1)] := by
    rw [redistributeLeft_widths]
    change passWidthStack (((u::(e::U).map (· /2)).reverse.map (fun k => 2*k+1))) _ = _
    rw [List.map_reverse,List.map_cons,List.map_map]
    change passWidthStack (( (2*u+1)::(e::U).map (fun k => 2*(k/2)+1)).reverse) _ = _
    rw [B,E,List.reverse_cons,List.reverse_cons,List.reverse_append,List.append_assoc,debitPrefix_reverse,←passSurvivors_closed]
    simp [passSurvivors,ee,List.append_assoc,Nat.mul_add,Nat.add_assoc]
  rw [left] at h2
  obtain ⟨LL,KK⟩ := P.lengthAndTime
  simp at LL KK
  have LS : S.length=A.length := by
    have H := clockSweep_length 6 (a::A)
    rw [hs] at H
    simpa using H
  have LA : A.length=R.length+xs.length := by omega
  have s1 := shortCount_formula A.length
  have t1 := coreCount_formula A.length
  have s2 := shortCount_formula (A.length+1)
  have t2 := coreCount_formula (A.length+1)
  rw [Nat.pow_succ] at s2 t2
  have C : k+(shortCount A.length+coreCount A.length+31)+
      (shortCount (d::S).length+3*coreCount (d::S).length+77+7*((d::S).length+2)) =
      288*4^(R.length+xs.length+1)-36*4^R.length+6*xs.length+7*R.length+27 := by
    simp only [List.length_cons,LS,←LA,Nat.pow_succ]
    rw [LS] at *
    omega
  rw [←C]
  simpa [Nat.add_assoc] using h2

#print axioms shortFrameSettles
/-- A left-to-right vector with one independent slack per word and
a base debit multiplying by four toward the top of the stack. -/
def geoWidths (a : Nat) : List Nat → List Nat
  | [] => []
  | b::R => (a*4^R.length+2*b+1)::geoWidths a R

def geoArgs (a : Nat) : List Nat → List Nat
  | [] => []
  | b::R => (a*4^R.length-1+b)::geoArgs a R

@[simp] theorem geoArgs_length (a : Nat) (R : List Nat) :
    (geoArgs a R).length=R.length := by induction R <;> simp [geoArgs, *]

@[simp] theorem geoWidths_length (a : Nat) (R : List Nat) :
    (geoWidths a R).length=R.length := by induction R <;> simp [geoWidths, *]

private theorem leftPos (a : Nat) (R : List Nat) (h : 1≤a) : 1≤a*4^R.length := by
  have P : 1≤4^R.length := Nat.one_le_pow _ _ (by decide)
  exact Nat.le_trans h (by simpa using Nat.mul_le_mul_left a P)

theorem geoWidths_peelLeft (a : Nat) (R : List Nat) (T : List (TokL × Nat)) (ha : 1≤a) :
    (.Z,1)::passWidthStack (geoWidths (2*a) R) T = peelLeft ((.Z,1)::T) (geoArgs a R) := by
  induction R with
  | nil => rfl
  | cons b R ih =>
    have P := leftPos a R ha
    have H : (2*a)*4^R.length+2*b+1=2*(a*4^R.length-1+b)+3 := by
      rw [Nat.mul_assoc]; omega
    simpa [passWidthStack,geoWidths,geoArgs,peelLeft,H] using
      congrArg ((.Z,1)::(.W,2*(a*4^R.length-1+b)+3)::·) ih

/-- All geometric half-counts at slope at least two supply the
insertion guard, including the last minimum width. -/
def peelArgsBudget : List Nat → Prop
  | [] => True
  | p::xs => 2*4^xs.length ≤ p+1 ∧ peelArgsBudget xs

theorem geoArgs_budget (a : Nat) (R : List Nat) (ha : 2≤a) :
    peelArgsBudget (geoArgs a R) := by
  induction R with
  | nil => trivial
  | cons b R ih =>
    have P := leftPos a R (by omega)
    have H := Nat.mul_le_mul_right (4^R.length) ha
    exact ⟨by simpa [geoArgs] using (show 2*4^R.length≤a*4^R.length-1+b+1 by omega),ih⟩

theorem peelBudget_of_args (p q : Nat) (xs : List Nat) (h : peelArgsBudget (p::q::xs)) :
    peelInsertBudget p q xs := by
  induction xs generalizing p q with
  | nil =>
    obtain ⟨hp,hq,_⟩ := h
    change 8≤p+1 at hp
    change 2≤q+1 at hq
    exact ⟨by omega,by omega⟩
  | cons s xs ih =>
    obtain ⟨hp,hr⟩ := h
    change 2*4^(xs.length+2)≤p+1 at hp
    rw [Nat.pow_succ] at hp
    have P : peelNeed (xs.length+1)≤2*p := by unfold peelNeed; omega
    exact ⟨P,ih q s hr⟩

theorem geoArgs_sealed (a : Nat) (R : List Nat) (ha : 2≤a) :
    sealedDebit (geoArgs a R)=geoWidths (2*a-4) R := by
  induction R with
  | nil => rfl
  | cons b R ih =>
    have P := leftPos a R (by omega)
    cases R with
    | nil =>
      simp [geoArgs,geoWidths,sealedDebit]
      omega
    | cons c R =>
      have LM := geoArgs_length a (c::R)
      have hd : (2*a-4)*4^R.length=2*a*4^R.length-4*4^R.length := by rw [Nat.sub_mul]
      simp only [geoArgs,sealedDebit,geoWidths,List.length_cons,geoArgs_length,List.cons.injEq]
      constructor
      · rw [Nat.pow_succ]
        rw [show (2*a-4)*(4^R.length*4)=(2*a*4^R.length)*4-(4*4^R.length)*4 by
          rw [←Nat.mul_assoc,hd,Nat.sub_mul]]
        simp only [List.length_cons,Nat.pow_succ] at P
        have LP : 1≤4^R.length := Nat.one_le_pow _ _ (by decide)
        rw [show a*(4^R.length*4)=4*(a*4^R.length) by rw [Nat.mul_comm 4, Nat.mul_assoc]] at P ⊢
        have hv := Nat.mul_le_mul_right (4^R.length) ha
        rw [show (2*a)*4^R.length=2*(a*4^R.length) by rw [Nat.mul_assoc]]
        omega
      · exact ih

theorem sealedDebit_cons_of_nonempty (p : Nat) {R : List Nat} (h : R ≠ []) :
    sealedDebit (p::R)=(2*p+3-16*4^(R.length-1))::sealedDebit R := by
  cases R with
  | nil => contradiction
  | cons r R => rfl

#print axioms geoArgs_sealed
def arcPow (xs : List Nat) : Nat := 4^xs.length

private theorem arcPow_pos (xs : List Nat) : 1≤arcPow xs :=
  Nat.one_le_pow _ _ (by decide)

def passBase : List (TokL × Nat) := [(.W,1),(.O,1)]

theorem geoArgs_twoHead (a x y : Nat) (R : List Nat) :
    geoArgs a (x::y::R)=
      (a*(4*arcPow R)-1+x)::(a*arcPow R-1+y)::geoArgs a R := by
  simp [geoArgs,arcPow,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

/-- First closed pass of the D2-to-D4 arc, uniformly in the size
of the packet and every independent nonnegative slack. -/
theorem dTwoClosedPass1 {n : Nat} (x y : Nat) (xs : List Nat)
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,64*arcPow xs+2*x)::(.Z,1)::
        passWidthStack (geoWidths 16 (y::xs)) passBase,
      [(.W,1),(.O,1),(.W,256*arcPow xs-1),(.O,1),(.W,9)]⟩) :
    MacroAt (n+(4608*arcPow xs+6*xs.length+38))
      ⟨.mBR,passWidthStack ((256*arcPow xs+9)::(192*arcPow xs-1)::
        geoWidths 12 ((x+1)::y::xs)) passBase,[(.O,0)]⟩ := by
  let P := arcPow xs
  have Ppos : 1≤P := arcPow_pos xs
  have HG := geoWidths_peelLeft 8 xs passBase (by decide)
  have ss : geoArgs 8 ((x+1)::y::xs)=(32*P+x)::(8*P-1+y)::geoArgs 8 xs := by
    rw [geoArgs_twoHead]
    change (8*(4*P)-1+(x+1))::(8*P-1+y)::geoArgs 8 xs=_
    rw [show 8*(4*P)-1+(x+1)=32*P+x by omega]
  have hb : peelInsertBudget (32*P+x) (8*P-1+y) (geoArgs 8 xs) :=
    peelBudget_of_args _ _ _ (ss ▸ geoArgs_budget 8 ((x+1)::y::xs) (by decide))
  have BC : ClockBudget (peelNeed ((geoArgs 8 xs).length+1)) [256*P-3,17] := by
    rw [geoArgs_length]
    refine ⟨by omega,?_,by change 17%2=1; decide⟩
    unfold peelNeed
    rw [Nat.pow_succ]
    change 16*(P*4)-2<256*P-3
    omega
  have H := dTwoEntersPeel (n:=n) (128*P-2) (32*P-1+x) (8*P+y)
    (peelLeft ((.Z,1)::passBase) (geoArgs 8 xs))
  have h0 := H (by
    rw [←HG]
    have A : 2*(32*P-1+x)+2=64*P+2*x := by omega
    have B : 2*(8*P+y)+1=16*P+2*y+1 := by omega
    have C : 2*(128*P-2)+3=256*P-1 := by omega
    rw [A,B,C]
    simpa [passWidthStack,geoWidths,P,arcPow] using h)
  have hh : MacroAt (n+148)
       (peelFrame (32*P+x) (8*P-1+y) (peelLeft ((.Z,1)::passBase) (geoArgs 8 xs)) [256*P-3,17]) := by
    have A : 2*(32*P-1+x)+3=2*(32*P+x)+1 := by omega
    have B : 2*(8*P+y)=2*(8*P-1+y)+2 := by omega
    have C : 2*(128*P-2)+1=256*P-3 := by omega
    rw [A,B,C] at h0
    simpa [peelFrame,corePack] using h0
  have hh' := shortFrameSettles (32*P+x) (8*P-1+y) (256*P-3) (geoArgs 8 xs) [17] hb BC hh
  have V : (clockSweep (64*4^(geoArgs 8 xs).length-2) [256*P-3,17]).reverse =
      [256*P+9,192*P-1] := by
    rw [geoArgs_length]
    change [17+4*(64*P-2),(256*P-3)-(64*P-2)]=_
    rw [show 17+4*(64*P-2)=256*P+9 by omega,show 256*P-3-(64*P-2)=192*P-1 by omega]
  rw [V,←ss,geoArgs_sealed 8 _ (by decide)] at hh'
  simp only [geoArgs_length,List.length_cons,List.length_nil,Nat.zero_add] at hh'
  have T : 288*4^(1+xs.length+1)-36*4^1+6*xs.length+7*1+27=4608*P+6*xs.length+38-148 := by
    rw [show 1+xs.length+1=xs.length+2 by omega,Nat.pow_add]
    change 288*(P*16)-144+6*xs.length+7+27=_
    omega
  rw [T] at hh'
  have K : n+148+(4608*P+6*xs.length+38-148)=n+(4608*P+6*xs.length+38) := by omega
  rw [K] at hh'
  simpa [P,passBase] using hh'

#print axioms dTwoClosedPass1
/-- A normal restarted pass on a geometric vector with one separately
specified leading word. Both guards are just width comparisons. -/
theorem bClosedRestartGeo {n : Nat} (a p f x y : Nat) (xs : List Nat)
    (hf : 2≤f)
    (hp : 64*arcPow xs≤2*p+2)
    (ha : 256*arcPow xs≤2*a+2)
    (h : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::
        passWidthStack (geoWidths (2*f) (x::y::xs)) passBase,[(.O,0)]⟩) :
    MacroAt (n+(18432*arcPow xs+6*xs.length+84))
      ⟨.mBR,passWidthStack
        ((1024*arcPow xs+1)::(2*a+1-(256*arcPow xs-2))::(2*p+3-64*arcPow xs)::
          geoWidths (2*f-4) (x::y::xs))
        passBase,[(.O,0)]⟩ := by
  let P := arcPow xs
  have Ppos : 1≤P := arcPow_pos xs
  change 64*P≤2*p+2 at hp
  change 256*P≤2*a+2 at ha
  have S := geoArgs_budget f (x::y::xs) hf
  rw [geoArgs_twoHead] at S
  change peelArgsBudget ((f*(4*P)-1+x)::(f*P-1+y)::geoArgs f xs) at S
  have pbd : peelArgsBudget (p::(f*(4*P)-1+x)::(f*P-1+y)::geoArgs f xs) := by
    refine ⟨?_,S⟩
    simp only [List.length_cons,geoArgs_length,Nat.pow_succ]
    change 2*(P*4*4)≤p+1
    omega
  have HB : peelInsertBudget p (f*(4*P)-1+x) ((f*P-1+y)::geoArgs f xs) :=
    peelBudget_of_args _ _ _ pbd
  have qPos : 1≤f*P := by
    exact leftPos f xs (by omega)
  have RC : ClockBudget (peelNeed (((f*P-1+y)::geoArgs f xs).length+1)) [2*a+1,9] := by
    refine ⟨by omega,?_,by change 9%2=1; decide⟩
    simp only [peelNeed,List.length_cons,geoArgs_length,Nat.pow_succ]
    change 16*(P*4*4)-2<2*a+1
    omega
  have HL := geoWidths_peelLeft f (y::xs) passBase (by omega)
  have H := bRestartPeel (n:=n) a p (f*(4*P)+x)
    (peelLeft ((.Z,1)::passBase) ((f*P-1+y)::geoArgs f xs))
  have gd : geoArgs f (y::xs)=(f*P-1+y)::geoArgs f xs := rfl
  have qVal : 2*(f*(4*P)+x)+1=(2*f)*4^(y::xs).length+2*x+1 := by
    simp only [List.length_cons,Nat.pow_succ]
    change 2*(f*(4*P)+x)+1=(2*f)*(P*4)+2*x+1
    rw [show (2*f)*(P*4)=2*(f*(4*P)) by rw [Nat.mul_assoc,Nat.mul_comm P 4]]
    omega
  have h0 := H (by
    rw [←gd,←HL,qVal]
    simpa [passWidthStack,geoWidths] using h)
  have qb : 2*(f*(4*P)+x)=2*(f*(4*P)-1+x)+2 := by
    have H := leftPos f (y::xs) (by omega)
    simp only [List.length_cons,Nat.pow_succ] at H
    change 1≤f*(P*4) at H
    rw [Nat.mul_comm P 4] at H
    omega
  rw [qb] at h0
  have h1 := shortFrameSettles p (f*(4*P)-1+x) (2*a+1)
    ((f*P-1+y)::geoArgs f xs) [9] HB RC (by simpa [peelFrame,corePack,passBase] using h0.1)
  have V : (clockSweep (64*4^((f*P-1+y)::geoArgs f xs).length-2) [2*a+1,9]).reverse =
      [1024*P+1,2*a+1-(256*P-2)] := by
    simp only [List.length_cons,geoArgs_length,Nat.pow_succ]
    change [9+4*(64*(P*4)-2),(2*a+1)-(64*(P*4)-2)]=_
    rw [show 9+4*(64*(P*4)-2)=1024*P+1 by omega,show 64*(P*4)-2=256*P-2 by omega]
  rw [V,←show geoArgs f (x::y::xs)=(f*(4*P)-1+x)::(f*P-1+y)::geoArgs f xs by
    rw [geoArgs_twoHead]] at h1
  rw [sealedDebit_cons_of_nonempty p (by simp [geoArgs]),geoArgs_sealed f _ hf] at h1
  simp only [geoArgs_length,List.length_cons] at h1
  have Hpow : 16*4^((xs.length+1+1)-1)=64*P := by
    rw [show xs.length+1+1-1=xs.length+1 by omega,Nat.pow_succ]
    change 16*(P*4)=64*P
    omega
  rw [Hpow] at h1
  have K : n+188+(288*4^((List.length [9])+((f*P-1+y)::geoArgs f xs).length+1)
      -36*4^(List.length [9])+6*((f*P-1+y)::geoArgs f xs).length+7*(List.length [9])+27)
      = n+(18432*P+6*xs.length+84) := by
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero,geoArgs_length]
    rw [show 1+(xs.length+1)+1=xs.length+3 by omega,Nat.pow_add]
    change n+188+(288*(P*64)-144+6*(xs.length+1)+7+27)=_
    omega
  simp only [geoArgs_length,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero] at K
  simp only [geoArgs_length,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero] at h1
  rw [K] at h1
  simpa [P,passBase] using h1

#print axioms bClosedRestartGeo
/-- From the second returned packet, cross the narrow W10 and W2
markers and reach the next ordinary short frame. P is the scale
of the older geometric stack; all the named widths are exact. -/
theorem bThirdPassBridge {n : Nat} (P x y s : Nat) (T : List (TokL × Nat))
    (hP : 1≤P) (hs : 1≤s)
    (h : MacroAt n ⟨.mBR,(.W,1024*P+1)::(.Z,1)::(.W,9)::(.Z,1)::(.W,128*P-1)::(.Z,1)::
      (.W,32*P+2*x+3)::(.Z,1)::(.W,8*P+2*y+1)::(.Z,1)::(.W,2*s+1)::T,[(.O,0)]⟩) :
    MacroAt (n+4218) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,8*P+2*y-1)::(.O,0)::(.W,2*s)::T,
      [(.O,0),(.Z,0),(.O,0),(.W,32*P+2*x+1),(.O,1),(.W,128*P-7),(.O,1),(.W,1024*P-57),(.O,1),(.W,233)]⟩ := by
  let L : List (TokL × Nat) := [(.Z,1),(.W,8*P+2*y+1),(.Z,1),(.W,2*s+1)]++T
  let M : List (TokL × Nat) := [(.Z,1),(.W,2*s+1)]++T
  obtain ⟨h0,_⟩ := bRestartPeel (512*P-1) 3 (64*P-1) ((.Z,1)::(.W,32*P+2*x+3)::L)
    (by
      simp only [show 2*(512*P-1)+3=1024*P+1 by omega, show 2*(64*P-1)+1=128*P-1 by omega]
      exact h)
  have B1 : ClockBudget 6 [1024*P-1,9] := ⟨by omega,by omega,by change 9%2=1; decide⟩
  obtain ⟨a,A,e1,h1,_⟩ := bPeelOne 3 (64*P-2) (16*P+x+1) (1024*P-1) [9] L B1 (by
    simpa only [show 2*(64*P-2)+2=2*(64*P-1) by omega,
      show 2*(16*P+x+1)+1=32*P+2*x+3 by omega,
      show 2*(512*P-1)+1=1024*P-1 by omega,corePack] using h0)
  have E1 : clockSweep 6 [1024*P-1,9]=[1024*P-7,33] := by
    change [(1024*P-1)-6,33]=_
    rw [show (1024*P-1)-6=1024*P-7 by omega]
  rw [E1] at e1
  obtain ⟨rfl,rfl⟩ := List.cons.inj e1
  have B2 : ClockBudget 6 [7,1024*P-7,33] :=
    ⟨by decide,by decide,⟨by omega,by omega,by change 33%2=1; decide⟩⟩
  obtain ⟨b,B,e2,h2,_⟩ := bPeelOne (64*P-2) (16*P+x) (4*P+y) 7 [1024*P-7,33] M B2 (by
    simpa only [L,M,List.cons_append,List.nil_append,corePack,
      show 2*(16*P+x+1)=2*(16*P+x)+2 by omega,
      show 2*(4*P+y)+1=8*P+2*y+1 by omega] using h1)
  have E2 : clockSweep 6 [7,1024*P-7,33]=[1,1024*P-31,129] := by
    change [1,(1024*P-7)-24,129]=_
    rw [show (1024*P-7)-24=1024*P-31 by omega]
  rw [E2] at e2
  obtain ⟨rfl,rfl⟩ := List.cons.inj e2
  obtain ⟨h3,_⟩ := bTinySecondDetour (16*P+x) (4*P+y-1) (s-1) (64*P-3) (512*P-21) 64 T (by
    simp only [M,List.cons_append,List.nil_append,corePack] at h2
    simpa only [
      show 2*(4*P+y-1)+2=2*(4*P+y) by omega,
      show 2*(s-1)+3=2*s+1 by omega,
      show 2*(64*P-3)+3=2*(64*P-2)+1 by omega,
      show 2*(512*P-21)+11=1024*P-31 by omega] using h2)
  have B3 : ClockBudget 4 [128*P-3,1024*P-41,169] :=
    ⟨by omega,by omega,⟨by omega,by omega,by change 169%2=1; decide⟩⟩
  obtain ⟨c,C,e3,Q⟩ := corePlanOfBudget (128*P-3) [1024*P-41,169] B3
  have E3 : clockSweep 4 [128*P-3,1024*P-41,169]=[128*P-7,1024*P-57,233] := by
    change [(128*P-3)-4,(1024*P-41)-16,233]=_
    rw [show (128*P-3)-4=128*P-7 by omega,show (1024*P-41)-16=1024*P-57 by omega]
  rw [E3] at e3
  obtain ⟨rfl,rfl⟩ := List.cons.inj e3
  obtain ⟨h4,_,_⟩ := Q.runWithNoEThree (32*P+2*x) _
    ((.Z,0)::(.W,2*(4*P+y-1)+3)::(.O,0)::(.W,2*(s-1)+2)::T) (by
      simpa only [corePack,show 2*(16*P+x)+2=32*P+2*x+2 by omega,
        show 2*(64*P-3)+3=128*P-3 by omega,show 2*(512*P-21)+1=1024*P-41 by omega] using h3)
  obtain ⟨h5,_,_⟩ := bPeelTallToShort (16*P+x) (4*P+y-1) s (64*P-4) T [(.O,1),(.W,1024*P-57),(.O,1),(.W,233)] (by
    simpa only [corePack,show 2*(16*P+x)+1=32*P+2*x+1 by omega,
      show 2*(s-1)+2=2*s by omega,show 2*(64*P-4)+2=128*P-7+1 by omega] using h4)
  simpa only [List.length_cons,List.length_nil,coreCount,shortCount,
    show 2*(4*P+y-1)+1=8*P+2*y-1 by omega,
    show 2*(16*P+x)+1=32*P+2*x+1 by omega,
    show 2*(64*P-4)+1=128*P-7 by omega,Nat.add_assoc] using h5

#print axioms bThirdPassBridge

theorem bClosedThirdPass {n : Nat} (x y z : Nat) (xs : List Nat)
    (h : MacroAt n ⟨.mBR,passWidthStack ((1024*arcPow (z::xs)+1)::9::(128*arcPow (z::xs)-1)::
      geoWidths 8 ((x+1)::y::z::xs)) passBase,[(.O,0)]⟩) :
    MacroAt (n+(18432*arcPow (z::xs)+6*(z::xs).length+1956))
      ⟨.mBR,passWidthStack ((1024*arcPow (z::xs)+105)::(768*arcPow (z::xs)-25)::
        (64*arcPow (z::xs)+1)::geoWidths 4 ((x+1)::y::z::xs)) passBase,[(.O,0)]⟩ := by
  let Q := arcPow xs
  let P := arcPow (z::xs)
  have Qp : 1≤Q := arcPow_pos xs
  have Pp : 1≤P := arcPow_pos (z::xs)
  have PP : P=4*Q := by simp [P,Q,arcPow,Nat.pow_succ,Nat.mul_comm]
  have h0 := bThirdPassBridge P x y (4*Q+z) ((.Z,1)::passWidthStack (geoWidths 8 xs) passBase)
    Pp (by omega) (by
      have AJ : 8*4^(y::z::xs).length+2*(x+1)+1=32*P+2*x+3 := by
        simp only [List.length_cons,Nat.pow_succ]
        change 8*(Q*4*4)+2*(x+1)+1=_
        omega
      have BJ : 8*4^(z::xs).length+2*y+1=8*P+2*y+1 := rfl
      have CJ : 8*4^xs.length+2*z+1=2*(4*Q+z)+1 := by change 8*Q+2*z+1=_; omega
      simpa only [P,geoWidths,passWidthStack,List.foldr_cons,AJ,BJ,CJ] using h)
  let A := geoArgs 4 xs
  have HA : geoArgs 4 (y::z::xs)=(4*P-1+y)::(4*Q-1+z)::A := rfl
  have B : peelInsertBudget (4*P-1+y) (4*Q-1+z) A :=
    peelBudget_of_args _ _ _ (HA ▸ geoArgs_budget 4 _ (by decide))
  have C : ClockBudget (peelNeed (A.length+1)) [32*P+2*x+1,128*P-7,1024*P-57,233] := by
    have HN : peelNeed (A.length+1)=16*P-2 := by
      simp only [A,geoArgs_length,peelNeed,Nat.pow_succ]
      change 16*(Q*4)-2=_
      omega
    rw [HN]
    refine ⟨by omega,by omega,⟨by omega,by omega,⟨by omega,by omega,?_⟩⟩⟩
    change 233%2=1
    decide
  have HL := geoWidths_peelLeft 4 xs passBase (by decide)
  have h1 := shortFrameSettles (4*P-1+y) (4*Q-1+z) (32*P+2*x+1) A [128*P-7,1024*P-57,233] B C (by
    have U : 2*(4*P-1+y)+1=8*P+2*y-1 := by omega
    have V : 2*(4*Q-1+z)+2=2*(4*Q+z) := by omega
    simp only [U,V,peelFrame,corePack]
    change (.Z,1)::passWidthStack (geoWidths 8 xs) passBase=peelLeft [(.Z,1),(.W,1),(.O,1)] A at HL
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
  rw [E,←HA,geoArgs_sealed 4 _ (by decide)] at h1
  have K : n+4218+(288*4^((List.length [128*P-7,1024*P-57,233])+A.length+1)
        -36*4^(List.length [128*P-7,1024*P-57,233])+6*A.length+7*(List.length [128*P-7,1024*P-57,233])+27)
      = n+(18432*P+6*(z::xs).length+1956) := by
    simp only [A,geoArgs_length,List.length_cons,List.length_nil,Nat.zero_add]
    rw [show 3+xs.length+1=xs.length+4 by omega,Nat.pow_add]
    change n+4218+(288*(Q*256)-2304+6*xs.length+21+27)=_
    omega
  rw [K] at h1
  have X : 4*4^(y::z::xs).length+2*(x+1)+1=16*P+2*x+3 := by
    simp only [List.length_cons,Nat.pow_succ]
    change 4*(Q*4*4)+2*(x+1)+1=_
    omega
  simpa only [P,passBase,List.cons_append,List.nil_append,geoWidths,X] using h1

#print axioms bClosedThirdPass
/-- Kernel-checked full first arc, from a two-word donor to the
four-word donor. The nonnegative slacks describe all left widths
at or above their geometric bounds. This theorem concerns a single
arc; it does not assert blank reachability or closure at D4. -/
theorem dTwoToDFourGeometric {n : Nat} (x y z : Nat) (xs : List Nat)
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,64*arcPow (z::xs)+2*x)::(.Z,1)::
        passWidthStack (geoWidths 16 (y::z::xs)) passBase,
      [(.W,1),(.O,1),(.W,256*arcPow (z::xs)-1),(.O,1),(.W,9)]⟩) :
    MacroAt (n+(115200*arcPow (z::xs)+24*(z::xs).length+4510))
      ⟨.mEL,(.O,2)::(.W,2*x+2)::(.Z,1)::
        passWidthStack (geoWidths 0 (y::z::xs)) passBase,
      [(.W,1),(.O,1),(.W,512*arcPow (z::xs)-27),(.O,1),(.W,97),(.O,1),
        (.W,4096*arcPow (z::xs)-31),(.O,1),(.W,129)]⟩ := by
  let P := arcPow (z::xs)
  let m := (z::xs).length
  have Pp : 1≤P := arcPow_pos (z::xs)
  have h1 := dTwoClosedPass1 x y (z::xs) h
  have h2 := bClosedRestartGeo (128*P+3) (96*P-2) 6 (x+1) y (z::xs) (by decide)
    (by change 64*P≤2*(96*P-2)+2; omega)
    (by change 256*P≤2*(128*P+3)+2; omega) (by
      have A : 2*(128*P+3)+3=256*P+9 := by omega
      have B : 2*(96*P-2)+3=192*P-1 := by omega
      rw [A,B]
      simpa only [P,passWidthStack,List.foldr_cons] using h1)
  have E2a : 2*(128*P+3)+1-(256*P-2)=9 := by omega
  have E2b : 2*(96*P-2)+3-64*P=128*P-1 := by omega
  rw [←show P=arcPow (z::xs) by rfl,E2a,E2b] at h2
  have h3 := bClosedThirdPass x y z xs h2
  have PP : arcPow (y::z::xs)=4*P := by simp [arcPow,P,Nat.pow_succ,Nat.mul_comm]
  have GP : geoWidths 4 (0::(x+1)::y::z::xs) =
      (64*P+1)::geoWidths 4 ((x+1)::y::z::xs) := by
    change (4*arcPow ((x+1)::y::z::xs)+2*0+1)::geoWidths 4 ((x+1)::y::z::xs)=_
    have QP : arcPow ((x+1)::y::z::xs)=16*P := by
      simp only [arcPow,List.length_cons,Nat.pow_succ,P]
      omega
    rw [QP,show 4*(16*P)+2*0+1=64*P+1 by omega]
  have h4 := bClosedRestartGeo (512*P+51) (384*P-14) 2 0 (x+1) (y::z::xs) (by decide)
    (by rw [PP]; omega)
    (by rw [PP]; omega) (by
      have A : 2*(512*P+51)+3=1024*P+105 := by omega
      have B : 2*(384*P-14)+3=768*P-25 := by omega
      rw [A,B]
      simpa only [P,passWidthStack,List.foldr_cons,GP] using h3)
  rw [PP] at h4
  have E4a : 1024*(4*P)+1=4096*P+1 := by omega
  have E4b : 2*(512*P+51)+1-(256*(4*P)-2)=105 := by omega
  have E4c : 2*(384*P-14)+3-64*(4*P)=512*P-25 := by omega
  rw [E4a,E4b,E4c] at h4
  have A : 2*(2048*P-17)+35=4096*P+1 := by omega
  have B : 2*(256*P-14)+3=512*P-25 := by omega
  have h5 := bFourthPacketToD4 (2048*P-17) (256*P-14) (x+1)
    ((.Z,1)::passWidthStack (geoWidths 0 (y::z::xs)) passBase) (by
    simp only [A,B]
    simpa only [passWidthStack,List.foldr_cons,show 2*2-4=0 by decide,geoWidths,Nat.zero_mul,Nat.zero_add,show 2*(x+1)+1=2*x+3 by omega] using h4)
  have C : 2*(2048*P-17)+3=4096*P-31 := by omega
  have D : 2*(256*P-14)+1=512*P-27 := by omega
  rw [C,D,show 2*(x+1)=2*x+2 by omega] at h5
  change MacroAt (n+(115200*P+24*m+4510)) _
  have K : n+(4608*P+6*m+38)+(18432*P+6*m+84)+(18432*P+6*m+1956)+
      (18432*(4*P)+6*(m+1)+84)+2342 = n+(115200*P+24*m+4510) := by omega
  rw [←K]
  exact h5

#print axioms dTwoToDFourGeometric
