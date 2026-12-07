/-- The arithmetic clock reserve after all smaller inherited
words have been placed at the front of the right-hand feed. -/
def p6GeoSurvivors (P m x y : Nat) : List Nat :=
    [2*(m*P+y)+1,8*(m*P)+2*x+1,2304*P-25,41984*P-319,
     4096*P-3863,147456*P-46393,65536*P+185577,786432*P+1]

def p6GeoSpent (P m x y : Nat) : List Nat :=
    [2*((m-8)*P+y-56)+129,2*(4*((m-8)*P)+x-34)+133,2*(1024*P-147)+525,
     2*(20480*P-699)+2103,233,2*(65536*P-17500)+4991,251113,2*(524288*P-131072)+1]

private theorem p6BudgetEight (j a b c d e f g h : Nat)
    (J : j%2=0)
    (A : a%2=1) (B : b%2=1) (C : c%2=1) (D : d%2=1)
    (E : e%2=1) (F : f%2=1) (G : g%2=1) (H : h%2=1) :
    ClockBudget j [a+j,b+4*j,c+16*j,d+64*j,e+256*j,f+1024*j,g+4096*j,h] := by
  simp only [ClockBudget,←Nat.mul_assoc]
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
     by omega,by omega,by omega,by omega,by omega,by omega,H⟩

private theorem p6SpendEight (j a b c d e f g h : Nat) :
    clockSweep j [a+j,b+4*j,c+16*j,d+64*j,e+256*j,f+1024*j,g+4096*j,h] =
      [a,b,c,d,e,f,g,h+16384*j] := by
  -- The coefficients are [1,4,16,64,256,1024,4096,16384].
  -- Stop symbolic reduction before specializing any large constant.
  simp only [clockSweep,←Nat.mul_assoc,Nat.add_sub_cancel]

private theorem p6GeoSurvivorDebitShape (P m x y : Nat) (H : 4≤P) (M : 44≤m) :
    let j := 16*(P-1)
    p6GeoSurvivors P m x y =
      [2*((m-8)*P+y-56)+129+j,2*(4*((m-8)*P)+x-34)+133+4*j,
       2*(1024*P-147)+525+16*j,2*(20480*P-699)+2103+64*j,233+256*j,
       2*(65536*P-17500)+4991+1024*j,251113+4096*j,786432*P+1] := by
  dsimp only [p6GeoSurvivors]
  have E : (m-8)*P=m*P-8*P := by rw [Nat.sub_mul]
  have L : 44*P≤m*P := Nat.mul_le_mul_right P M
  rw [E]
  simp only [List.cons.injEq,and_true]
  repeat' constructor <;> omega

/-- All eight surviving words can afford the full cumulative
triad charge. The normalized packet exposes both fixed thin
widths, W234 and W251114, without a bounded scan. -/
theorem p6GeoSurvivorCertificate (P m x y : Nat) (H : 4≤P) (M : 44≤m) :
    ClockBudget (16*(P-1)) (p6GeoSurvivors P m x y) ∧
    clockSweep (16*(P-1)) (p6GeoSurvivors P m x y)=p6GeoSpent P m x y := by
  let j := 16*(P-1)
  have V := p6GeoSurvivorDebitShape P m x y H M
  change p6GeoSurvivors P m x y = _ at V
  change ClockBudget j (p6GeoSurvivors P m x y) ∧ clockSweep j (p6GeoSurvivors P m x y)=_
  rw [V]
  constructor
  · exact p6BudgetEight j _ _ _ _ _ _ _ _ (by dsimp [j]; omega)
      (by omega) (by omega) (by omega) (by omega) (by decide)
      (by omega) (by decide) (by omega)
  · rw [p6SpendEight]
    have K : 786432*P+1+16384*j=2*(524288*P-131072)+1 := by
      dsimp [j]
      have E : 16384*(16*(P-1))=262144*(P-1) := by rw [←Nat.mul_assoc]
      rw [E]
      omega
    rw [K]
    rfl

#print axioms p6GeoSurvivorCertificate
private theorem p6GeoArgsAppend (f : Nat) (A B : List Nat) :
    geoArgs f (A++B)=geoArgs (f*4^B.length) A ++ geoArgs f B := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [List.cons_append,geoArgs,List.length_append,ih,Nat.pow_add]
    rw [←Nat.mul_assoc,Nat.mul_right_comm]

def p6GeoUp (m : Nat) : List Nat → List Nat
  | [] => []
  | c::R => (m-1+c)::p6GeoUp (4*m) R

private theorem p6GeoUpReverse (f : Nat) (L : List Nat) : (geoArgs f L.reverse).reverse=p6GeoUp f L := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih =>
    rw [List.reverse_cons,p6GeoArgsAppend,List.reverse_append]
    simp only [geoArgs,List.length_cons,List.length_nil,Nat.pow_zero,Nat.mul_one,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.cons_append]
    simp only [show (4:Nat)^(0+1)=4 by decide]
    rw [Nat.mul_comm f 4,ih]
    rfl

private theorem p6GeoPeelLast (p q g l : Nat) (xs : List Nat) :
    peelEnd p q (xs++[g,l])=(g,l) ∧
       peelDonors p q (xs++[g,l])=(p::q::xs).map (fun v => 2*v+1) := by
  induction xs generalizing p q with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨A,B⟩ := ih q a
    exact ⟨A,by simpa only [peelDonors,List.cons_append,List.map_cons] using congrArg (fun L => (2*p+1)::L) B⟩

/-- After the initial seal, departing widths appear in reverse
order with geometrically increasing debit, and the same charge
can be carried into the fixed outer packet. -/
def p6GeoFeedPrefix (a : Nat) : List Nat → List Nat
  | [] => []
  | y::Y => (2*(a+y)+1)::p6GeoFeedPrefix (4*a) Y

@[simp] theorem p6GeoFeedPrefix_length (a : Nat) (U : List Nat) : (p6GeoFeedPrefix a U).length=U.length := by
  induction U generalizing a with
  | nil => rfl
  | cons b U ih => simp [p6GeoFeedPrefix,ih]

private theorem p6GeoFeedPrefixBudget (a : Nat) (U : List Nat) (A : 44≤a) :
    P6PrefixBudget 88 (p6GeoFeedPrefix a U) := by
  suffices H : ∀ j a, j≤2*a → P6PrefixBudget j (p6GeoFeedPrefix a U) by
    exact H 88 a (by omega)
  induction U with
  | nil => intros; trivial
  | cons y U ih =>
    intro j a J
    exact ⟨by omega,by omega,ih (4*j) (4*a) (by omega)⟩

private theorem p6GeoDebit (m b : Nat) (U R : List Nat) (MB : b≤m) (BP : 1≤b) :
    debitPrefix (2*b-2) ((p6GeoUp m U).map (fun x => 2*x+1) ++ R) =
      p6GeoFeedPrefix (m-b) U ++ debitPrefix (2*(b*4^U.length)-2) R := by
  induction U generalizing m b with
  | nil => simp [p6GeoFeedPrefix,p6GeoUp]
  | cons x U ih =>
    simp only [p6GeoUp,List.map_cons,List.cons_append,debitPrefix,p6GeoFeedPrefix,List.length_cons,Nat.pow_succ]
    have h : 2*(m-1+x)+1-(2*b-2)=2*(m-b+x)+1 := by omega
    rw [h,show 6+4*(2*b-2)=2*(4*b)-2 by omega,ih (4*m) (4*b) (by omega) (by omega),
      ←Nat.mul_sub]
    have K : 4*b*4^U.length=b*(4^U.length*4) := by ac_rfl
    rw [K]

#print axioms p6GeoUpReverse
#print axioms p6GeoDebit
def p6GeoPeel (P f x y g l : Nat) (U : List Nat) : List Nat :=
    (22528*P-161)::(1536*P-14)::geoArgs f (((x::y::U.reverse)++[g,l]))

private theorem p6GeoPeelSplit (P f x y g l : Nat) (U : List Nat) :
    p6GeoPeel P f x y g l U =
      ((22528*P-161)::(1536*P-14)::geoArgs (16*f) (x::y::U.reverse)) ++
        [4*f-1+g,f-1+l] := by
  unfold p6GeoPeel
  rw [p6GeoArgsAppend]
  simp only [List.length_cons,List.length_nil,show (0+1+1:Nat)=2 by decide,
    show (4:Nat)^2=16 by decide,Nat.mul_comm f 16,List.cons_append]
  simp only [geoArgs,List.length_cons,List.length_nil,Nat.pow_zero,Nat.mul_one,Nat.zero_add,
    show (4:Nat)^(0+1)=4 by decide,Nat.mul_comm f 4]

private theorem p6GeoPow (U : List Nat) :
    ∀ f x y g l, arcPow (p6GeoPeel (arcPow U) f x y g l U)=4096*arcPow U := by
  intro f x y g l
  change 4^(p6GeoPeel (arcPow U) f x y g l U).length=_
  have L : (p6GeoPeel (arcPow U) f x y g l U).length=U.length+6 := by
    simp [p6GeoPeel,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  rw [L,Nat.pow_add,show (4:Nat)^6=4096 by decide,Nat.mul_comm]
  rfl

private theorem p6GeoFeedAppend (a : Nat) (U V : List Nat) :
    p6GeoFeedPrefix a (U++V)=p6GeoFeedPrefix a U++p6GeoFeedPrefix (a*4^U.length) V := by
  induction U generalizing a with
  | nil => simp [p6GeoFeedPrefix]
  | cons c U ih =>
    simp only [List.cons_append,p6GeoFeedPrefix,List.length_cons,Nat.pow_succ,ih]
    have K : 4*a*4^U.length=a*(4^U.length*4) := by ac_rfl
    rw [K]

private theorem p6GeoOuterPacket (P : Nat) (HP : 4≤P) :
    debitPrefix (768*P-2)
      [2*(1536*P-14)+1,2*(22528*P-161)+1,2*(8192*P-1933)+1,2*(98304*P-23198)+1] ++
    clockSweep (48*(4096*P)-2) [2*(131072*P+92787)+1,9] =
      [2304*P-25,41984*P-319,4096*P-3863,147456*P-46393,65536*P+185577,786432*P+1] := by
  simp only [debitPrefix,clockSweep,List.append_nil,List.cons_append,List.nil_append,List.cons.injEq,and_true]
  repeat' constructor <;> omega

private theorem p6GeoSeedRight (f x y g l : Nat) (U : List Nat) (HP : 4≤arcPow U) (HF : 18≤f) :
    let P := arcPow U
    let V := p6GeoPeel P f x y g l U
    let a := 131072*P+92787
    let p := 98304*P-23198
    let q := 8192*P-1933
    peelEnd p q V=(4*f-1+g,f-1+l) ∧
      (debitPrefix 46 (peelDonors p q V).reverse ++ clockSweep (48*arcPow V-2) [2*a+1,9]) =
        p6GeoFeedPrefix (16*f-24) U ++ p6GeoSurvivors P (16*f-24) x y := by
  let P := arcPow U
  let V := p6GeoPeel P f x y g l U
  let a := 131072*P+92787
  let p := 98304*P-23198
  let q := 8192*P-1933
  obtain ⟨E,D⟩ := p6GeoPeelLast p q (4*f-1+g) (f-1+l)
    ((22528*P-161)::(1536*P-14)::geoArgs (16*f) (x::y::U.reverse))
  rw [←p6GeoPeelSplit] at E D
  refine ⟨E,?_⟩
  rw [D,p6GeoPow]
  have R : ((p::q::(22528*P-161)::(1536*P-14)::geoArgs (16*f) (x::y::U.reverse)).map (fun w => 2*w+1)).reverse =
      (p6GeoUp (16*f) (U++[y,x])).map (fun w => 2*w+1) ++
      [2*(1536*P-14)+1,2*(22528*P-161)+1,2*q+1,2*p+1] := by
    rw [←List.map_reverse]
    simp only [List.reverse_cons,List.append_assoc,List.map_append,List.map_cons,List.map_nil]
    have S := p6GeoUpReverse (16*f) (U++[y,x])
    rw [List.reverse_append] at S
    exact congrArg (fun L => L.map (fun v => 2*v+1) ++
      [2*(1536*P-14)+1,2*(22528*P-161)+1,2*q+1,2*p+1]) S
  rw [R]
  have J := p6GeoDebit (16*f) 24 (U++[y,x])
    [2*(1536*P-14)+1,2*(22528*P-161)+1,2*q+1,2*p+1] (by omega) (by decide)
  rw [show 2*24-2=46 by decide,List.length_append,show [y,x].length=2 by rfl,Nat.pow_add,
    show (4:Nat)^2=16 by decide] at J
  have K : 2*(24*(4^U.length*16))=768*P := by
    change 2*(24*(P*16))=_
    rw [Nat.mul_comm P 16,←Nat.mul_assoc,←Nat.mul_assoc]
  rw [K] at J
  rw [J,p6GeoFeedAppend,List.append_assoc]
  rw [p6GeoOuterPacket P HP]
  simp only [p6GeoSurvivors,p6GeoFeedPrefix,List.cons_append,List.nil_append,Nat.mul_add]
  have X : (16*f-24)*4^U.length=(16*f-24)*P := rfl
  rw [X]
  try simp only [List.cons.injEq,and_true]
  rw [←Nat.mul_assoc 2 4]
  simp only [show (2:Nat)*4=8 by decide,List.cons_append,List.nil_append]
  rw [List.append_assoc]
  rfl

#print axioms p6GeoSeedRight

private theorem p6GeoInsertBudget (f x y g l : Nat) (U : List Nat)
    (HP : 4≤arcPow U) (HF : 18≤f) :
    let P := arcPow U
    P6InsertBudget (98304*P-23198) (8192*P-1933) (p6GeoPeel P f x y g l U) := by
  let P := arcPow U
  let L := geoArgs f ((x::y::U.reverse)++[g,l])
  obtain ⟨a,b,R,E⟩ : ∃ a b R, L=a::b::R := ⟨_,_,_,rfl⟩
  have Bl := geoArgs_budget f ((x::y::U.reverse)++[g,l]) (by omega)
  change peelArgsBudget L at Bl
  rw [E] at Bl
  have B := peelInsertImpliesP6 a b R (peelBudget_of_args a b R Bl)
  have L0 : L.length=U.length+4 := by
    simp [L,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  have LR : R.length=U.length+2 := by rw [E] at L0; simp only [List.length_cons] at L0; omega
  change P6InsertBudget _ _ ((22528*P-161)::(1536*P-14)::L)
  rw [E]
  refine ⟨?_,?_,?_,?_,B⟩
  all_goals
    simp only [List.length_cons,LR,peelCharge_formula,Nat.pow_add,←Nat.mul_assoc]
    have H5 : 4^(2+1+1+1)=1024 := by decide
    have H4 : 4^(2+1+1)=256 := by decide
    have H3 : 4^(2+1)=64 := by decide
    have H2 : 4^2=16 := by decide
    simp only [←Nat.add_assoc,Nat.pow_add,Nat.mul_assoc] at H5 H4 H3 H2
    have E2 : 4^U.length=P := rfl
    simp only [E2,←Nat.mul_assoc]
    omega

private theorem p6GeoOrdinaryTime (U : List Nat) (k : Nat) (K : k=U.length+6) :
    3456*(4096*arcPow U)+38-k+p6TriadChainTime U.length 8+1380748+18*U.length =
      4608*(4096*arcPow U)+6*(U.length+5)-3337842 := by
  let P := arcPow U
  have P0 : U.length+1≤P := p6PowLinear U.length
  have A : U.length+1≤4718592*P := by omega
  have L : U.length≤P-1 := by omega
  unfold p6TriadChainTime
  change 3456*(4096*P)+38-k+(4718592*(P-1)-11*U.length)+1380748+18*U.length =
      4608*(4096*P)+6*(U.length+5)-3337842
  rw [←Nat.mul_assoc 3456,←Nat.mul_assoc 4608]
  omega

private theorem p6HalfNormalize (u d t : Nat) (H : d≤u) (E : 2*d=t+3) :
    2*(u-d)+3=2*u-t := by omega

/-- Sixth sweep for the ordinary geometric reset-five family.
All the intermediate right-clock budgets are supplied by the
geometry. The output retains the exact surviving odd words. -/
theorem dFourClosedPass6Geo {n : Nat} (f x y g l : Nat) (U : List Nat)
    (HF : 18≤f) (HU : U≠[])
    (h : MacroAt n
      ⟨.mBR,passWidthStack
        ((262144*arcPow U+185577)::(196608*arcPow U-46393)::(16384*arcPow U-3863)::
          (45056*arcPow U-319)::(3072*arcPow U-25)::geoWidths (2*f) ((x::y::U.reverse)++[g,l]))
        passBase,[(.O,0)]⟩) :
    ∃ e e' ys,
      ys.length=U.length ∧
      (2*e+59)::(2*e'+73)::ys.map (fun v => 2*v+3)=
        p6GeneratedWidths U.length (4*f+g-8) (f-1+l-2) [] (p6GeoFeedPrefix (16*f-24) U) ∧
      MacroAt (n+(4608*(4096*arcPow U)+6*(U.length+5)-3337842))
        ⟨.mBR,passWidthStack
          (phase6ResetWords (65536*arcPow U-17500) (524288*arcPow U-131072+7105)
           (20480*arcPow U-699) (1024*arcPow U-147)
           (4*((16*f-32)*arcPow U)+x-34) ((16*f-32)*arcPow U+y-56) e e' ys)
          passBase,[(.O,0)]⟩ := by
  let P := arcPow U
  let W := p6GeoPeel P f x y g l U
  let a := 131072*P+92787
  let p := 98304*P-23198
  let q := 8192*P-1933
  let j := 4*f+g-8
  let A := p6GeoFeedPrefix (16*f-24) U
  let V := p6GeoSurvivors P (16*f-24) x y
  have HP : 4≤P := by
    cases U with
    | nil => exact (HU rfl).elim
    | cons u U =>
      change 4≤4^(U.length+1)
      rw [Nat.pow_succ]
      have T : 1≤4^U.length := Nat.one_le_pow _ _ (by decide)
      omega
  have LA : A.length=U.length := p6GeoFeedPrefix_length _ _
  have NA : A≠[] := by intro Y; rw [Y] at LA; exact HU (List.length_eq_zero_iff.mp LA.symm)
  have LW : W.length=U.length+6 := by simp [W,p6GeoPeel,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  have PW : arcPow W=4096*P := p6GeoPow U f x y g l
  obtain ⟨F,S⟩ := p6GeoSeedRight f x y g l U HP HF
  change peelEnd p q W=(4*f-1+g,f-1+l) at F
  have SX : ((2*(peelEnd p q W).1+1)-10)::
      (debitPrefix 46 (peelDonors p q W).reverse ++ clockSweep (48*arcPow W-2) [2*a+1,9]) =
      (2*j+5)::(A++V) := by
    rw [S,F]
    have K : 2*(4*f-1+g)+1-10=2*j+5 := by dsimp [j]; omega
    rw [K]
  have B0 : ClockBudget (peelCharge 46 W.length) [2*a+1,9] := by
    rw [peelCharge_formula]
    change ClockBudget (48*arcPow W-2) [2*a+1,9]
    rw [PW]
    refine ⟨by omega,?_,by change 9%2=1; decide⟩
    dsimp [a]
    omega
  obtain ⟨C,V0⟩ := p6GeoSurvivorCertificate P (16*f-24) x y HP (by omega)
  have LC : p6TriadCharge A.length=16*(P-1) := by rw [LA]; rfl
  have CJ : ClockBudget (p6TriadCharge A.length) V := by rwa [LC]
  have E : (16*f-24)-8=16*f-32 := by omega
  have X : (.Z,1)::passWidthStack (geoWidths (2*f) ((x::y::U.reverse)++[g,l])) passBase =
    peelLeft ((.Z,1)::passBase) (geoArgs f ((x::y::U.reverse)++[g,l])) :=
      geoWidths_peelLeft f _ _ (by omega)
  have H0 : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
      peelLeft [(.Z,1),(.W,1),(.O,1)] W,[(.O,0)]⟩ := by
    dsimp only [W,p6GeoPeel]
    change MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
       (.Z,1)::(.W,2*(22528*P-161)+3)::(.Z,1)::(.W,2*(1536*P-14)+3)::
       peelLeft ((.Z,1)::passBase) (geoArgs f ((x::y::U.reverse)++[g,l])),[(.O,0)]⟩
    rw [←X]
    have E0 : 2*a+3=262144*P+185577 := by dsimp [a]; omega
    -- The leading half-width is normalized explicitly before passing to the macro theorem.
    have E1 : 2*p+3=196608*P-46393 := by
      change 2*(98304*P-23198)+3=_
      rw [←show 2*98304=196608 by decide,Nat.mul_assoc]
      exact p6HalfNormalize (98304*P) 23198 46393
        (Nat.le_trans (by decide : 23198≤98304*4) (Nat.mul_le_mul_left 98304 HP)) (by decide)
    have E2 : 2*q+3=16384*P-3863 := by
      change 2*(8192*P-1933)+3=_
      rw [←show 2*8192=16384 by decide,Nat.mul_assoc]
      exact p6HalfNormalize (8192*P) 1933 3863
        (Nat.le_trans (by decide : 1933≤8192*4) (Nat.mul_le_mul_left 8192 HP)) (by decide)
    have E3 : 2*(22528*P-161)+3=45056*P-319 := by
      change 2*(22528*P-161)+3=_
      rw [←show 2*22528=45056 by decide,Nat.mul_assoc]
      exact p6HalfNormalize (22528*P) 161 319
        (Nat.le_trans (by decide : 161≤22528*4) (Nat.mul_le_mul_left 22528 HP)) (by decide)
    have E4 : 2*(1536*P-14)+3=3072*P-25 := by
      change 2*(1536*P-14)+3=_
      rw [←show 2*1536=3072 by decide,Nat.mul_assoc]
      exact p6HalfNormalize (1536*P) 14 25
        (Nat.le_trans (by decide : 14≤1536*4) (Nat.mul_le_mul_left 1536 HP)) (by decide)
    rw [E0,E1,E2,E3,E4]
    exact h
  obtain ⟨e,e',ys,Q,Hw,Y⟩ := bP6RestartClosed a p q j (65536*P-17500)
      (524288*P-131072) (20480*P-699) (1024*P-147)
      (4*((16*f-32)*P)+x-34) ((16*f-32)*P+y-56) W A V
      (p6GeoInsertBudget f x y g l U HP HF) B0 (by dsimp [j]; omega) NA
      (p6GeoFeedPrefixBudget (16*f-24) U (by omega)) CJ (by rw [F]; omega) SX
      (by rw [LC]; simpa only [V,p6GeoSpent,E] using V0) H0
  have T := p6GeoOrdinaryTime U W.length LW
  rw [PW,LA,T] at Y
  rw [LA,F] at Hw
  exact ⟨e,e',ys,LA ▸ Q,Hw,Y⟩

#print axioms dFourClosedPass6Geo
private theorem p6FeedPrefixDebitTwice (a b : Nat) (U : List Nat) (H : b≤a) :
    p6PrefixDebit (2*b) (p6GeoFeedPrefix a U)=p6GeoFeedPrefix (a-b) U := by
  induction U generalizing a b with
  | nil => rfl
  | cons s U ih =>
    simp only [p6PrefixDebit,p6GeoFeedPrefix]
    have K : 4*(2*b)=2*(4*b) := by ac_rfl
    have I : 2*(a+s)+1-2*b=2*(a-b+s)+1 := by omega
    rw [K,I,ih _ _ (by omega),←Nat.mul_sub]

private theorem p6GeoGenerated (m p q : Nat) (U T : List Nat) (HP : 1≤p) (HM : 1≤m) :
    p6GeneratedWidths U.length p q T (p6GeoFeedPrefix (m+8) U) =
      (p6GeoFeedPrefix m U).reverse ++ (2*p+1)::(2*q+3)::T.map (fun v => 2*v+3) := by
  induction U generalizing m p q T with
  | nil => rfl
  | cons s U ih =>
    have E : (2*(m+8+s)+1-17)/2=m+s := by omega
    have G : p6PrefixDebit 48 (p6GeoFeedPrefix (4*(m+8)) U) = p6GeoFeedPrefix (4*m+8) U := by
      exact (p6FeedPrefixDebitTwice (4*(m+8)) 24 U (by omega)).trans
        (congrArg (fun x => p6GeoFeedPrefix x U) (by omega))
    simp only [List.length_cons,p6GeneratedWidths,p6GeoFeedPrefix,List.reverse_cons,List.append_assoc,
       List.cons_append,List.nil_append]
    rw [E,G,ih (4*m) (m+s) (p-1) (q::T) (by omega) (by omega)]
    simp only [List.cons_append,List.nil_append,List.map_cons,show 2*(p-1)+3=2*p+1 by omega]

private theorem p6GeoWidthsAppend (f : Nat) (U V : List Nat) :
    geoWidths f (U++V)=geoWidths (f*4^V.length) U++geoWidths f V := by
  induction U with
  | nil => rfl
  | cons s U ih =>
    simp only [List.cons_append,geoWidths,List.length_append,ih,Nat.pow_add]
    rw [←Nat.mul_assoc,Nat.mul_right_comm]

private theorem p6GeoFeedReverse (m : Nat) (U : List Nat) :
    (p6GeoFeedPrefix m U).reverse=geoWidths (2*m) U.reverse := by
  induction U generalizing m with
  | nil => rfl
  | cons s U ih =>
    rw [List.reverse_cons,p6GeoWidthsAppend]
    simp only [p6GeoFeedPrefix,List.reverse_cons,List.length_cons,List.length_nil,Nat.pow_zero,
      Nat.mul_one,Nat.zero_add,geoWidths,ih]
    simp only [show (4:Nat)^1=4 by decide,Nat.mul_add]
    have K : 2*(4*m)=2*m*4 := by ac_rfl
    rw [K]

private theorem p6GeoOutputWidths (f x y g l : Nat) (U R : List Nat) (e e' : Nat)
    (HP : 4≤arcPow U) (HF : 18≤f)
    (Hw : (2*e+59)::(2*e'+73)::R.map (fun v => 2*v+3)=
        p6GeneratedWidths U.length (4*f+g-8) (f-1+l-2) [] (p6GeoFeedPrefix (16*f-24) U)) :
    let P := arcPow U
    phase6ResetWords (65536*P-17500) (524288*P-131072+7105) (20480*P-699) (1024*P-147)
      (4*((16*f-32)*P)+x-34) ((16*f-32)*P+y-56) e e' R =
    [1048576*P-185439,231937,131072*P-34803,40960*P-317,2048*P-25] ++
      geoWidths (2*f-4) ((x::y::U.reverse)++[g,l]) := by
  let P := arcPow U
  let m := f-2
  have M : 16*f-24=16*m+8 := by dsimp [m]; omega
  have M2 : 16*f-32=16*m := by dsimp [m]; omega
  have L : 1≤16*m := by dsimp [m]; omega
  have LM : 16≤m := by dsimp [m]; omega
  rw [M,p6GeoGenerated (16*m) (4*f+g-8) (f-1+l-2) U [] (by omega) L,p6GeoFeedReverse] at Hw
  have V1 : 2*(4*f+g-8)+1=8*m+2*g+1 := by dsimp [m]; omega
  have V2 : 2*(f-1+l-2)+3=2*m+2*l+1 := by dsimp [m]; omega
  rw [V1,V2] at Hw
  have B : 32*P≤(16*m)*P := Nat.mul_le_mul_right P (by omega)
  have Z0 : 2*(524288*P-131072+7105)+62495=1048576*P-185439 := by omega
  have Z1 : 2*(65536*P-17500)+197=131072*P-34803 := by omega
  have Z2 : 2*(20480*P-699)+1081=40960*P-317 := by omega
  have Z3 : 2*(1024*P-147)+269=2048*P-25 := by omega
  have Z4 : 2*(4*((16*m)*P)+x-34)+69=8*((16*m)*P)+2*x+1 := by omega
  have Z5 : 2*((16*m)*P+y-56)+113=2*((16*m)*P)+2*y+1 := by omega
  simp only [phase6ResetWords,List.cons_append,List.nil_append,M2,←show P=arcPow U by rfl]
  have Pack := p6GeoWidthsAppend (2*m) (x::y::U.reverse) [g,l]
  have C : (2*m)*4^([g,l].length)=2*(16*m) := by
    change 2*m*4^2=2*(16*m)
    rw [show (4:Nat)^2=16 by decide]
    ac_rfl
  rw [C] at Pack
  change geoWidths (2*m) (x::y::(U.reverse++[g,l]))=_ at Pack
  rw [Z0,Z1,Z2,Z3,Z4,Z5,Hw,show 2*f-4=2*m by (dsimp [m]; omega),Pack]
  have P1 : 4^(U.reverse.length+1)=P*4 := by rw [List.length_reverse,Nat.pow_succ]; rfl
  have P0 : 4^U.reverse.length=P := by rw [List.length_reverse]; rfl
  simp only [geoWidths,List.length_cons,List.length_nil,Nat.pow_zero,Nat.mul_one,Nat.zero_add,
    List.map_nil,List.cons_append,P1,P0,show (4:Nat)^1=4 by decide]
  have E1 : 2*(16*m)*(P*4)=8*(16*m*P) := by
    rw [←show (2:Nat)*4=8 by decide]; ac_rfl
  have E2 : 2*(16*m)*P=2*(16*m*P) := by ac_rfl
  have E3 : 2*m*4=8*m := by rw [←show (2:Nat)*4=8 by decide]; ac_rfl
  rw [E1,E2,E3]

/-- Exact ordinary reset-six packet, with the inherited geometric
reserve decreased by one sweep and the five new leading words. -/
theorem dFourClosedPass6Exact {n : Nat} (f x y g l : Nat) (U : List Nat)
    (HF : 18≤f) (HU : U≠[])
    (h : MacroAt n
      ⟨.mBR,passWidthStack
        ((262144*arcPow U+185577)::(196608*arcPow U-46393)::(16384*arcPow U-3863)::
          (45056*arcPow U-319)::(3072*arcPow U-25)::geoWidths (2*f) ((x::y::U.reverse)++[g,l]))
        passBase,[(.O,0)]⟩) :
    MacroAt (n+(4608*(4096*arcPow U)+6*(U.length+5)-3337842))
      ⟨.mBR,passWidthStack
        ([1048576*arcPow U-185439,231937,131072*arcPow U-34803,40960*arcPow U-317,2048*arcPow U-25] ++
          geoWidths (2*f-4) ((x::y::U.reverse)++[g,l])) passBase,[(.O,0)]⟩ := by
  obtain ⟨e,e',R,_,Hw,H⟩ := dFourClosedPass6Geo f x y g l U HF HU h
  have HP : 4≤arcPow U := by
    cases U with
    | nil => exact (HU rfl).elim
    | cons r R =>
      change 4≤4^(R.length+1)
      rw [Nat.pow_succ]
      have N : 1≤4^R.length := Nat.one_le_pow _ _ (by decide)
      omega
  rw [p6GeoOutputWidths f x y g l U R e e' HP HF Hw] at H
  exact H

#print axioms dFourClosedPass6Exact
private theorem splitP6Tail (z u v t : Nat) (xs : List Nat) :
    ∃ (U : List Nat) (g l : Nat), z::u::v::t::xs=U.reverse++[g,l] ∧ U.length=xs.length+2 := by
  let L := z::u::v::t::xs
  have H := List.length_reverse (as:=L)
  cases E : L.reverse with
  | nil => simp [L,E] at H
  | cons l S =>
    cases S with
    | nil => simp [L,E] at H
    | cons g U =>
      have A : L=U.reverse++[g,l] := by
        have J := congrArg List.reverse E
        simpa only [List.reverse_reverse,List.reverse_cons,List.append_assoc,List.cons_append,
          List.nil_append] using J
      rw [E] at H
      simp only [L,List.length_cons] at H
      exact ⟨U,g,l,A,by omega⟩

/-- All six leading D4 sweeps with the same reserve as the fifth
sweep. The right-charge proof for the sixth sweep has no additional
premise about the values of the inherited slack words. -/
theorem dFourClosedPasses16 {n : Nat} (f x y z u v t : Nat) (xs : List Nat)
    (hf : 26≤f)
    (h : MacroAt n ⟨.mEL,(.O,2)::
      (.W,256*arcPow (v::t::xs)+2*(f*4^(y::z::u::v::t::xs).length+x))::(.Z,1)::
      passWidthStack (geoWidths (4+2*f) (y::z::u::v::t::xs)) passBase,
      [(.W,1),(.O,1),(.W,8192*arcPow (v::t::xs)-27),(.O,1),(.W,97),(.O,1),
        (.W,65536*arcPow (v::t::xs)-31),(.O,1),(.W,129)]⟩) :
    MacroAt (n+(7560*(65536*arcPow xs)+36*xs.length+302338))
      ⟨.mBR,passWidthStack
        ((16777216*arcPow xs-185439)::231937::(2097152*arcPow xs-34803)::
          (655360*arcPow xs-317)::(32768*arcPow xs-25)::geoWidths (2*f-20) ((x+1)::y::z::u::v::t::xs))
        passBase,[(.O,0)]⟩ := by
  obtain ⟨U,g,l,E,L⟩ := splitP6Tail z u v t xs
  have NU : U≠[] := by intro I; rw [I] at L; simp at L
  let P := arcPow xs
  let F := f-8
  have G : arcPow U=16*P := by
    change 4^U.length=16*P
    rw [L,Nat.pow_add,show 4^2=16 by decide,Nat.mul_comm]
    rfl
  have H := dFourClosedPasses15 f x y z u v t xs hf h
  have H0 : MacroAt (n+(2952*(65536*P)+30*xs.length+3640138))
    ⟨.mBR,passWidthStack
      ((262144*arcPow U+185577)::(196608*arcPow U-46393)::(16384*arcPow U-3863)::
        (45056*arcPow U-319)::(3072*arcPow U-25)::geoWidths (2*F) (((x+1)::y::U.reverse)++[g,l]))
      passBase,[(.O,0)]⟩ := by
    rw [G,←Nat.mul_assoc 262144,←Nat.mul_assoc 196608,←Nat.mul_assoc 16384,←Nat.mul_assoc 45056,←Nat.mul_assoc 3072,
      show 2*F=2*f-16 by dsimp [F]; omega]
    simpa only [List.cons_append,←E] using H
  have N := dFourClosedPass6Exact F (x+1) y g l U (by dsimp [F]; omega) NU H0
  rw [G,L,←Nat.mul_assoc 4096,
    ←Nat.mul_assoc 1048576,←Nat.mul_assoc 131072,←Nat.mul_assoc 40960,←Nat.mul_assoc 2048,
    show 2*F-4=2*f-20 by dsimp [F]; omega] at N
  have K : n+(2952*(65536*P)+30*xs.length+3640138)+
    (4608*(65536*P)+6*(xs.length+2+5)-3337842)=
      n+(7560*(65536*P)+36*xs.length+302338) := by
    have B : 1≤P := arcPow_pos xs
    rw [←Nat.mul_assoc 2952,←Nat.mul_assoc 4608,←Nat.mul_assoc 7560]
    omega
  rw [K] at N
  simpa only [P,List.nil_append,List.cons_append,←E,show 1048576*16=16777216 by decide,
    show 131072*16=2097152 by decide,show 40960*16=655360 by decide,show 2048*16=32768 by decide] using N

#print axioms dFourClosedPasses16
