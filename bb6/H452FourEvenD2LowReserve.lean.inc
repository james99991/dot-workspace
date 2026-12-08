set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem dFourClosedPass3GeoLow {n : Nat} (f x y z u t : Nat) (xs : List Nat)
    (hf : 10≤f) (hd : 4≤arcPow xs)
    (h : MacroAt n ⟨.mBR,passWidthStack
       ((262144*arcPow xs+1)::1289::(229376*arcPow xs-321)::(24576*arcPow xs-25)::
        geoWidths (2*f) (x::y::z::u::t::xs)) passBase,[(.O,0)]⟩) :
    MacroAt (n+(288*(16384*arcPow xs)+6*xs.length+278460))
      ⟨.mBR,passWidthStack
        ((262144*arcPow xs+15465)::(196608*arcPow xs-3865)::(212992*arcPow xs-319)::
          (20480*arcPow xs-25)::geoWidths (2*f-4) (x::y::z::u::t::xs))
        passBase,[(.O,0)]⟩ := by
  let P := arcPow xs
  let F := f*P
  have Pp : 1≤P := arcPow_pos xs
  have Fp : 10*P≤F := Nat.mul_le_mul_right P hf
  change 4≤P at hd
  let p := 131072*P-4096
  let q := 114688*P-672
  let r := 12288*P-524
  let a := 256*F+x-511
  let b := 64*F+y-1028
  let c := 16*F+z-260
  let d := 4*F+u-68
  let e := F+t-20
  have W0 : geoWidths (2*f) (x::y::z::u::t::xs)=
      (512*F+2*x+1)::(128*F+2*y+1)::(32*F+2*z+1)::(8*F+2*u+1)::(2*F+2*t+1)::geoWidths (2*f) xs := by
    have H0 : 2*f*4^(y::z::u::t::xs).length=512*F := by
      change 2*f*4^(xs.length+4)=512*(f*P)
      rw [Nat.pow_add]
      change 2*f*(P*256)=512*(f*P)
      ac_rfl
    have H1 : 2*f*4^(z::u::t::xs).length=128*F := by
      change 2*f*4^(xs.length+3)=128*(f*P)
      rw [Nat.pow_add]
      change 2*f*(P*64)=128*(f*P)
      ac_rfl
    have H2 : 2*f*4^(u::t::xs).length=32*F := by
      change 2*f*4^(xs.length+2)=32*(f*P)
      rw [Nat.pow_add]
      change 2*f*(P*16)=32*(f*P)
      ac_rfl
    have H3 : 2*f*4^(t::xs).length=8*F := by
      change 2*f*4^(xs.length+1)=8*(f*P)
      rw [Nat.pow_add]
      change 2*f*(P*4)=8*(f*P)
      ac_rfl
    have H4 : 2*f*4^xs.length=2*F := by change 2*f*P=2*(f*P); rw [Nat.mul_assoc]
    simp only [geoWidths,H0,H1,H2,H3,H4]
  have GA : geoArgs f (u::t::xs)=(d+67)::(e+19)::geoArgs f xs := by
    rw [geoArgs_twoHead]
    change (f*(4*P)-1+u)::(f*P-1+t)::geoArgs f xs=_
    rw [show f*(4*P)=4*F by dsimp [F]; ac_rfl]
    rw [show 4*F-1+u=d+67 by dsimp [d]; omega,
        show F-1+t=e+19 by dsimp [e]; omega]
  have I : peelInsertBudget (d+67) (e+19) (geoArgs f xs) :=
    peelBudget_of_args _ _ _ (GA ▸ geoArgs_budget f _ (by omega))
  have J : peelNeed ((geoArgs f xs).length+1)=64*P-2 := by
    rw [geoArgs_length]; unfold peelNeed; rw [Nat.pow_succ]
    change 16*(P*4)-2=_
    rw [Nat.mul_comm P,←Nat.mul_assoc]
  have BV : ClockBudget (peelNeed ((geoArgs f xs).length+1)) (phase3Recovered p q r a b c) := by
    rw [J]
    unfold phase3Recovered
    refine ⟨by omega,?_,⟨by omega,?_,⟨by omega,?_,⟨by omega,?_,⟨by omega,?_,⟨by omega,?_,?_⟩⟩⟩⟩⟩⟩
    · change 64*P-2+1≤2*c+519; dsimp [c]; omega
    · change 4*(64*P-2)+1≤2*b+2049; dsimp [b]; omega
    · change 4*(4*(64*P-2))+1≤2*a+991; dsimp [a]; omega
    · change 4*(4*(4*(64*P-2)))+1≤2*r+895; dsimp [r]; omega
    · change 4*(4*(4*(4*(64*P-2))))+1≤2*q+513; dsimp [q]; omega
    · change 4*(4*(4*(4*(4*(64*P-2)))))+1≤2*p+2279; dsimp [p]; omega
    · change 23657%2=1; decide
  have H := dFourClosedPass3 p q r a b c d e (geoArgs f xs) I BV (by
    unfold phase3Input
    have tail := geoWidths_peelLeft f xs passBase (by omega)
    rw [show peelLeft [(.Z,1),(.W,1),(.O,1)] (geoArgs f xs)=
      (.Z,1)::passWidthStack (geoWidths (2*f) xs) passBase by exact tail.symm]
    simp only [W0,passWidthStack,List.foldr_cons,List.cons_append,List.nil_append] at h
    simpa only [passWidthStack,
      show 2*p+8193=262144*P+1 by dsimp [p]; omega,
      show 2*q+1023=229376*P-321 by dsimp [q]; omega,
      show 2*r+1023=24576*P-25 by dsimp [r]; omega,
      show 2*a+1023=512*F+2*x+1 by dsimp [a]; omega,
      show 2*b+2057=128*F+2*y+1 by dsimp [b]; omega,
      show 2*c+521=32*F+2*z+1 by dsimp [c]; omega,
      show 2*d+137=8*F+2*u+1 by dsimp [d]; omega,
      show 2*e+41=2*F+2*t+1 by dsimp [e]; omega] using h)
  have PP : arcPow (geoArgs f xs)=P := by change 4^(geoArgs f xs).length=4^xs.length; rw [geoArgs_length]
  rw [PP,geoArgs_length,←GA,geoArgs_sealed f _ (by omega)] at H
  have V : (clockSweep (64*P-2) (phase3Recovered p q r a b c)).reverse =
      [262144*P+15465,196608*P-3865,212992*P-319,20480*P-25,
        512*F+2*x+1-1024*P,128*F+2*y+1-256*P,32*F+2*z+1-64*P] := by
    simp only [phase3Recovered,clockSweep,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.append_assoc,List.cons_append,List.nil_append,List.cons.injEq,and_true,true_and]
    dsimp [p,q,r,a,b,c]
    repeat' constructor <;> omega
  rw [V] at H
  have J0 : (2*f-4)*4^(y::z::u::t::xs).length+2*x+1=512*F+2*x+1-1024*P := by
    change (2*f-4)*4^(xs.length+4)+2*x+1=_
    rw [Nat.pow_add]
    change (2*f-4)*(P*256)+2*x+1=_
    rw [Nat.sub_mul]
    rw [show 2*f*(P*256)=512*F by dsimp [F]; ac_rfl,
      show 4*(P*256)=1024*P by rw [Nat.mul_comm P,←Nat.mul_assoc]]
    omega
  have J1 : (2*f-4)*4^(z::u::t::xs).length+2*y+1=128*F+2*y+1-256*P := by
    change (2*f-4)*4^(xs.length+3)+2*y+1=_
    rw [Nat.pow_add,Nat.sub_mul]
    change 2*f*(P*64)-4*(P*64)+2*y+1=_
    rw [show 2*f*(P*64)=128*F by dsimp [F]; ac_rfl,
      show 4*(P*64)=256*P by rw [Nat.mul_comm P,←Nat.mul_assoc]]
    omega
  have J2 : (2*f-4)*4^(u::t::xs).length+2*z+1=32*F+2*z+1-64*P := by
    change (2*f-4)*4^(xs.length+2)+2*z+1=_
    rw [Nat.pow_add,Nat.sub_mul]
    change 2*f*(P*16)-4*(P*16)+2*z+1=_
    rw [show 2*f*(P*16)=32*F by dsimp [F]; ac_rfl,
      show 4*(P*16)=64*P by rw [Nat.mul_comm P,←Nat.mul_assoc]]
    omega
  simpa only [P,geoWidths,J0,J1,J2,List.cons_append,List.nil_append] using H

#print axioms dFourClosedPass3GeoLow

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem dFourClosedPass5GeoLow {n : Nat} (f x y z u v t : Nat) (xs : List Nat)
    (hf : 6≤f) (hd : 4≤arcPow xs)
    (h : MacroAt n ⟨.mBR,passWidthStack
       ((4194304*arcPow xs+1)::15465::(524288*arcPow xs-3865)::(786432*arcPow xs-319)::
        (65536*arcPow xs-25)::geoWidths (2*f) (x::y::z::u::v::t::xs)) passBase,[(.O,0)]⟩) :
    MacroAt (n+(1152*(65536*arcPow xs)+6*xs.length+3340488))
      ⟨.mBR,passWidthStack
        ((4194304*arcPow xs+185577)::(3145728*arcPow xs-46393)::(262144*arcPow xs-3863)::
          (720896*arcPow xs-319)::(49152*arcPow xs-25)::geoWidths (2*f-4) (x::y::z::u::v::t::xs))
        passBase,[(.O,0)]⟩ := by
  let P := arcPow xs
  let F := f*P
  have Pp : 1≤P := arcPow_pos xs
  have Fp : 6*P≤F := Nat.mul_le_mul_right P hf
  change 4≤P at hd
  let p := 2097152*P-32768
  let q := 262144*P-6028
  let r := 393216*P-1183
  let s := 32768*P-268
  let a := 1024*F+x-127
  let b := 256*F+y-31
  let c := 64*F+z-15
  let d := 16*F+u-52
  let e := 4*F+v-16
  let U := F+t
  have W0 : geoWidths (2*f) (x::y::z::u::v::t::xs)=
      (2048*F+2*x+1)::(512*F+2*y+1)::(128*F+2*z+1)::(32*F+2*u+1)::
      (8*F+2*v+1)::(2*F+2*t+1)::geoWidths (2*f) xs := by
    have H0 : 2*f*4^(y::z::u::v::t::xs).length=2048*F := by
      change 2*f*4^(xs.length+5)=2048*(f*P)
      rw [Nat.pow_add]
      change 2*f*(P*1024)=2048*(f*P)
      ac_rfl
    have H1 : 2*f*4^(z::u::v::t::xs).length=512*F := by
      change 2*f*4^(xs.length+4)=512*(f*P)
      rw [Nat.pow_add]
      change 2*f*(P*256)=512*(f*P)
      ac_rfl
    have H2 : 2*f*4^(u::v::t::xs).length=128*F := by
      change 2*f*4^(xs.length+3)=128*(f*P)
      rw [Nat.pow_add]
      change 2*f*(P*64)=128*(f*P)
      ac_rfl
    have H3 : 2*f*4^(v::t::xs).length=32*F := by
      change 2*f*4^(xs.length+2)=32*(f*P)
      rw [Nat.pow_add]
      change 2*f*(P*16)=32*(f*P)
      ac_rfl
    have H4 : 2*f*4^(t::xs).length=8*F := by
      change 2*f*4^(xs.length+1)=8*(f*P)
      rw [Nat.pow_add]
      change 2*f*(P*4)=8*(f*P)
      ac_rfl
    have H5 : 2*f*4^xs.length=2*F := by change 2*f*P=2*(f*P); rw [Nat.mul_assoc]
    simp only [geoWidths,H0,H1,H2,H3,H4,H5]
  have GA : geoArgs f (v::t::xs)= (e+15)::(U-1)::geoArgs f xs := by
    rw [geoArgs_twoHead]
    change (f*(4*P)-1+v)::(f*P-1+t)::geoArgs f xs=_
    rw [show f*(4*P)=4*F by dsimp [F]; ac_rfl]
    rw [show 4*F-1+v=e+15 by dsimp [e]; omega,
        show F-1+t=U-1 by dsimp [U]; omega]
  have I : peelInsertBudget (e+15) (U-1) (geoArgs f xs) :=
    peelBudget_of_args _ _ _ (GA ▸ geoArgs_budget f _ (by omega))
  have J : peelNeed ((geoArgs f xs).length+1)=64*P-2 := by
    rw [geoArgs_length]; unfold peelNeed; rw [Nat.pow_succ]
    change 16*(P*4)-2=_
    rw [Nat.mul_comm P,←Nat.mul_assoc]
  have B : ClockBudget 4 [2*c+27,2*b+47,2*a+191,2*s+255,2*r+1023,2*q+4097,2*p+2759,251113] := by
    refine ⟨by omega,?_,⟨by omega,?_,⟨by omega,?_,⟨by omega,?_,⟨by omega,?_,⟨by omega,?_,⟨by omega,?_,?_⟩⟩⟩⟩⟩⟩⟩
    · change 4+1≤2*c+27; dsimp [c]; omega
    · change 16+1≤2*b+47; dsimp [b]; omega
    · change 64+1≤2*a+191; dsimp [a]; omega
    · change 256+1≤2*s+255; dsimp [s]; omega
    · change 1024+1≤2*r+1023; dsimp [r]; omega
    · change 4096+1≤2*q+4097; dsimp [q]; omega
    · change 16384+1≤2*p+2759; dsimp [p]; omega
    · change 251113%2=1; decide
  have BV : ClockBudget (peelNeed ((geoArgs f xs).length+1)) (phase5Recovered p q r s a b c d) := by
    rw [J]
    unfold phase5Recovered
    refine ⟨by omega,?_,⟨by omega,?_,⟨by omega,?_,⟨by omega,?_,⟨?_,?_,⟨?_,?_,⟨by omega,?_,⟨?_,?_,?_⟩⟩⟩⟩⟩⟩⟩⟩
    · dsimp [d]; omega
    · dsimp [c]; omega
    · dsimp [b]; omega
    · dsimp [a]; omega
    · change (2*s+255-256)%2=1; dsimp [s]; omega
    · dsimp [s]; omega
    · change (2*r+1023-1024)%2=1; dsimp [r]; omega
    · dsimp [r]; omega
    · dsimp [q]; omega
    · change (2*p+2759-16384)%2=1; dsimp [p]; omega
    · dsimp [p]; omega
    · change 316649%2=1; decide
  have H := dFourClosedPass5 p q r s a b c d e U (geoArgs f xs) (by dsimp [U]; omega) B I BV (by
    unfold phase5Input
    have tail := geoWidths_peelLeft f xs passBase (by omega)
    rw [show peelLeft [(.Z,1),(.W,1),(.O,1)] (geoArgs f xs)=
      (.Z,1)::passWidthStack (geoWidths (2*f) xs) passBase by exact tail.symm]
    simp only [W0,passWidthStack,List.foldr_cons,List.cons_append,List.nil_append] at h
    simpa only [passWidthStack,
      show 2*p+65537=4194304*P+1 by dsimp [p]; omega,
      show 2*q+8191=524288*P-3865 by dsimp [q]; omega,
      show 2*r+2047=786432*P-319 by dsimp [r]; omega,
      show 2*s+511=65536*P-25 by dsimp [s]; omega,
      show 2*a+255=2048*F+2*x+1 by dsimp [a]; omega,
      show 2*b+63=512*F+2*y+1 by dsimp [b]; omega,
      show 2*c+31=128*F+2*z+1 by dsimp [c]; omega,
      show 2*d+105=32*F+2*u+1 by dsimp [d]; omega,
      show 2*e+33=8*F+2*v+1 by dsimp [e]; omega,
      show 2*U+1=2*F+2*t+1 by dsimp [U]; omega] using h)
  have PP : arcPow (geoArgs f xs)=P := by change 4^(geoArgs f xs).length=4^xs.length; rw [geoArgs_length]
  rw [PP,geoArgs_length,←GA,geoArgs_sealed f _ (by omega)] at H
  have V : (clockSweep (64*P-2) (phase5Recovered p q r s a b c d)).reverse =
      [4194304*P+185577,3145728*P-46393,262144*P-3863,720896*P-319,49152*P-25,
        2048*F+2*x+1-4096*P,512*F+2*y+1-1024*P,128*F+2*z+1-256*P,32*F+2*u+1-64*P] := by
    simp only [phase5Recovered,clockSweep,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.append_assoc,List.cons_append,List.nil_append,List.cons.injEq,and_true,true_and]
    dsimp [p,q,r,s,a,b,c,d]
    repeat' constructor <;> omega
  rw [V] at H
  have J0 : (2*f-4)*4^(y::z::u::v::t::xs).length+2*x+1=2048*F+2*x+1-4096*P := by
    change (2*f-4)*4^(xs.length+5)+2*x+1=_
    rw [Nat.pow_add,Nat.sub_mul]
    change 2*f*(P*1024)-4*(P*1024)+2*x+1=_
    rw [show 2*f*(P*1024)=2048*F by dsimp [F]; ac_rfl,
      show 4*(P*1024)=4096*P by rw [Nat.mul_comm P,←Nat.mul_assoc]]
    omega
  have J1 : (2*f-4)*4^(z::u::v::t::xs).length+2*y+1=512*F+2*y+1-1024*P := by
    change (2*f-4)*4^(xs.length+4)+2*y+1=_
    rw [Nat.pow_add,Nat.sub_mul]
    change 2*f*(P*256)-4*(P*256)+2*y+1=_
    rw [show 2*f*(P*256)=512*F by dsimp [F]; ac_rfl,
      show 4*(P*256)=1024*P by rw [Nat.mul_comm P,←Nat.mul_assoc]]
    omega
  have J2 : (2*f-4)*4^(u::v::t::xs).length+2*z+1=128*F+2*z+1-256*P := by
    change (2*f-4)*4^(xs.length+3)+2*z+1=_
    rw [Nat.pow_add,Nat.sub_mul]
    change 2*f*(P*64)-4*(P*64)+2*z+1=_
    rw [show 2*f*(P*64)=128*F by dsimp [F]; ac_rfl,
      show 4*(P*64)=256*P by rw [Nat.mul_comm P,←Nat.mul_assoc]]
    omega
  have J3 : (2*f-4)*4^(v::t::xs).length+2*u+1=32*F+2*u+1-64*P := by
    change (2*f-4)*4^(xs.length+2)+2*u+1=_
    rw [Nat.pow_add,Nat.sub_mul]
    change 2*f*(P*16)-4*(P*16)+2*u+1=_
    rw [show 2*f*(P*16)=32*F by dsimp [F]; ac_rfl,
      show 4*(P*16)=64*P by rw [Nat.mul_comm P,←Nat.mul_assoc]]
    omega
  simpa only [P,geoWidths,J0,J1,J2,J3,List.cons_append,List.nil_append] using H

#print axioms dFourClosedPass5GeoLow
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem p6GeoSurvivorDebitShapeLow (P m x y : Nat) (H : 4≤P) (M : 40≤m) :
    let j := 16*(P-1)
    p6GeoSurvivors P m x y =
      [2*((m-8)*P+y-56)+129+j,2*(4*((m-8)*P)+x-34)+133+4*j,
       2*(1024*P-147)+525+16*j,2*(20480*P-699)+2103+64*j,233+256*j,
       2*(65536*P-17500)+4991+1024*j,251113+4096*j,786432*P+1] := by
  dsimp only [p6GeoSurvivors]
  have E : (m-8)*P=m*P-8*P := by rw [Nat.sub_mul]
  have L : 40*P≤m*P := Nat.mul_le_mul_right P M
  rw [E]
  simp only [List.cons.injEq,and_true]
  repeat' constructor <;> omega

theorem p6GeoSurvivorCertificateLow (P m x y : Nat) (H : 4≤P) (M : 40≤m) :
    ClockBudget (16*(P-1)) (p6GeoSurvivors P m x y) ∧
    clockSweep (16*(P-1)) (p6GeoSurvivors P m x y)=p6GeoSpent P m x y := by
  let j := 16*(P-1)
  have V := p6GeoSurvivorDebitShapeLow P m x y H M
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

theorem p6GeoSeedRightLow (f x y g l : Nat) (U : List Nat) (HP : 4≤arcPow U) (HF : 4≤f) :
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

theorem p6GeoInsertBudgetLow (f x y g l : Nat) (U : List Nat)
    (HP : 4≤arcPow U) (HF : 4≤f) :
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

theorem dFourClosedPass6GeoLow {n : Nat} (f x y g l : Nat) (U : List Nat)
    (HF : 4≤f) (HU : U≠[])
    (HInner : P6PrefixBudget 88 (p6GeoFeedPrefix (16*f-24) U)) (HG : 44≤4*f+g)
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
  obtain ⟨F,S⟩ := p6GeoSeedRightLow f x y g l U HP HF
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
  obtain ⟨C,V0⟩ := p6GeoSurvivorCertificateLow P (16*f-24) x y HP (by omega)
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
      (p6GeoInsertBudgetLow f x y g l U HP HF) B0 (by dsimp [j]; omega) NA
      HInner CJ (by rw [F]; omega) SX
      (by rw [LC]; simpa only [V,p6GeoSpent,E] using V0) H0
  have T := p6GeoOrdinaryTime U W.length LW
  rw [PW,LA,T] at Y
  rw [LA,F] at Hw
  exact ⟨e,e',ys,LA ▸ Q,Hw,Y⟩

theorem p6GeoOutputWidthsLow (f x y g l : Nat) (U R : List Nat) (e e' : Nat)
    (HP : 4≤arcPow U) (HF : 4≤f)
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
  have LM : 2≤m := by dsimp [m]; omega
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

theorem dFourClosedPass6ExactLow {n : Nat} (f x y g l : Nat) (U : List Nat)
    (HF : 4≤f) (HU : U≠[])
    (HInner : P6PrefixBudget 88 (p6GeoFeedPrefix (16*f-24) U)) (HG : 44≤4*f+g)
    (h : MacroAt n
      ⟨.mBR,passWidthStack
        ((262144*arcPow U+185577)::(196608*arcPow U-46393)::(16384*arcPow U-3863)::
          (45056*arcPow U-319)::(3072*arcPow U-25)::geoWidths (2*f) ((x::y::U.reverse)++[g,l]))
        passBase,[(.O,0)]⟩) :
    MacroAt (n+(4608*(4096*arcPow U)+6*(U.length+5)-3337842))
      ⟨.mBR,passWidthStack
        ([1048576*arcPow U-185439,231937,131072*arcPow U-34803,40960*arcPow U-317,2048*arcPow U-25] ++
          geoWidths (2*f-4) ((x::y::U.reverse)++[g,l])) passBase,[(.O,0)]⟩ := by
  obtain ⟨e,e',R,_,Hw,H⟩ := dFourClosedPass6GeoLow f x y g l U HF HU HInner HG h
  have HP : 4≤arcPow U := by
    cases U with
    | nil => exact (HU rfl).elim
    | cons r R =>
      change 4≤4^(R.length+1)
      rw [Nat.pow_succ]
      have N : 1≤4^R.length := Nat.one_le_pow _ _ (by decide)
      omega
  rw [p6GeoOutputWidthsLow f x y g l U R e e' HP HF Hw] at H
  exact H

#print axioms dFourClosedPass6ExactLow
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
private theorem p7GeoWordLow (s x k : Nat) (L : List Nat) (H : 2≤s) (J : k+2≤L.length) :
    ∃ a : Nat, (2*s)*4^L.length+2*x+1=2*a+(32*4^k+1) := by
  have P : 4^(k+2)≤4^L.length := Nat.pow_le_pow_right (by decide : 0<4) J
  rw [Nat.pow_add,show (4:Nat)^2=16 by decide] at P
  have B : 16*4^k≤s*4^L.length := by
    have X := Nat.mul_le_mul_right (4^L.length) H
    omega
  refine ⟨s*4^L.length+x-16*4^k,?_⟩
  rw [Nat.mul_assoc]
  omega

theorem p7CarryInsertBudgetLow (s x y : Nat) (R : List Nat) (Hs : 2≤s) :
    p7PeelInsert 62 (s*4^(R.length+1)+x-1) (s*4^R.length+y-1) (geoArgs s R) := by
  induction R generalizing x y with
  | nil => exact True.intro
  | cons a R ih =>
    simp only [p7PeelInsert,geoArgs,List.length_cons]
    constructor
    · rw [geoArgs_length,peelCharge_formula]
      have B := Nat.mul_le_mul_right (4^R.length) Hs
      have P : 1≤(4:Nat)^R.length := Nat.one_le_pow _ _ (by decide)
      have V : s*4^(R.length+1+1)=16*(s*4^R.length) := by
        rw [Nat.pow_succ,Nat.pow_succ,←show (4:Nat)*4=16 by decide]
        ac_rfl
      rw [V,show (62:Nat)+2=64 by decide]
      omega
    · have B := Nat.mul_le_mul_right (4^R.length) Hs
      have P : 1≤(4:Nat)^R.length := Nat.one_le_pow _ _ (by decide)
      have V : s*4^R.length-1+a=s*4^R.length+a-1 := by omega
      rw [V]
      exact ih y a

theorem p7InheritedDebitsLow (s g l p q : Nat) (U R : List Nat) (Hs : 2≤s)
    (h : p::q::R=geoArgs s (U++[g,l])) :
    ∃ j u, peelEnd p q R=(j,u+1) ∧ 14≤2*j ∧
      (debitPrefix 62 (peelDonors p q R).reverse).reverse ++ [(2*j+1)-14,2*u+1] =
      geoWidths (2*s-4) (U++[g,l]) := by
  have E : geoArgs s (U++[g,l])=geoArgs (s*16) U ++ [4*s-1+g,s-1+l] := by
    rw [p6GeoArgsAppend]
    simp only [geoArgs,List.length_cons,List.length_nil,Nat.pow_zero,Nat.mul_one,Nat.zero_add,
      show (4:Nat)^2=16 by decide, show (4:Nat)^(0+1)=4 by decide,Nat.mul_comm s 4]
  rw [E] at h
  obtain ⟨S,P⟩ := p7PeelSplitLast (geoArgs (s*16) U) (4*s-1+g) (s-1+l) p q R h
  refine ⟨4*s-1+g,s-2+l, ?_, by omega, ?_⟩
  · rw [S, show s-1+l=s-2+l+1 by omega]
  have RR : (geoArgs (s*16) U).reverse=p6GeoUp (s*16) U.reverse := by
    simpa only [List.reverse_reverse] using p6GeoUpReverse (s*16) U.reverse
  rw [P,←List.map_reverse,RR]
  have F := p6GeoDebit (s*16) 32 U.reverse [] (by omega) (by decide)
  simp only [List.append_nil, debitPrefix,show (2:Nat)*32-2=62 by decide] at F
  rw [F,p6GeoFeedReverse,List.reverse_reverse, p6GeoWidthsAppend]
  have Q : 2*(s*16-32)=(2*s-4)*16 := by omega
  rw [Q]
  have G : (2*(4*s-1+g)+1)-14=(2*s-4)*4+2*g+1 := by omega
  have L : 2*(s-2+l)+1=(2*s-4)+2*l+1 := by omega
  simp only [geoWidths,List.length_cons,List.length_nil,Nat.pow_zero,Nat.mul_one,Nat.zero_add,
    show (4:Nat)^2=16 by decide,show (4:Nat)^(0+1)=4 by decide,G,L]

private theorem p7GeoCarryShapeLow (s a b : Nat) (U : List Nat) (Hs : 2≤s) :
    geoArgs s (a::b::U)=(s*4^(U.length+1)+a-1)::(s*4^U.length+b-1)::geoArgs s U := by
  simp only [geoArgs,List.length_cons]
  have F : 1≤(4:Nat)^U.length := Nat.one_le_pow _ _ (by decide)
  have G : 1≤4^(U.length+1) := Nat.one_le_pow _ _ (by decide)
  have E := Nat.mul_le_mul_right (4^U.length) Hs
  have K := Nat.mul_le_mul_right (4^(U.length+1)) Hs
  rw [show s*4^(U.length+1)-1+a=s*4^(U.length+1)+a-1 by omega,
      show s*4^U.length-1+b=s*4^U.length+b-1 by omega]

theorem bP7CloseDeepNormalizedLow {n : Nat} (s a b g l : Nat) (U V F : List Nat)
    (Hs : 2≤s) (HF : F.length=7) (HV : a::b::U=V++[g,l])
    (h : let P := 4^(U.length+1)
         let p := s*4^(U.length+1)+a-1
         let q := s*4^U.length+b-1
         let right := p7SealFeedPrefix ((4*s-8)*P) (16*P-2) F ++ p7SealRightEnd P
         MacroAt (n+201093298) (peelFrame p q (peelLeft [(.Z,1),(.W,1),(.O,1)] (geoArgs s U)) right)) :
    let P := 4^(U.length+1)
    MacroAt (n+(1152*4^(U.length+11)+6*(U.length+10)+50098398))
      ⟨.mBR,passWidthStack
        ((p7SealRightEndSpent P).reverse++geoWidths (2*s-4) (F.reverse++a::b::U))
        passBase,[(.O,0)]⟩ := by
  let P := 4^(U.length+1)
  let p := s*4^(U.length+1)+a-1
  let q := s*4^U.length+b-1
  let x := (4*s-8)*P
  let R := p7SealFeedPrefix x (16*P-2) F ++ p7SealRightEnd P
  change MacroAt (n+201093298) (peelFrame p q (peelLeft [(.Z,1),(.W,1),(.O,1)] (geoArgs s U)) R) at h
  have HP : 1≤P := Nat.one_le_pow _ _ (by decide)
  have HL : (geoArgs s U).length=U.length := geoArgs_length _ _
  have B0 := p7SealRightFullCertificate P x F HF HP
  have D0 : peelCharge 62 U.length=16*P-2 := by
    rw [peelCharge_formula]
    change 64*4^U.length-2=16*(4^U.length*4)-2
    have H : 64*4^U.length=16*(4^U.length*4) := by
      rw [←show (16:Nat)*4=64 by decide]
      ac_rfl
    rw [H]
  have D : peelCharge 62 (geoArgs s U).length=16*P-2 := by rw [HL,D0]
  obtain ⟨j,u,J,Ju,E⟩ := p7InheritedDebitsLow s g l p q V (geoArgs s U) Hs
    (by rw [←HV,p7GeoCarryShapeLow s a b U Hs])
  rw [←HV] at E
  have L : R.length=12 := by
    have H1 : ∀ (a j : Nat) (F : List Nat), (p7SealFeedPrefix a j F).length=F.length := by
      intro a j F
      induction F generalizing a j with
      | nil => rfl
      | cons f F ih => simp only [p7SealFeedPrefix,List.length_cons,ih]
    simp only [R,List.length_append,H1,HF,p7SealRightEnd,List.length_cons,List.length_nil,Nat.zero_add]
  cases RE : R with
  | nil =>
    rw [RE,List.length_nil] at L
    exact (Nat.noConfusion L : False).elim
  | cons c S =>
    have Ls : S.length=11 := by rw [RE,List.length_cons] at L; omega
    obtain ⟨C,W⟩ : ClockBudget (16*P-2) R ∧
        clockSweep (16*P-2) R=p7SealFeedPrefix x 0 F++p7SealRightEndSpent P := B0
    rw [RE] at h C W
    have H := bP7DeepPeelEntryExactClock p q j u c (geoArgs s U) S Ls
       (p7CarryInsertBudgetLow s a b U Hs) (by rwa [D]) J Ju h
    rw [HL,D0,W] at H
    change MacroAt _ ⟨.mBR,passWidthStack ((p7SealRightEndSpent P).reverse++
       geoWidths (2*s-4) (F.reverse++a::b::U)) passBase,[(.O,0)]⟩
    rw [List.reverse_cons,List.reverse_append,List.reverse_append] at H
    simp only [List.append_assoc,List.cons_append,List.nil_append] at E H
    rw [E,p7ZeroFeed,p6GeoFeedReverse] at H
    have X : 2*x=(2*s-4)*4^(a::b::U).length := by
      simp only [x,P,List.length_cons,Nat.pow_succ]
      have N : 2*(4*s-8)=4*(2*s-4) := by omega
      rw [←Nat.mul_assoc,N]
      ac_rfl
    rw [p6GeoWidthsAppend,←X]
    simpa only [List.append_assoc] using H

private theorem p7FrontWordIdentityLow (s P K w : Nat) (Hs : 2≤s) (HP : 1≤P) (HK : 1≤K) :
    8*s*P*K+2*w+1-2*K = 2*((4*s-8)*P*K+w)+1+(16*P-2)*K := by
  have B := Nat.mul_le_mul_right (P*K) Hs
  have C := Nat.mul_le_mul_right K HP
  simp only [Nat.sub_mul,Nat.mul_assoc,Nat.one_mul] at *
  omega

theorem bP7FixedOpeningNormalizedLow {n : Nat} (s x0 x1 x2 x3 x4 x5 x6 a b : Nat) (U : List Nat)
    (Hs : 2≤s) (HU : U≠[])
    (h : let P := 4^(U.length+1)
         let N := 1048576*P
         MacroAt n ⟨.mBR,passWidthStack
           ([256*N-185439,231937,32*N-34803,10*N-317,N/2-25]++
             geoWidths (2*s) (x0::x1::x2::x3::x4::x5::x6::a::b::U))
           passBase,[(.O,0)]⟩) :
    let P := 4^(U.length+1)
    let p := s*P+a-1
    let q := s*4^U.length+b-1
    let right := p7SealFeedPrefix ((4*s-8)*P) (16*P-2) [x6,x5,x4,x3,x2,x1,x0] ++ p7SealRightEnd P
    MacroAt (n+201093298) (peelFrame p q (peelLeft [(.Z,1),(.W,1),(.O,1)] (geoArgs s U)) right) := by
  have LL : 1≤U.length := by cases U <;> simp_all
  let P := 4^(U.length+1)
  let N := 1048576*P
  let v := 262144*(P-1)
  let b8 := s*4^U.length+b
  let p := s*P+a-1
  let q := s*4^U.length+b-1
  let T := (.Z,1)::passWidthStack (geoWidths (2*s) U) passBase
  have HP : 1≤P := Nat.one_le_pow _ _ (by decide)
  have Nv : N=4*v+1048576 := p7OpenScale P HP
  have KN0 : 256*N-185439=1024*v+268250017 := by
    rw [Nv,Nat.mul_add,←Nat.mul_assoc,Nat.add_sub_assoc (by decide : 185439≤268435456)]
  have KN1 : 32*N-34803=128*v+33519629 := by
    rw [Nv,Nat.mul_add,←Nat.mul_assoc,Nat.add_sub_assoc (by decide : 34803≤33554432)]
  have KN2 : 10*N-317=40*v+10485443 := by
    rw [Nv,Nat.mul_add,←Nat.mul_assoc,Nat.add_sub_assoc (by decide : 317≤10485760)]
  have KN3 : N/2-25=2*v+524263 := by omega
  obtain ⟨b0,E0⟩ := p7GeoWordLow s x0 7 (x1::x2::x3::x4::x5::x6::a::b::U) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^7+1=524289 by decide] at E0
  obtain ⟨b1,E1⟩ := p7GeoWordLow s x1 6 (x2::x3::x4::x5::x6::a::b::U) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^6+1=131073 by decide] at E1
  obtain ⟨b2,E2⟩ := p7GeoWordLow s x2 5 (x3::x4::x5::x6::a::b::U) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^5+1=32769 by decide] at E2
  obtain ⟨b3,E3⟩ := p7GeoWordLow s x3 4 (x4::x5::x6::a::b::U) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^4+1=8193 by decide] at E3
  obtain ⟨b4,E4⟩ := p7GeoWordLow s x4 3 (x5::x6::a::b::U) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^3+1=2049 by decide] at E4
  obtain ⟨b5,E5⟩ := p7GeoWordLow s x5 2 (x6::a::b::U) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^2+1=513 by decide] at E5
  obtain ⟨b6,E6⟩ := p7GeoWordLow s x6 1 (a::b::U) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^1+1=129 by decide] at E6
  obtain ⟨b7,E7⟩ := p7GeoWordLow s a 0 (b::U) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^0+1=33 by decide] at E7
  have C : (2*s)*4^U.length+2*b+1=2*b8+1 := by
    dsimp [b8]
    rw [Nat.mul_assoc,Nat.mul_add]
  change MacroAt n ⟨.mBR,passWidthStack
           ([256*N-185439,231937,32*N-34803,10*N-317,N/2-25]++
             geoWidths (2*s) (x0::x1::x2::x3::x4::x5::x6::a::b::U))
           passBase,[(.O,0)]⟩ at h
  have F := bP7FixedOpening (n:=n) v b0 b1 b2 b3 b4 b5 b6 b7 b8 T (by
    simpa only [p7FixedOpeningWidths,geoWidths,passWidthStack,List.foldr_cons,List.foldr_nil,
      List.cons_append,List.nil_append,T,KN0,KN1,KN2,KN3,E0,E1,E2,E3,E4,E5,E6,E7,C] using h)
  change MacroAt (n+201093298) (p7FixedOpeningFrame v b0 b1 b2 b3 b4 b5 b6 b7 b8 T) at F
  have LT : T=peelLeft [(.Z,1),(.W,1),(.O,1)] (geoArgs s U) :=
    geoWidths_peelLeft s U passBase (by omega)
  have LA : 2*b7+31=2*p+1 := by
    have B := Nat.mul_le_mul_right P Hs
    change (2*s)*P+2*a+1=2*b7+33 at E7
    rw [Nat.mul_assoc] at E7
    dsimp only [p]
    omega
  have LB : 2*b8+0=2*q+2 := by
    have B := Nat.mul_le_mul_right ((4:Nat)^U.length) Hs
    have K : 1≤(4:Nat)^U.length := Nat.one_le_pow _ _ (by decide)
    dsimp [b8,q]
    omega
  have RR : [2*b6+127,2*b5+505,2*b4+2017,2*b3+8065,2*b2+32257,2*b1+129025,
      2*b0+516097,2*v+491495,40*v+10354371,128*v+32995343,1024*v+265457055,11171849] =
      p7SealFeedPrefix ((4*s-8)*P) (16*P-2) [x6,x5,x4,x3,x2,x1,x0] ++ p7SealRightEnd P := by
    have R0 : 2*b0+516097=2*((4096*((4*s-8)*P))+x0)+1+4096*(16*P-2) := by
      have W : 4^(x1::x2::x3::x4::x5::x6::a::b::U).length=4*P*4096 := by
        have L : (x1::x2::x3::x4::x5::x6::a::b::U).length=U.length+2+6 := by simp only [List.length_cons,Nat.add_assoc,Nat.reduceAdd]
        rw [L,p7GeomExponent P 6 U.length rfl,show (4:Nat)^6=4096 by decide]
      have V : (2*s)*(4*P*4096)=8*s*P*4096 := by
        rw [←show (2:Nat)*4=8 by decide]; ac_rfl
      rw [W,V] at E0
      rw [show 2*b0+516097=2*b0+524289-2*4096 by omega,←E0,
        p7FrontWordIdentityLow s P 4096 x0 Hs HP (by decide)]
      simp only [Nat.mul_assoc, Nat.mul_one,Nat.one_mul] <;> ac_rfl
    have R1 : 2*b1+129025=2*((1024*((4*s-8)*P))+x1)+1+1024*(16*P-2) := by
      have W : 4^(x2::x3::x4::x5::x6::a::b::U).length=4*P*1024 := by
        have L : (x2::x3::x4::x5::x6::a::b::U).length=U.length+2+5 := by simp only [List.length_cons,Nat.add_assoc,Nat.reduceAdd]
        rw [L,p7GeomExponent P 5 U.length rfl,show (4:Nat)^5=1024 by decide]
      have V : (2*s)*(4*P*1024)=8*s*P*1024 := by
        rw [←show (2:Nat)*4=8 by decide]; ac_rfl
      rw [W,V] at E1
      rw [show 2*b1+129025=2*b1+131073-2*1024 by omega,←E1,
        p7FrontWordIdentityLow s P 1024 x1 Hs HP (by decide)]
      simp only [Nat.mul_assoc, Nat.mul_one,Nat.one_mul] <;> ac_rfl
    have R2 : 2*b2+32257=2*((256*((4*s-8)*P))+x2)+1+256*(16*P-2) := by
      have W : 4^(x3::x4::x5::x6::a::b::U).length=4*P*256 := by
        have L : (x3::x4::x5::x6::a::b::U).length=U.length+2+4 := by simp only [List.length_cons,Nat.add_assoc,Nat.reduceAdd]
        rw [L,p7GeomExponent P 4 U.length rfl,show (4:Nat)^4=256 by decide]
      have V : (2*s)*(4*P*256)=8*s*P*256 := by
        rw [←show (2:Nat)*4=8 by decide]; ac_rfl
      rw [W,V] at E2
      rw [show 2*b2+32257=2*b2+32769-2*256 by omega,←E2,
        p7FrontWordIdentityLow s P 256 x2 Hs HP (by decide)]
      simp only [Nat.mul_assoc, Nat.mul_one,Nat.one_mul] <;> ac_rfl
    have R3 : 2*b3+8065=2*((64*((4*s-8)*P))+x3)+1+64*(16*P-2) := by
      have W : 4^(x4::x5::x6::a::b::U).length=4*P*64 := by
        have L : (x4::x5::x6::a::b::U).length=U.length+2+3 := by simp only [List.length_cons,Nat.add_assoc,Nat.reduceAdd]
        rw [L,p7GeomExponent P 3 U.length rfl,show (4:Nat)^3=64 by decide]
      have V : (2*s)*(4*P*64)=8*s*P*64 := by
        rw [←show (2:Nat)*4=8 by decide]; ac_rfl
      rw [W,V] at E3
      rw [show 2*b3+8065=2*b3+8193-2*64 by omega,←E3,
        p7FrontWordIdentityLow s P 64 x3 Hs HP (by decide)]
      simp only [Nat.mul_assoc, Nat.mul_one,Nat.one_mul] <;> ac_rfl
    have R4 : 2*b4+2017=2*((16*((4*s-8)*P))+x4)+1+16*(16*P-2) := by
      have W : 4^(x5::x6::a::b::U).length=4*P*16 := by
        have L : (x5::x6::a::b::U).length=U.length+2+2 := by simp only [List.length_cons,Nat.add_assoc,Nat.reduceAdd]
        rw [L,p7GeomExponent P 2 U.length rfl,show (4:Nat)^2=16 by decide]
      have V : (2*s)*(4*P*16)=8*s*P*16 := by
        rw [←show (2:Nat)*4=8 by decide]; ac_rfl
      rw [W,V] at E4
      rw [show 2*b4+2017=2*b4+2049-2*16 by omega,←E4,
        p7FrontWordIdentityLow s P 16 x4 Hs HP (by decide)]
      simp only [Nat.mul_assoc, Nat.mul_one,Nat.one_mul] <;> ac_rfl
    have R5 : 2*b5+505=2*((4*((4*s-8)*P))+x5)+1+4*(16*P-2) := by
      have W : 4^(x6::a::b::U).length=4*P*4 := by
        have L : (x6::a::b::U).length=U.length+2+1 := by simp only [List.length_cons,Nat.add_assoc,Nat.reduceAdd]
        rw [L,p7GeomExponent P 1 U.length rfl,show (4:Nat)^1=4 by decide]
      have V : (2*s)*(4*P*4)=8*s*P*4 := by
        rw [←show (2:Nat)*4=8 by decide]; ac_rfl
      rw [W,V] at E5
      rw [show 2*b5+505=2*b5+513-2*4 by omega,←E5,
        p7FrontWordIdentityLow s P 4 x5 Hs HP (by decide)]
      simp only [Nat.mul_assoc, Nat.mul_one,Nat.one_mul] <;> ac_rfl
    have R6 : 2*b6+127=2*(((4*s-8)*P)+x6)+1+(16*P-2) := by
      have W : 4^(a::b::U).length=4*P*1 := by
        have L : (a::b::U).length=U.length+2+0 := by simp only [List.length_cons,Nat.add_assoc,Nat.reduceAdd]
        rw [L,p7GeomExponent P 0 U.length rfl,show (4:Nat)^0=1 by decide]
      have V : (2*s)*(4*P*1)=8*s*P*1 := by
        rw [←show (2:Nat)*4=8 by decide]; ac_rfl
      rw [W,V] at E6
      rw [show 2*b6+127=2*b6+129-2*1 by omega,←E6,
        p7FrontWordIdentityLow s P 1 x6 Hs HP (by decide)]
      simp only [Nat.mul_assoc, Nat.mul_one,Nat.one_mul] <;> ac_rfl
    have V0 : 2*v+491495=524288*P-32793 := by
      have Hn := p7OpenScale P HP
      dsimp only [v]
      omega
    have V1 : 40*v+10354371=10485760*P-131389 := by dsimp only [v]; omega
    have V2 : 128*v+32995343=33554432*P-559089 := by dsimp only [v]; omega
    have V3 : 1024*v+265457055=268435456*P-2978401 := by dsimp only [v]; omega
    simp only [p7SealFeedPrefix,p7SealRightEnd,List.cons_append,List.nil_append,
      ←Nat.mul_assoc,Nat.reduceMul,R6,R5,R4,R3,R2,R1,R0,V0,V1,V2,V3]
  change MacroAt (n+201093298) (peelFrame p q (peelLeft [(.Z,1),(.W,1),(.O,1)] (geoArgs s U))
    (p7SealFeedPrefix ((4*s-8)*P) (16*P-2) [x6,x5,x4,x3,x2,x1,x0] ++ p7SealRightEnd P))
  rw [←RR]
  simpa only [p7FixedOpeningFrame,LA,LB,LT,peelFrame,corePack] using F

theorem bP7DeepResetLow {n : Nat} (s x0 x1 x2 x3 x4 x5 x6 a b : Nat) (U : List Nat)
    (Hs : 2≤s) (HU : U≠[])
    (h : let P := 4^(U.length+1)
         let N := 1048576*P
         MacroAt n ⟨.mBR,passWidthStack
           ([256*N-185439,231937,32*N-34803,10*N-317,N/2-25]++
             geoWidths (2*s) (x0::x1::x2::x3::x4::x5::x6::a::b::U))
           passBase,[(.O,0)]⟩) :
    let P := 4^(U.length+1)
    MacroAt (n+(1152*4^(U.length+11)+6*(U.length+10)+50098398))
      ⟨.mBR,passWidthStack
        ((p7SealRightEndSpent P).reverse++geoWidths (2*s-4) (x0::x1::x2::x3::x4::x5::x6::a::b::U))
        passBase,[(.O,0)]⟩ := by
  obtain ⟨V,g,l,HV⟩ := p7LastTwoExists a b U
  have H := bP7FixedOpeningNormalizedLow s x0 x1 x2 x3 x4 x5 x6 a b U Hs HU h
  have T := bP7CloseDeepNormalizedLow s a b g l U V [x6,x5,x4,x3,x2,x1,x0] Hs rfl HV H
  exact T

#print axioms bP7DeepResetLow
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem dFourClosedPasses14Low {n : Nat} (f x y z u t : Nat) (xs : List Nat)
    (hf : 12≤f) (hd : 4≤arcPow xs)
    (h : MacroAt n ⟨.mEL,(.O,2)::
      (.W,256*arcPow (t::xs)+2*(f*4^(y::z::u::t::xs).length+x))::(.Z,1)::
      passWidthStack (geoWidths (4+2*f) (y::z::u::t::xs)) passBase,
      [(.W,1),(.O,1),(.W,8192*arcPow (t::xs)-27),(.O,1),(.W,97),(.O,1),
        (.W,65536*arcPow (t::xs)-31),(.O,1),(.W,129)]⟩) :
    MacroAt (n+(1800*(16384*arcPow xs)+24*xs.length+299626))
      ⟨.mBR,passWidthStack
        ((1048576*arcPow xs+1)::15465::(131072*arcPow xs-3865)::(196608*arcPow xs-319)::
          (16384*arcPow xs-25)::geoWidths (2*f-12) ((x+1)::y::z::u::t::xs))
        passBase,[(.O,0)]⟩ := by
  let P := arcPow xs
  have K : arcPow (t::xs)=4*P := by
    change 4^(xs.length+1)=4*4^xs.length
    rw [Nat.pow_succ,Nat.mul_comm]
  have H := dFourClosedPasses12 f x y z u t xs (by omega) h
  have S2 : 2*f-4=2*(f-2) := by omega
  rw [K,S2,
    show 65536*(4*P)=262144*P by rw [←Nat.mul_assoc],
    show 57344*(4*P)=229376*P by rw [←Nat.mul_assoc],
    show 6144*(4*P)=24576*P by rw [←Nat.mul_assoc]] at H
  have H3 := dFourClosedPass3GeoLow (f-2) (x+1) y z u t xs (by omega) hd H
  have S3 : 2*(f-2)-4=2*(f-4) := by omega
  rw [S3] at H3
  have H4 := dFourClosedPass4Geo (f-4) (x+1) y z u t xs (by omega) H3
  have S4 : 2*(f-4)-4=2*f-12 := by omega
  have T : n+(1474560*(4*P)+12*(t::xs).length+21040)+
      (288*(16384*P)+6*xs.length+278460)+(1152*(16384*P)+6*xs.length+114)
      = n+(1800*(16384*P)+24*xs.length+299626) := by
    rw [←Nat.mul_assoc 1474560,←Nat.mul_assoc 288,←Nat.mul_assoc 1152,←Nat.mul_assoc 1800]
    simp only [List.length_cons]
    omega
  rw [T,S4] at H4
  exact H4

#print axioms dFourClosedPasses14Low

theorem dFourClosedPasses15Low {n : Nat} (f x y z u v t : Nat) (xs : List Nat)
    (hf : 12≤f) (hd : 4≤arcPow xs)
    (h : MacroAt n ⟨.mEL,(.O,2)::
      (.W,256*arcPow (v::t::xs)+2*(f*4^(y::z::u::v::t::xs).length+x))::(.Z,1)::
      passWidthStack (geoWidths (4+2*f) (y::z::u::v::t::xs)) passBase,
      [(.W,1),(.O,1),(.W,8192*arcPow (v::t::xs)-27),(.O,1),(.W,97),(.O,1),
        (.W,65536*arcPow (v::t::xs)-31),(.O,1),(.W,129)]⟩) :
    MacroAt (n+(2952*(65536*arcPow xs)+30*xs.length+3640138))
      ⟨.mBR,passWidthStack
        ((4194304*arcPow xs+185577)::(3145728*arcPow xs-46393)::(262144*arcPow xs-3863)::
          (720896*arcPow xs-319)::(49152*arcPow xs-25)::geoWidths (2*f-16) ((x+1)::y::z::u::v::t::xs))
        passBase,[(.O,0)]⟩ := by
  let P := arcPow xs
  have K : arcPow (t::xs)=4*P := by
    change 4^(xs.length+1)=4*4^xs.length
    rw [Nat.pow_succ,Nat.mul_comm]
  have H := dFourClosedPasses14Low f x y z u v (t::xs) (by omega) (by omega) h
  have S4 : 2*f-12=2*(f-6) := by omega
  rw [K,S4,
    show 1048576*(4*P)=4194304*P by rw [←Nat.mul_assoc],
    show 131072*(4*P)=524288*P by rw [←Nat.mul_assoc],
    show 196608*(4*P)=786432*P by rw [←Nat.mul_assoc],
    show 16384*(4*P)=65536*P by rw [←Nat.mul_assoc]] at H
  have H5 := dFourClosedPass5GeoLow (f-6) (x+1) y z u v t xs (by omega) hd H
  have S5 : 2*(f-6)-4=2*f-16 := by omega
  have T : n+(1800*(65536*arcPow xs)+24*(t::xs).length+299626)+
      (1152*(65536*arcPow xs)+6*xs.length+3340488)
      = n+(2952*(65536*arcPow xs)+30*xs.length+3640138) := by
    rw [←Nat.mul_assoc 1800,←Nat.mul_assoc 1152,←Nat.mul_assoc 2952]
    simp only [List.length_cons]
    omega
  rw [T,S5] at H5
  exact H5

#print axioms dFourClosedPasses15Low

theorem dFourClosedPasses16Low {n : Nat} (f x y z u v t : Nat) (xs : List Nat)
    (hf : 12≤f) (hd : 4≤arcPow xs)
    (HS : ∀ (V : List Nat) (g l : Nat), z::u::v::t::xs=V.reverse++[g,l] →
      P6PrefixBudget 88 (p6GeoFeedPrefix (16*(f-8)-24) V) ∧ 44≤4*(f-8)+g)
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
  have H := dFourClosedPasses15Low f x y z u v t xs hf hd h
  have H0 : MacroAt (n+(2952*(65536*P)+30*xs.length+3640138))
    ⟨.mBR,passWidthStack
      ((262144*arcPow U+185577)::(196608*arcPow U-46393)::(16384*arcPow U-3863)::
        (45056*arcPow U-319)::(3072*arcPow U-25)::geoWidths (2*F) (((x+1)::y::U.reverse)++[g,l]))
      passBase,[(.O,0)]⟩ := by
    rw [G,←Nat.mul_assoc 262144,←Nat.mul_assoc 196608,←Nat.mul_assoc 16384,←Nat.mul_assoc 45056,←Nat.mul_assoc 3072,
      show 2*F=2*f-16 by dsimp [F]; omega]
    simpa only [List.cons_append,←E] using H
  have N := dFourClosedPass6ExactLow F (x+1) y g l U (by dsimp [F]; omega) NU (HS U g l E).1 (HS U g l E).2 H0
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

#print axioms dFourClosedPasses16Low

theorem dFourClosedPasses17DeepLow {n : Nat} (f x y z u v t a b c : Nat) (U : List Nat)
    (hf : 12≤f) (hd : 1≤U.length)
    (HS : ∀ (V : List Nat) (g l : Nat), z::u::v::t::a::b::c::U=V.reverse++[g,l] →
      P6PrefixBudget 88 (p6GeoFeedPrefix (16*(f-8)-24) V) ∧ 44≤4*(f-8)+g)
    (h : MacroAt n ⟨.mEL,(.O,2)::
      (.W,256*arcPow (v::t::a::b::c::U)+2*(f*4^(y::z::u::v::t::a::b::c::U).length+x))::(.Z,1)::
      passWidthStack (geoWidths (4+2*f) (y::z::u::v::t::a::b::c::U)) passBase,
      [(.W,1),(.O,1),(.W,8192*arcPow (v::t::a::b::c::U)-27),(.O,1),(.W,97),(.O,1),
        (.W,65536*arcPow (v::t::a::b::c::U)-31),(.O,1),(.W,129)]⟩) :
    let P := 4^(U.length+1)
    let N := 1048576*P
    MacroAt (n+(8712*N+42*U.length+50400904)) ⟨.mBR,passWidthStack
      ((p7SealRightEndSpent P).reverse++geoWidths (2*f-24) ((x+1)::y::z::u::v::t::a::b::c::U))
      passBase,[(.O,0)]⟩ := by
  let W := a::b::c::U
  let P := 4^(U.length+1)
  let N := 1048576*P
  have WL : W.length=U.length+3 := by simp only [W,List.length_cons,Nat.add_assoc,Nat.reduceAdd]
  have NS : 65536*arcPow W=N := by
    change 65536*4^W.length=1048576*4^(U.length+1)
    rw [WL,show U.length+3=U.length+1+2 by omega,Nat.pow_add,show (4:Nat)^2=16 by decide]
    rw [←Nat.mul_assoc,Nat.mul_right_comm]
  have HW : 4≤arcPow W := by
    change 4≤4^W.length
    exact Nat.pow_le_pow_right (by decide : 0<4) (by omega : 1≤W.length)
  have K := dFourClosedPasses16Low f x y z u v t W hf HW HS h
  have C0 : 16777216*arcPow W=256*N := by rw [←NS,←Nat.mul_assoc]
  have C1 : 2097152*arcPow W=32*N := by rw [←NS,←Nat.mul_assoc]
  have C2 : 655360*arcPow W=10*N := by rw [←NS,←Nat.mul_assoc]
  have C3 : 32768*arcPow W=N/2 := by
    rw [←NS,show 65536*arcPow W=2*(32768*arcPow W) by rw [←Nat.mul_assoc]]
    omega
  have S : 2*(f-10)=2*f-20 := by omega
  rw [NS,WL,C0,C1,C2,C3,←S] at K
  have H := bP7DeepResetLow (f-10) (x+1) y z u v t a b c U (by omega) (by intro Z; simp [Z] at hd) K
  change MacroAt (n+(7560*N+36*(U.length+3)+302338)+(1152*4^(U.length+11)+6*(U.length+10)+50098398))
    ⟨.mBR,passWidthStack ((p7SealRightEndSpent P).reverse++
      geoWidths (2*(f-10)-4) ((x+1)::y::z::u::v::t::a::b::c::U)) passBase,[(.O,0)]⟩ at H
  have PN : 4^(U.length+11)=N := by
    change 4^(U.length+11)=1048576*4^(U.length+1)
    rw [show U.length+11=U.length+1+10 by omega,Nat.pow_add,show (4:Nat)^10=1048576 by decide]
    exact Nat.mul_comm _ _
  rw [PN,show 2*(f-10)-4=2*f-24 by omega] at H
  have E : n+(7560*N+36*(U.length+3)+302338)+(1152*N+6*(U.length+10)+50098398)=
      n+(8712*N+42*U.length+50400904) := by omega
  rw [E] at H
  exact H

#print axioms dFourClosedPasses17DeepLow

end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
/-- Each inherited slack is measured in reverse positional order;
the initial seal and all triad charges together require 88. -/
def dTwoP6SlackFrom (a : Nat) : List Nat → Prop
  | [] => True
  | w::R => a≤w ∧ dTwoP6SlackFrom (4*a) R

theorem dTwoP6LowBudget (a b : Nat) (R : List Nat) (H : dTwoP6SlackFrom b R) :
    P6PrefixBudget (2*(a+b)) (p6GeoFeedPrefix a R) := by
  induction R generalizing a b with
  | nil => trivial
  | cons w R ih =>
    obtain ⟨H,T⟩ := H
    change (2*(a+w)+1)%2=1 ∧ 2*(a+b)+1≤2*(a+w)+1 ∧
      P6PrefixBudget (4*(2*(a+b))) (p6GeoFeedPrefix (4*a) R)
    exact ⟨by omega,by omega,by simpa only [show 4*(2*(a+b))=2*(4*a+4*b) by omega] using ih (4*a) (4*b) T⟩

theorem dTwoLaterMarkD4Slack (j m : Nat) (O : m%2=0)
    (H : 3*m+76250530=136*4^(j+14)) :
    ∃ x : Nat, m-1=44*4^(j+14)+2*x+1 ∧ 4*4^(j+12)≤x := by
  have P : 4^(j+14)=(4:Nat)^(j+12)*16 := by
    rw [show j+14=j+12+2 by omega,Nat.pow_add,show (4:Nat)^2=16 by decide]
  have F : (4:Nat)^12≤4^(j+12) :=
    Nat.pow_le_pow_right (by decide : 0<4) (by omega)
  rw [P] at H ⊢
  change 16777216≤(4:Nat)^(j+12) at F
  refine ⟨(m-44*(4^(j+12)*16)-2)/2,by omega,by omega⟩

/-- The real thin rail fits a slope-44 incoming tape, insufficient
for the old slope-76 whole-return theorem. Certify the same first
arc and seven D4 sweeps with only the local sixth-sweep guards. -/
theorem dTwoThroughResetSevenLow {n : Nat}
    (x y z u v t a b c : Nat) (U : List Nat) (hd : 1≤U.length)
    (HS : ∀ (V : List Nat) (g l : Nat), z::u::v::t::a::b::c::U=V.reverse++[g,l] →
      dTwoP6SlackFrom 4 V ∧ 28≤g)
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::u::v::t::a::b::c::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    let Q := 4^(U.length+6)
    let N := 1024*Q
    let P := 4^(U.length+1)
    MacroAt (n+(9162*N+66*(U.length+10)+50404922))
      ⟨.mBR,passWidthStack
        ((p7SealRightEndSpent P).reverse++geoWidths 0
          ((256*Q+x+1)::y::z::u::v::t::a::b::c::U))
        passBase,[(.O,0)]⟩ := by
  let Q : Nat := 4^(U.length+6)
  let N := 1024*Q
  let T := u::v::t::a::b::c::U
  let zs := dTwoSlackShift 14 T
  let zz := z+14*4^T.length
  let yy := y+14*4^(z::T).length
  let hx := 480*Q+x-1
  have HQ : 0<Q := Nat.pow_pos (by decide)
  have TZ : yy::zz::zs=dTwoSlackShift 14 (y::z::T) := by rfl
  have PL : (zz::zs).length=U.length+7 := by
    simp only [zs,dTwoSlackShift_length,T,List.length_cons]
    done
  have P : arcPow (zz::zs)=4*Q := by
    unfold arcPow
    rw [PL,show U.length+7=U.length+6+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have P' : 4*arcPow (v::t::a::b::c::U)=Q := by
    unfold arcPow
    simp only [List.length_cons]
    change 4*4^(U.length+1+1+1+1+1)=4^(U.length+6)
    rw [Nat.pow_succ _ (U.length+1+1+1+1+1),Nat.mul_comm]
  have P'' : 4^(y::z::T).length=16*Q := by
    simp only [T,List.length_cons]
    rw [show U.length+1+1+1+1+1+1+1+1=U.length+6+2 by omega,
      Nat.pow_add,show (4:Nat)^2=16 by decide,Nat.mul_comm]
  have first := dTwoToDFourGeometric (n:=n) hx yy zz zs (by
    rw [P,TZ,dTwoSlackShift_geo,show 16+2*14=44 by decide]
    rw [show 64*(4*Q)+2*hx=1216*Q+2*x-2 by dsimp [hx]; omega]
    rw [show 256*(4*Q)=N by dsimp [N]; omega]
    exact H)
  rw [P,PL,TZ,dTwoSlackShift_geo,show 0+2*14=28 by decide] at first
  have K := dFourClosedPasses17DeepLow 12 (256*Q+x) y z u v t a b c U
      (by decide) hd (by
        intro V g l F
        obtain ⟨SV,SG⟩ := HS V g l F
        exact ⟨dTwoP6LowBudget 40 4 V SV,by omega⟩) (by
        change MacroAt _ ⟨.mEL,(.O,2)::(.W,256*arcPow (v::t::a::b::c::U)+
          2*(12*4^(y::z::T).length+(256*Q+x)))::(.Z,1)::
          passWidthStack (geoWidths 28 (y::z::T)) passBase,
          [(.W,1),(.O,1),(.W,8192*arcPow (v::t::a::b::c::U)-27),(.O,1),(.W,97),(.O,1),
            (.W,65536*arcPow (v::t::a::b::c::U)-31),(.O,1),(.W,129)]⟩
        rw [P'',
          show 256*arcPow (v::t::a::b::c::U)+2*(12*(16*Q)+(256*Q+x))=2*hx+2 by
            dsimp [hx]; omega,
          show 8192*arcPow (v::t::a::b::c::U)=512*(4*Q) by omega,
          show 65536*arcPow (v::t::a::b::c::U)=4096*(4*Q) by omega]
        exact first)
  have HN : 1048576*4^(U.length+1)=N := by
    change 1048576*4^(U.length+1)=1024*4^(U.length+6)
    rw [show (4:Nat)^(U.length+6)=4^(U.length+1)*1024 by
      rw [show U.length+6=U.length+1+5 by omega,Nat.pow_add]]
    rw [←show (1024:Nat)*1024=1048576 by decide]
    ac_rfl
  change MacroAt (n+(115200*(4*Q)+24*(U.length+7)+4510)+
      (8712*(1048576*4^(U.length+1))+42*U.length+50400904)) _ at K
  rw [HN,show n+(115200*(4*Q)+24*(U.length+7)+4510)+
      (8712*N+42*U.length+50400904)=n+(9162*N+66*(U.length+10)+50404922) by
        dsimp only [N]; omega] at K
  exact K

#print axioms dTwoP6LowBudget
#print axioms dTwoLaterMarkD4Slack
#print axioms dTwoThroughResetSevenLow
end
