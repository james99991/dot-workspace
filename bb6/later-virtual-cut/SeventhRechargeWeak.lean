import H452LateBase
namespace BB6.H452
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
private theorem p6PowLinear (k : Nat) : k+1≤4^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega


private theorem p6GeoArgsAppend (f : Nat) (A B : List Nat) :
    geoArgs f (A++B)=geoArgs (f*4^B.length) A ++ geoArgs f B := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [List.cons_append,geoArgs,List.length_append,ih,Nat.pow_add]
    rw [←Nat.mul_assoc,Nat.mul_right_comm]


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


private theorem p6GeoFeedAppend (a : Nat) (U V : List Nat) :
    p6GeoFeedPrefix a (U++V)=p6GeoFeedPrefix a U++p6GeoFeedPrefix (a*4^U.length) V := by
  induction U generalizing a with
  | nil => simp [p6GeoFeedPrefix]
  | cons c U ih =>
    simp only [List.cons_append,p6GeoFeedPrefix,List.length_cons,Nat.pow_succ,ih]
    have K : 4*a*4^U.length=a*(4^U.length*4) := by ac_rfl
    rw [K]


private theorem p6HalfNormalize (u d t : Nat) (H : d≤u) (E : 2*d=t+3) :
    2*(u-d)+3=2*u-t := by omega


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


private theorem p7GeoPeelSplit (P f x g l : Nat) (U : List Nat) :
    p7GeoPeel P f x g l U =
      ((4608*P-160)::(128*P-14)::geoArgs (16*f) (x::U.reverse)) ++
        [4*f-1+g,f-1+l] := by
  unfold p7GeoPeel
  rw [p6GeoArgsAppend]
  simp only [List.length_cons,List.length_nil,show (0+1+1:Nat)=2 by decide,
    show (4:Nat)^2=16 by decide,Nat.mul_comm f 16,List.cons_append]
  simp only [geoArgs,List.length_cons,List.length_nil,Nat.pow_zero,Nat.mul_one,Nat.zero_add,
    show (4:Nat)^(0+1)=4 by decide,Nat.mul_comm f 4]


private theorem p7GeoPow (U : List Nat) :
    ∀ f x g l, arcPow (p7GeoPeel (arcPow U) f x g l U)=1024*arcPow U := by
  intro f x g l
  change 4^(p7GeoPeel (arcPow U) f x g l U).length=_
  have L : (p7GeoPeel (arcPow U) f x g l U).length=U.length+5 := by
    simp [p7GeoPeel,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  rw [L,Nat.pow_add,show (4:Nat)^5=1024 by decide,Nat.mul_comm]
  rfl


private theorem p7GeoOuterPacket (P : Nat) (HP : 16≤P) :
    debitPrefix (192*P-2)
      [2*(128*P-14)+1,2*(4608*P-160)+1,2*(14336*P-17402)+1,2*(122880*P-440626)+1] ++
    clockSweep (48*(1024*P)-2) [2*(32768*P+1391619)+1,9] =
      [64*P-25,8448*P-317,25600*P-34801,233472*P-881249,16384*P+2783241,196608*P+1] := by
  simp only [debitPrefix,clockSweep,List.append_nil,List.cons_append,List.nil_append,List.cons.injEq,and_true]
  repeat' constructor <;> omega


theorem p7GeoSeedRightWeak (f x g l : Nat) (U : List Nat) (HP : 16≤arcPow U) (HF : 6≤f) :
    let P := arcPow U
    let V := p7GeoPeel P f x g l U
    let a := 32768*P+1391619
    let p := 122880*P-440626
    let q := 14336*P-17402
    peelEnd p q V=(4*f-1+g,f-1+l) ∧
      (debitPrefix 46 (peelDonors p q V).reverse ++ clockSweep (48*arcPow V-2) [2*a+1,9]) =
        p6GeoFeedPrefix (16*f-24) U ++ p7GeoSurvivors P (16*f-24) x := by
  let P := arcPow U
  let V := p7GeoPeel P f x g l U
  let a := 32768*P+1391619
  let p := 122880*P-440626
  let q := 14336*P-17402
  obtain ⟨E,D⟩ := p6GeoPeelLast p q (4*f-1+g) (f-1+l)
    ((4608*P-160)::(128*P-14)::geoArgs (16*f) (x::U.reverse))
  rw [←p7GeoPeelSplit] at E D
  refine ⟨E,?_⟩
  rw [D,p7GeoPow]
  have R : ((p::q::(4608*P-160)::(128*P-14)::geoArgs (16*f) (x::U.reverse)).map (fun w => 2*w+1)).reverse =
      (p6GeoUp (16*f) (U++[x])).map (fun w => 2*w+1) ++
      [2*(128*P-14)+1,2*(4608*P-160)+1,2*q+1,2*p+1] := by
    rw [←List.map_reverse]
    simp only [List.reverse_cons,List.append_assoc,List.map_append,List.map_cons,List.map_nil]
    have S := p6GeoUpReverse (16*f) (U++[x])
    rw [List.reverse_append] at S
    exact congrArg (fun L => L.map (fun v => 2*v+1) ++
      [2*(128*P-14)+1,2*(4608*P-160)+1,2*q+1,2*p+1]) S
  rw [R]
  have J := p6GeoDebit (16*f) 24 (U++[x])
    [2*(128*P-14)+1,2*(4608*P-160)+1,2*q+1,2*p+1] (by omega) (by decide)
  rw [show 2*24-2=46 by decide,List.length_append,show [x].length=1 by rfl,Nat.pow_add,
    show (4:Nat)^1=4 by decide] at J
  have K : 2*(24*(4^U.length*4))=192*P := by
    change 2*(24*(P*4))=_
    rw [Nat.mul_comm P 4,←Nat.mul_assoc,←Nat.mul_assoc]
  rw [K] at J
  rw [J,p6GeoFeedAppend,List.append_assoc,p7GeoOuterPacket P HP]
  simp only [p7GeoSurvivors,p6GeoFeedPrefix,List.cons_append,List.nil_append]
  rw [List.append_assoc]
  rfl


private theorem p7GeoInsertBudgetWeak (f x g l : Nat) (U : List Nat)
    (HP : 16≤arcPow U) (HF : 6≤f) :
    let P := arcPow U
    P6InsertBudget (122880*P-440626) (14336*P-17402) (p7GeoPeel P f x g l U) := by
  let P := arcPow U
  let L := geoArgs f ((x::U.reverse)++[g,l])
  obtain ⟨a,b,R,E⟩ : ∃ a b R, L=a::b::R := by
    cases U with
    | nil => exact ⟨_,_,_,rfl⟩
    | cons h U =>
      have Q : ∃ i I, (h::U).reverse++[g,l]=i::I := by
        cases C : (h::U).reverse++[g,l] with
        | nil =>
          have G := (List.append_eq_nil_iff.mp C).2
          simp at G
        | cons i I => exact ⟨i,I,rfl⟩
      obtain ⟨i,I,F⟩ := Q
      have K : L=geoArgs f (x::i::I) := by dsimp [L]; simp only [List.cons_append,F]
      exact ⟨_,_,_,K⟩
  have Bl := geoArgs_budget f ((x::U.reverse)++[g,l]) (by omega)
  change peelArgsBudget L at Bl
  rw [E] at Bl
  have B := peelInsertImpliesP6 a b R (peelBudget_of_args a b R Bl)
  have L0 : L.length=U.length+3 := by
    simp [L,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  have LR : R.length=U.length+1 := by rw [E] at L0; simp only [List.length_cons] at L0; omega
  change P6InsertBudget _ _ ((4608*P-160)::(128*P-14)::L)
  rw [E]
  refine ⟨?_,?_,?_,?_,B⟩
  all_goals
    simp only [List.length_cons,LR,peelCharge_formula,Nat.pow_add,←Nat.mul_assoc]
    have F : 4^U.length=P := rfl
    simp only [F,←Nat.mul_assoc]
    omega


private theorem p7GeoClock (P k : Nat) (h : k+1≤P) (m : Nat) (hm : m=k+5) :
    (3456*(1024*P)+38-m)+7+(72*4^7*(P-1)-11*k)+
      (16128*(1024*P)+18*k+88025330)=20736*(1024*P)+6*k+86845722 := by
  rw [show 72*4^7=1179648 by decide,←Nat.mul_assoc 3456,←Nat.mul_assoc 16128,←Nat.mul_assoc 20736]
  omega


theorem bP7RestartGeoWeak {n : Nat} (f x g l s t : Nat) (A : List Nat)
    (HF : 6≤f)
    (HR : let P := arcPow (A++[s,t]); let N := 1024*P
      (122*N-767210)/6+N≤(16*f-32)*P+x+1433)
    (HM : (1024*arcPow (A++[s,t]))%6=4)
    (h : let U := A++[s,t]; let P := arcPow U
      MacroAt n ⟨.mBR,(.W,2*(32768*P+1391619)+3)::(.Z,1)::
        (.W,2*(122880*P-440626)+3)::(.Z,1)::(.W,2*(14336*P-17402)+3)::
        peelLeft [(.Z,1),(.W,1),(.O,1)] (p7GeoPeel P f x g l U),[(.O,0)]⟩) :
    let U := A++[s,t]
    let P := arcPow U
    let N := 1024*P
    let m := 16*f-32
    let p0 := m*P+x+1433-(122*N-767210)/6-N
    let b0 := 4*(m*4^A.length)+t-62
    let a0 := m*4^A.length+s-1
    let xs := (((p7AffineHeads m A).map (·-1)).reverse++[4*f+g-9,f-1+l-2]).map (·+1)
    MacroAt (n+(20736*N+6*U.length+86845722))
      ⟨.mBR,passWidthStack ([1152*N+4824759,2*p0+3,2*b0+125,2*a0+3]++
        xs.map (fun v => 2*v+1)) passBase,[(.O,0)]⟩ := by
  let U := A++[s,t]
  let P := arcPow U
  let N := 1024*P
  let m := 16*f-32
  let V := 256*P-4096
  let p0 := m*P+x+1433-(122*N-767210)/6-N
  let b0 := 4*(m*4^A.length)+t-62
  let a0 := m*4^A.length+s-1
  let j := 4*f+g-8
  let q0 := f-1+l-2
  let xs := (((p7AffineHeads m A).map (·-1)).reverse++[j-1,q0]).map (·+1)
  let a := 32768*P+1391619
  let p := 122880*P-440626
  let q := 14336*P-17402
  let ws := p7GeoPeel P f x g l U
  let D := p6GeoFeedPrefix (16*f-24) U
  let R := p7GeoSurvivors P (16*f-24) x
  have UL : U.length=A.length+2 := by simp [U]
  have HP : 16≤P := by
    change 16≤4^U.length
    rw [UL,Nat.pow_add,show 4^2=16 by decide]
    have Q : 1≤4^A.length := Nat.one_le_pow _ _ (by decide)
    exact Nat.le_trans (by decide : 16≤1*16) (Nat.mul_le_mul_right _ Q)
  have LA : D.length=U.length := p6GeoFeedPrefix_length _ _
  have LR : R.length=7 := rfl
  have LW : ws.length=U.length+5 := by simp [ws,p7GeoPeel,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  have LN : arcPow ws=N := p7GeoPow U f x g l
  obtain ⟨G,Y⟩ := p7GeoSeedRightWeak f x g l U HP HF
  change peelEnd p q ws=(4*f-1+g,f-1+l) at G
  have X : ((2*(peelEnd p q ws).1+1)-10)::
      (debitPrefix 46 (peelDonors p q ws).reverse ++ clockSweep (48*arcPow ws-2) [2*a+1,9]) =
      (2*j+5)::(D++R) := by
    rw [Y,G]
    have K : 2*(4*f-1+g)+1-10=2*j+5 := by dsimp [j]; omega
    rw [K]
  have B0 : ClockBudget (peelCharge 46 ws.length) [2*a+1,9] := by
    rw [peelCharge_formula]
    change ClockBudget (48*arcPow ws-2) [2*a+1,9]
    rw [LN]
    refine ⟨by omega,?_,by change 9%2=1; decide⟩
    dsimp [a,N]
    omega
  have M0 : 16*f-24=m+8 := by dsimp [m]; omega
  have M1 : 16*f-24-8=m := by dsimp [m]; omega
  have Hm : 62≤4*(m*4^A.length)+t := by
    have Q : 1≤4^A.length := Nat.one_le_pow _ _ (by decide)
    have U0 := Nat.mul_le_mul_left m Q
    simp only [Nat.mul_one] at U0
    have B : 64≤m := by dsimp [m]; omega
    omega
  have ml := p7GeoLeftMatchesThin V p0 m j q0 s t A [] (by dsimp [j]; omega) (by dsimp [m]; omega) Hm
  have LL : p6TallChainLeft D.length j (2*(peelEnd p q ws).2-2) (phase6OddSuffix []) D =
      (phase7GeometricThin V p0 b0 a0 xs).L := by
    rw [LA,G,show 2*(f-1+l)-2=2*q0+2 by dsimp [q0]; omega]
    simpa only [D,M0,List.append_nil,U,b0,a0,xs] using ml
  obtain ⟨C,Z⟩ := p7GeoSurvivorCertificate P (16*f-24) x (by omega) (by omega)
  have CH : p6TriadCharge D.length=16*(P-1) := by rw [LA]; rfl
  have CH0 : ClockBudget (p6TriadCharge D.length) R := by rwa [CH]
  have Nv : 16384+4*V=N := by dsimp [V,N]; omega
  have RR : oddRelayFeed (clockSweep (p6TriadCharge D.length) R)=(phase7GeometricThin V p0 b0 a0 xs).R := by
    rw [CH]
    change _ = (phase7GeometricThin V p0 b0 a0 xs).R
    rw [show clockSweep (16*(P-1)) R=p7GeoSpent P (16*f-24) x from Z]
    have U0 := p7GeoRightMatchesThin P (16*f-24) x b0 a0 xs HP (by simpa only [M1] using HR)
    simpa only [M1] using U0
  have QW : 1≤(peelEnd p q ws).2 := by rw [G]; omega
  have Mod : (16384+4*V)%6=4 := by rw [Nv]; exact HM
  have H2 := bP7RestartToB a p q j V p0 b0 a0 ws D R xs
    (p7GeoInsertBudgetWeak f x g l U HP HF) B0 (by rw [LR]; decide)
    (p6PrefixBudgetMono 16 88 D (by decide) (p6GeoFeedPrefixBudget (16*f-24) U (by omega)))
    CH0 QW X LL RR Mod h
  have XA := p7AffineHeads_length m A
  have Xt : xs.length=U.length := by simp [xs,XA,UL]
  have T := p7GeoClock P U.length (p6PowLinear U.length) ws.length LW
  rw [LN,LA,LR,Nv,Xt] at H2
  change MacroAt (n+((3456*(1024*P)+38-ws.length)+7+(72*4^7*(P-1)-11*U.length)+
      (16128*(1024*P)+18*U.length+88025330))) _ at H2
  rw [T] at H2
  simpa only [xs,j,show 4*f+g-8-1=4*f+g-9 by omega] using H2


private theorem p7HeadsRecovered (m : Nat) (A : List Nat) (H : 1≤m) :
    (((p7AffineHeads m A).map (·-1)).reverse.map (·+1)).map (fun v => 2*v+1) =
      (p6GeoFeedPrefix m A).reverse := by
  induction A generalizing m with
  | nil => rfl
  | cons s A ih =>
    simp only [p7AffineHeads,p6GeoFeedPrefix,List.map_cons,List.reverse_cons,List.map_append,List.map_nil]
    rw [ih (4*m) (by omega),show m+s-1+1=m+s by omega]


theorem p7GeoTailWidthsWeak (f s t g l : Nat) (A : List Nat) (HF : 6≤f) :
    let m := 16*f-32
    let a0 := m*4^A.length+s-1
    let b0 := 4*(m*4^A.length)+t-62
    let xs := (((p7AffineHeads m A).map (·-1)).reverse++[4*f+g-9,f-1+l-2]).map (·+1)
    (2*b0+125)::(2*a0+3)::xs.map (fun v => 2*v+1) =
       geoWidths (2*f-4) ((t::s::A.reverse)++[g,l]) := by
  let m := 16*f-32
  let P := 4^A.length
  let x := m*P+s
  let y := 4*(m*P)+t
  have P0 : 1≤P := Nat.one_le_pow _ _ (by decide)
  have HM : 64≤m := by dsimp [m]; omega
  have MM : m≤m*P := by simpa using Nat.mul_le_mul_left m P0
  have B : 2*(y-62)+125=2*y+1 := by dsimp [y]; omega
  have C : 2*(x-1)+3=2*x+1 := by dsimp [x]; omega
  have L1 : 2*(4*f+g-9+1)+1=(2*f-4)*4+2*g+1 := by omega
  have L2 : 2*(f-1+l-2+1)+1=(2*f-4)+2*l+1 := by omega
  change (2*(y-62)+125)::(2*(x-1)+3)::
      ((((p7AffineHeads m A).map (·-1)).reverse++[4*f+g-9,f-1+l-2]).map (·+1)).map (fun v => 2*v+1) =_
  rw [B,C]
  simp only [List.map_append,List.map_cons,List.map_nil,p7HeadsRecovered m A (by omega),L1,L2,p6GeoFeedReverse]
  have Q := p6GeoWidthsAppend (2*f-4) (t::s::A.reverse) [g,l]
  have J : (2*f-4)*4^([g,l].length)=2*m := by
    change (2*f-4)*4^2=2*m
    rw [show (4:Nat)^2=16 by decide]
    dsimp [m]
    omega
  rw [J] at Q
  rw [Q]
  have E1 : 4^(A.reverse.length+1)=P*4 := by rw [List.length_reverse,Nat.pow_succ]
  have E2 : 4^A.reverse.length=P := by rw [List.length_reverse]
  simp only [geoWidths,List.length_cons,List.length_nil,Nat.pow_zero,Nat.mul_one,Nat.zero_add,
    List.cons_append,E1,E2,show (4:Nat)^1=4 by decide]
  have J1 : 2*y+1=2*m*(P*4)+2*t+1 := by
    dsimp only [y]
    rw [Nat.mul_add]
    have K : 2*(4*(m*P))=2*m*(P*4) := by ac_rfl
    rw [K]
  have J2 : 2*x+1=2*m*P+2*s+1 := by dsimp [x]; rw [Nat.mul_add,←Nat.mul_assoc]
  rw [J1,J2]


theorem bP7RestartGeoToD2Weak {n : Nat} (f x g l s t : Nat) (A : List Nat)
    (HF : 6≤f)
    (HR : let P := arcPow (A++[s,t]); let N := 1024*P
      64*P+(122*N-767210)/6+N≤(16*f-32)*P+x+1434)
    (HM : (1024*arcPow (A++[s,t]))%6=4)
    (h : MacroAt n (phase7Restart f x g l s t A)) :
    let U := A++[s,t]
    let P := arcPow U
    let N := 1024*P
    let m := 16*f-32
    let p0 := m*P+x+1433-(122*N-767210)/6-N
    let X := p0+1-64*P
    MacroAt (n+(20826*N+18*U.length+86846080))
      ⟨.mEL,(.O,2)::(.W,1179136*P+4824758)::(.Z,1)::
        passWidthStack ((2*X+1)::geoWidths (2*(f-6)) ((t::s::A.reverse)++[g,l])) passBase,
      [(.W,1),(.O,1),(.W,4096*P-1),(.O,1),(.W,9)]⟩ := by
  let U := A++[s,t]
  let P := arcPow U
  let N := 1024*P
  let m := 16*f-32
  let J := (122*N-767210)/6
  let p0 := m*P+x+1433-J-N
  let X := p0+1-64*P
  let R := A.reverse++[g,l]
  let S := geoSlack (f-6) R
  let y := (f-6)*4^(R.length+1)+t
  let z := (f-6)*4^R.length+s
  have Ppos : 1≤P := Nat.one_le_pow _ _ (by decide)
  have B : J+N≤m*P+x+1433 := by
    change 64*P+J+N≤m*P+x+1434 at HR
    omega
  have H := bP7RestartGeoWeak f x g l s t A HF B HM h
  have PP : p0+J+N=m*P+x+1433 := by
    change (m*P+x+1433-J-N)+J+N=_
    have Q := Nat.sub_add_cancel B
    omega
  have E : 2*p0+3=128*P+2*X+1 := by
    change 64*P+J+N≤m*P+x+1434 at HR
    dsimp only [X]
    omega
  have G := p7GeoTailWidthsWeak f s t g l A HF
  have LR : R.length=U.length := by simp [R,U]
  have LS : S.length=U.length := (geoSlack_length _ _).trans LR
  have PS : arcPow S=P := by unfold arcPow P; rw [LS]; rfl
  have LY : geoSlack (f-6) ((t::s::A.reverse)++[g,l])=y::z::S := rfl
  have F0 : geoWidths 8 (y::z::S)=geoWidths (2*f-4) ((t::s::A.reverse)++[g,l]) := by
    rw [←LY,geoWidths_slack,show 8+2*(f-6)=2*f-4 by omega]
  have F1 : geoWidths 0 (y::z::S)=geoWidths (2*(f-6)) ((t::s::A.reverse)++[g,l]) := by
    rw [←LY,geoWidths_slack,Nat.zero_add]
  have H0 : MacroAt (n+(20736*N+6*U.length+86845722))
      ⟨.mBR,passWidthStack
        ((1179648*arcPow S+4824759)::(128*arcPow S+2*X+1)::geoWidths 8 (y::z::S))
        passBase,[(.O,0)]⟩ := by
    rw [PS,F0,←E,←G,show 1179648*P=1152*N by dsimp [N]; rw [←Nat.mul_assoc]]
    exact H
  have H1 := bDFourRechargeToD2 X y z S H0
  rw [PS,LS,F1] at H1
  have T : n+(20736*N+6*U.length+86845722)+(92160*P+12*U.length+358)=
      n+(20826*N+18*U.length+86846080) := by
    dsimp [N]
    rw [←Nat.mul_assoc 20736,←Nat.mul_assoc 20826]
    omega
  rwa [T] at H1


theorem phase7Restart_stackWeak (f x g l s t : Nat) (A : List Nat) (hf : 6≤f) :
    let U := A++[s,t]
    let P := arcPow U
    phase7Restart f x g l s t A =
      ⟨.mBR,passWidthStack
        ([65536*P+2783241,245760*P-881249,28672*P-34801,9216*P-317,256*P-25]++
          geoWidths (2*f) ((x::U.reverse)++[g,l])) passBase,[(.O,0)]⟩ := by
  let U := A++[s,t]
  let P := arcPow U
  have H : 16≤P := by
    change 16≤4^U.length
    have L : U.length=A.length+2 := by simp [U]
    rw [L,Nat.pow_add,show 4^2=16 by decide]
    exact Nat.le_trans (by decide : 16≤1*16)
      (Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by decide)))
  have K := geoWidths_peelLeft f ((x::U.reverse)++[g,l]) passBase (by omega)
  have J1 : 2*(32768*P+1391619)+3=65536*P+2783241 := by omega
  have J2 : 2*(122880*P-440626)+3=245760*P-881249 := by
    rw [←show 2*122880=245760 by decide,Nat.mul_assoc]
    exact p6HalfNormalize (122880*P) 440626 881249
      (Nat.le_trans (by decide : 440626≤122880*16) (Nat.mul_le_mul_left _ H)) (by decide)
  have J3 : 2*(14336*P-17402)+3=28672*P-34801 := by
    rw [←show 2*14336=28672 by decide,Nat.mul_assoc]
    exact p6HalfNormalize (14336*P) 17402 34801
      (Nat.le_trans (by decide : 17402≤14336*16) (Nat.mul_le_mul_left _ H)) (by decide)
  have J4 : 2*(4608*P-160)+3=9216*P-317 := by omega
  have J5 : 2*(128*P-14)+3=256*P-25 := by omega
  have K0 : peelLeft [(.Z,1),(.W,1),(.O,1)] (geoArgs f ((x::U.reverse)++[g,l])) =
      (.Z,1)::passWidthStack (geoWidths (2*f) ((x::U.reverse)++[g,l])) passBase := K.symm
  change (⟨.mBR,(.W,2*(32768*P+1391619)+3)::(.Z,1)::
      (.W,2*(122880*P-440626)+3)::(.Z,1)::(.W,2*(14336*P-17402)+3)::
      peelLeft [(.Z,1),(.W,1),(.O,1)] (p7GeoPeel P f x g l U),[(.O,0)]⟩ : Config) = _
  simp only [p7GeoPeel,peelLeft,J1,J2,J3,J4,J5]
  rw [K0]
  rfl


#print axioms bP7RestartGeoToD2Weak
#print axioms phase7Restart_stackWeak
end BB6.H452
