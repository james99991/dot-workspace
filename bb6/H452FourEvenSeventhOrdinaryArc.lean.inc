/-- For depth nine the recovered frame carries the terminal W2, so the
    final seal starts immediately instead of running the variable peel. -/
theorem bP7CloseDepthNine {n : Nat} (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (H : MacroAt (n+201093298) (p7FixedOpeningFrame 0 b0 b1 b2 b3 b4 b5 b6 b7 0 [(.O,1)])) :
    MacroAt (n+1258058004)
      ⟨.mBR,passWidthStack
        ([69892105,250776991,29325327,9436867,262119] ++
          (p7SealFeedPrefix 56 0 [b6,b5,b4,b3,b2,b1,b0]).reverse ++ [2*b7+29])
        passBase,[(.O,0)]⟩ := by
  let U := [b6,b5,b4,b3,b2,b1,b0]
  let R := p7SealFeedPrefix 56 14 U ++ p7SealRightEnd 1
  have E : R=[2*b6+127,2*b5+505,2*b4+2017,2*b3+8065,2*b2+32257,2*b1+129025,
            2*b0+516097,491495,10354371,32995343,265457055,11171849] := by
    simp only [R,U,p7SealFeedPrefix,p7SealRightEnd,Nat.mul_add,Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul,
      Nat.reduceSub,Nat.mul_one,Nat.add_zero,List.nil_append,List.cons_append]
    repeat' apply p7MiddleCons
    all_goals first | omega | exact Eq.refl ([] : List Nat)
  have P := p7SealRightFullCertificate 1 56 U rfl (by decide)
  change ClockBudget 14 R ∧ clockSweep 14 R=p7SealFeedPrefix 56 0 U++p7SealRightEndSpent 1 at P
  rw [E] at P
  have K := bP7TerminalSeal (b7+14) (2*b6+127) (2*b5+505)
    [2*b4+2017,2*b3+8065,2*b2+32257,2*b1+129025,2*b0+516097,491495,10354371,32995343,265457055,11171849] P.1
    (by simpa only [p7FixedOpeningFrame,oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc,Nat.reduceAdd,
       Nat.reduceMul,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using H)
  rw [P.2] at K
  have T : n+201093298+(shortCount (10+1)+3*coreCount (10+1)+77+7*(10+3))=n+1258058004 := by
    have Q : 201093298+(shortCount (10+1)+3*coreCount (10+1)+77+7*(10+3))=1258058004 := by decide
    rw [Nat.add_assoc,Q]
  simp only [List.length_cons,List.length_nil,Nat.zero_add] at K
  rw [T] at K
  simpa only [p7SealRightEndSpent,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,List.append_assoc,Nat.mul_one,Nat.reduceSub,Nat.reduceAdd,Nat.mul_add,Nat.add_assoc,
    Nat.reduceMul,U] using K

#print axioms bP7CloseDepthNine
private theorem p7ZeroFeed (s : Nat) (U : List Nat) :
    p7SealFeedPrefix s 0 U=p6GeoFeedPrefix s U := by
  induction U generalizing s with
  | nil => rfl
  | cons a U ih => simp only [p7SealFeedPrefix,p6GeoFeedPrefix,Nat.add_zero,Nat.mul_zero,ih]

private theorem p7GeoCarryShape (s a b : Nat) (U : List Nat) (Hs : 16≤s) :
    geoArgs s (a::b::U)=(s*4^(U.length+1)+a-1)::(s*4^U.length+b-1)::geoArgs s U := by
  simp only [geoArgs,List.length_cons]
  have F : 1≤(4:Nat)^U.length := Nat.one_le_pow _ _ (by decide)
  have G : 1≤4^(U.length+1) := Nat.one_le_pow _ _ (by decide)
  have E := Nat.mul_le_mul_right (4^U.length) Hs
  have K := Nat.mul_le_mul_right (4^(U.length+1)) Hs
  rw [show s*4^(U.length+1)-1+a=s*4^(U.length+1)+a-1 by omega,
      show s*4^U.length-1+b=s*4^U.length+b-1 by omega]

/-- At a recovered geometric deep frame, verify the rest of the
    seventh sweep, including the clock and its exact inherited widths. -/
theorem bP7CloseDeepNormalized {n : Nat} (s a b g l : Nat) (U V F : List Nat)
    (Hs : 16≤s) (HF : F.length=7) (HV : a::b::U=V++[g,l])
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
  obtain ⟨j,u,J,Ju,E⟩ := p7InheritedDebits s g l p q V (geoArgs s U) Hs
    (by rw [←HV,p7GeoCarryShape s a b U Hs])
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
       (p7CarryInsertBudget s a b U Hs) (by rwa [D]) J Ju h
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

#print axioms bP7CloseDeepNormalized
private theorem p7FrontWordIdentity (s P K w : Nat) (Hs : 16≤s) (HP : 1≤P) (HK : 1≤K) :
    8*s*P*K+2*w+1-2*K = 2*((4*s-8)*P*K+w)+1+(16*P-2)*K := by
  have B := Nat.mul_le_mul_right (P*K) Hs
  have C := Nat.mul_le_mul_right K HP
  simp only [Nat.sub_mul,Nat.mul_assoc,Nat.one_mul] at *
  omega

private theorem p7OpenScale (P : Nat) (HP : 1≤P) :
    1048576*P=4*(262144*(P-1))+1048576 := by
  rw [←Nat.mul_assoc]
  omega

private theorem p7GeomExponent (P k t : Nat) (HP : P=4^(t+1)) :
    4^(t+2+k)=4*P*4^k := by
  rw [HP,Nat.pow_add,show t+2=t+1+1 by omega,Nat.pow_succ]
  ac_rfl

set_option maxRecDepth 8192 in
/-- Identify the exact twelve right words and the exact remaining
    left peel parameters for the deep ordinary reset-six family. -/
theorem bP7FixedOpeningNormalized {n : Nat} (s x0 x1 x2 x3 x4 x5 x6 a b : Nat) (U : List Nat)
    (Hs : 16≤s)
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
  obtain ⟨b0,E0⟩ := p7GeoWord s x0 7 (x1::x2::x3::x4::x5::x6::a::b::U) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^7+1=524289 by decide] at E0
  obtain ⟨b1,E1⟩ := p7GeoWord s x1 6 (x2::x3::x4::x5::x6::a::b::U) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^6+1=131073 by decide] at E1
  obtain ⟨b2,E2⟩ := p7GeoWord s x2 5 (x3::x4::x5::x6::a::b::U) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^5+1=32769 by decide] at E2
  obtain ⟨b3,E3⟩ := p7GeoWord s x3 4 (x4::x5::x6::a::b::U) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^4+1=8193 by decide] at E3
  obtain ⟨b4,E4⟩ := p7GeoWord s x4 3 (x5::x6::a::b::U) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^3+1=2049 by decide] at E4
  obtain ⟨b5,E5⟩ := p7GeoWord s x5 2 (x6::a::b::U) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^2+1=513 by decide] at E5
  obtain ⟨b6,E6⟩ := p7GeoWord s x6 1 (a::b::U) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^1+1=129 by decide] at E6
  obtain ⟨b7,E7⟩ := p7GeoWord s a 0 (b::U) Hs (by simp only [List.length_cons]; omega)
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
        p7FrontWordIdentity s P 4096 x0 Hs HP (by decide)]
      simp only [Nat.mul_assoc, Nat.mul_one,Nat.one_mul] <;> ac_rfl
    have R1 : 2*b1+129025=2*((1024*((4*s-8)*P))+x1)+1+1024*(16*P-2) := by
      have W : 4^(x2::x3::x4::x5::x6::a::b::U).length=4*P*1024 := by
        have L : (x2::x3::x4::x5::x6::a::b::U).length=U.length+2+5 := by simp only [List.length_cons,Nat.add_assoc,Nat.reduceAdd]
        rw [L,p7GeomExponent P 5 U.length rfl,show (4:Nat)^5=1024 by decide]
      have V : (2*s)*(4*P*1024)=8*s*P*1024 := by
        rw [←show (2:Nat)*4=8 by decide]; ac_rfl
      rw [W,V] at E1
      rw [show 2*b1+129025=2*b1+131073-2*1024 by omega,←E1,
        p7FrontWordIdentity s P 1024 x1 Hs HP (by decide)]
      simp only [Nat.mul_assoc, Nat.mul_one,Nat.one_mul] <;> ac_rfl
    have R2 : 2*b2+32257=2*((256*((4*s-8)*P))+x2)+1+256*(16*P-2) := by
      have W : 4^(x3::x4::x5::x6::a::b::U).length=4*P*256 := by
        have L : (x3::x4::x5::x6::a::b::U).length=U.length+2+4 := by simp only [List.length_cons,Nat.add_assoc,Nat.reduceAdd]
        rw [L,p7GeomExponent P 4 U.length rfl,show (4:Nat)^4=256 by decide]
      have V : (2*s)*(4*P*256)=8*s*P*256 := by
        rw [←show (2:Nat)*4=8 by decide]; ac_rfl
      rw [W,V] at E2
      rw [show 2*b2+32257=2*b2+32769-2*256 by omega,←E2,
        p7FrontWordIdentity s P 256 x2 Hs HP (by decide)]
      simp only [Nat.mul_assoc, Nat.mul_one,Nat.one_mul] <;> ac_rfl
    have R3 : 2*b3+8065=2*((64*((4*s-8)*P))+x3)+1+64*(16*P-2) := by
      have W : 4^(x4::x5::x6::a::b::U).length=4*P*64 := by
        have L : (x4::x5::x6::a::b::U).length=U.length+2+3 := by simp only [List.length_cons,Nat.add_assoc,Nat.reduceAdd]
        rw [L,p7GeomExponent P 3 U.length rfl,show (4:Nat)^3=64 by decide]
      have V : (2*s)*(4*P*64)=8*s*P*64 := by
        rw [←show (2:Nat)*4=8 by decide]; ac_rfl
      rw [W,V] at E3
      rw [show 2*b3+8065=2*b3+8193-2*64 by omega,←E3,
        p7FrontWordIdentity s P 64 x3 Hs HP (by decide)]
      simp only [Nat.mul_assoc, Nat.mul_one,Nat.one_mul] <;> ac_rfl
    have R4 : 2*b4+2017=2*((16*((4*s-8)*P))+x4)+1+16*(16*P-2) := by
      have W : 4^(x5::x6::a::b::U).length=4*P*16 := by
        have L : (x5::x6::a::b::U).length=U.length+2+2 := by simp only [List.length_cons,Nat.add_assoc,Nat.reduceAdd]
        rw [L,p7GeomExponent P 2 U.length rfl,show (4:Nat)^2=16 by decide]
      have V : (2*s)*(4*P*16)=8*s*P*16 := by
        rw [←show (2:Nat)*4=8 by decide]; ac_rfl
      rw [W,V] at E4
      rw [show 2*b4+2017=2*b4+2049-2*16 by omega,←E4,
        p7FrontWordIdentity s P 16 x4 Hs HP (by decide)]
      simp only [Nat.mul_assoc, Nat.mul_one,Nat.one_mul] <;> ac_rfl
    have R5 : 2*b5+505=2*((4*((4*s-8)*P))+x5)+1+4*(16*P-2) := by
      have W : 4^(x6::a::b::U).length=4*P*4 := by
        have L : (x6::a::b::U).length=U.length+2+1 := by simp only [List.length_cons,Nat.add_assoc,Nat.reduceAdd]
        rw [L,p7GeomExponent P 1 U.length rfl,show (4:Nat)^1=4 by decide]
      have V : (2*s)*(4*P*4)=8*s*P*4 := by
        rw [←show (2:Nat)*4=8 by decide]; ac_rfl
      rw [W,V] at E5
      rw [show 2*b5+505=2*b5+513-2*4 by omega,←E5,
        p7FrontWordIdentity s P 4 x5 Hs HP (by decide)]
      simp only [Nat.mul_assoc, Nat.mul_one,Nat.one_mul] <;> ac_rfl
    have R6 : 2*b6+127=2*(((4*s-8)*P)+x6)+1+(16*P-2) := by
      have W : 4^(a::b::U).length=4*P*1 := by
        have L : (a::b::U).length=U.length+2+0 := by simp only [List.length_cons,Nat.add_assoc,Nat.reduceAdd]
        rw [L,p7GeomExponent P 0 U.length rfl,show (4:Nat)^0=1 by decide]
      have V : (2*s)*(4*P*1)=8*s*P*1 := by
        rw [←show (2:Nat)*4=8 by decide]; ac_rfl
      rw [W,V] at E6
      rw [show 2*b6+127=2*b6+129-2*1 by omega,←E6,
        p7FrontWordIdentity s P 1 x6 Hs HP (by decide)]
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

#print axioms bP7FixedOpeningNormalized
private theorem p7LastTwoExists (a b : Nat) (U : List Nat) :
    ∃ V g l, a::b::U=V++[g,l] := by
  let L := a::b::U
  have B := List.length_reverse (as:=L)
  cases E : L.reverse with
  | nil => simp [L,E] at B
  | cons l S =>
    cases S with
    | nil => simp [L,E] at B
    | cons g V =>
      have F := congrArg List.reverse E
      rw [List.reverse_reverse] at F
      refine ⟨V.reverse,g,l,?_⟩
      simpa only [L,List.reverse_cons,List.nil_append,List.append_assoc,
        List.cons_append] using F

/-- Complete deep ordinary reset-six to reset-seven transition,
    with its exact geometric reserve and unbounded depth. -/
theorem bP7DeepReset {n : Nat} (s x0 x1 x2 x3 x4 x5 x6 a b : Nat) (U : List Nat)
    (Hs : 16≤s)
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
  have H := bP7FixedOpeningNormalized s x0 x1 x2 x3 x4 x5 x6 a b U Hs h
  have T := bP7CloseDeepNormalized s a b g l U V [x6,x5,x4,x3,x2,x1,x0] Hs rfl HV H
  exact T

#print axioms bP7DeepReset
/-- Seven exact consecutive ordinary sweeps of the deep D4 family.
    The next recharge theorem can start from the returned packet. -/
theorem dFourClosedPasses17Deep {n : Nat} (f x y z u v t a b c : Nat) (U : List Nat)
    (hf : 26≤f)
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
  have K := dFourClosedPasses16 f x y z u v t W hf h
  have C0 : 16777216*arcPow W=256*N := by rw [←NS,←Nat.mul_assoc]
  have C1 : 2097152*arcPow W=32*N := by rw [←NS,←Nat.mul_assoc]
  have C2 : 655360*arcPow W=10*N := by rw [←NS,←Nat.mul_assoc]
  have C3 : 32768*arcPow W=N/2 := by
    rw [←NS,show 65536*arcPow W=2*(32768*arcPow W) by rw [←Nat.mul_assoc]]
    omega
  have S : 2*(f-10)=2*f-20 := by omega
  rw [NS,WL,C0,C1,C2,C3,←S] at K
  have H := bP7DeepReset (f-10) (x+1) y z u v t a b c U (by omega) K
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

#print axioms dFourClosedPasses17Deep
/-- Compose the entire deep ordinary D4 return, from entry through
    all seven sweeps and the final geometric recharge. -/
theorem dFourDeepOrdinaryToD2 {n : Nat}
    (f x y z u v t a b c g l s0 t0 : Nat) (U A : List Nat)
    (hf : 28≤f)
    (HK : y::z::u::v::t::a::b::c::U=(A++[s0,t0]).reverse++[g,l])
    (HR : let Q := arcPow (A++[s0,t0]); let N := 1024*Q
      64*Q+(122*N-767210)/6+N≤(16*(f-12)-32)*Q+(x+1)+1434)
    (h : MacroAt n ⟨.mEL,(.O,2)::
      (.W,256*arcPow (v::t::a::b::c::U)+2*(f*4^(y::z::u::v::t::a::b::c::U).length+x))::(.Z,1)::
      passWidthStack (geoWidths (4+2*f) (y::z::u::v::t::a::b::c::U)) passBase,
      [(.W,1),(.O,1),(.W,8192*arcPow (v::t::a::b::c::U)-27),(.O,1),(.W,97),(.O,1),
        (.W,65536*arcPow (v::t::a::b::c::U)-31),(.O,1),(.W,129)]⟩) :
    let Q := arcPow (A++[s0,t0])
    let N := 1024*Q
    let m := 16*(f-12)-32
    let p0 := m*Q+(x+1)+1433-(122*N-767210)/6-N
    let X := p0+1-64*Q
    MacroAt (n+(29538*N+60*U.length+137247092))
      ⟨.mEL,(.O,2)::(.W,1179136*Q+4824758)::(.Z,1)::
        passWidthStack ((2*X+1)::geoWidths (2*(f-18)) ((t0::s0::A.reverse)++[g,l])) passBase,
      [(.W,1),(.O,1),(.W,4096*Q-1),(.O,1),(.W,9)]⟩ := by
  let Q := arcPow (A++[s0,t0])
  let N := 1024*Q
  let P := 4^(U.length+1)
  have L := congrArg List.length HK
  simp only [List.length_cons,List.length_append,List.length_reverse,List.length_nil] at L
  have LR : (A++[s0,t0]).length=U.length+6 := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have QP : Q=1024*P := by
    change 4^(A++[s0,t0]).length=1024*4^(U.length+1)
    rw [LR,show U.length+6=U.length+1+5 by omega,Nat.pow_add,show (4:Nat)^5=1024 by decide]
    exact Nat.mul_comm _ _
  have NQ : 1048576*P=N := by dsimp only [N]; rw [QP,←Nat.mul_assoc]
  have F := dFourClosedPasses17Deep f x y z u v t a b c U (by omega) h
  have R := phase7Restart_stack (f-12) (x+1) g l s0 t0 A (by omega)
  change phase7Restart (f-12) (x+1) g l s0 t0 A =
      ⟨.mBR,passWidthStack
        ([65536*Q+2783241,245760*Q-881249,28672*Q-34801,9216*Q-317,256*Q-25]++
          geoWidths (2*(f-12)) (((x+1)::(A++[s0,t0]).reverse)++[g,l])) passBase,[(.O,0)]⟩ at R
  have HL : ((x+1)::(A++[s0,t0]).reverse)++[g,l] =
      (x+1)::y::z::u::v::t::a::b::c::U := by
    simpa only [List.cons_append] using congrArg (fun J => (x+1)::J) HK.symm
  rw [HL,QP,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc] at R
  have E : phase7Restart (f-12) (x+1) g l s0 t0 A =
      ⟨.mBR,passWidthStack ((p7SealRightEndSpent P).reverse++
          geoWidths (2*f-24) ((x+1)::y::z::u::v::t::a::b::c::U)) passBase,[(.O,0)]⟩ := by
    simpa only [p7SealRightEndSpent,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      show 2*(f-12)=2*f-24 by omega] using R
  change MacroAt (n+(8712*(1048576*P)+42*U.length+50400904))
      ⟨.mBR,passWidthStack ((p7SealRightEndSpent P).reverse++
          geoWidths (2*f-24) ((x+1)::y::z::u::v::t::a::b::c::U)) passBase,[(.O,0)]⟩ at F
  rw [←E,NQ] at F
  have K := bP7RestartGeoToD2 (f-12) (x+1) g l s0 t0 A (by omega) HR (p7RestartScaleMod s0 t0 A) F
  have Tm : (n+(8712*N+42*U.length+50400904))+(20826*N+18*(A++[s0,t0]).length+86846080)=
      n+(29538*N+60*U.length+137247092) := by rw [LR]; omega
  change MacroAt ((n+(8712*N+42*U.length+50400904))+(20826*N+18*(A++[s0,t0]).length+86846080)) _ at K
  rw [Tm,show 2*(f-12-6)=2*(f-18) by omega] at K
  exact K

#print axioms dFourDeepOrdinaryToD2
