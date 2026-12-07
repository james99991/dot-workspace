def p7FixedOpeningWidths (v b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : List Nat :=
    [1024*v+268250017, 231937, 128*v+33519629, 40*v+10485443, 2*v+524263, 2*b0+524289, 2*b1+131073, 2*b2+32769, 2*b3+8193, 2*b4+2049, 2*b5+513, 2*b6+129, 2*b7+33]

set_option maxRecDepth 8192 in
/-- Reach the recovered peel frame from a deep reset-six input.
    The finite corridor is checked for arbitrary nonnegative slacks. -/
theorem bP7FixedOpening {n : Nat} (v b0 b1 b2 b3 b4 b5 b6 b7 b8 : Nat) (T : List (TokL × Nat))
    (h : MacroAt n
      ⟨.mBR,passWidthStack (p7FixedOpeningWidths v b0 b1 b2 b3 b4 b5 b6 b7) ((.W,2*b8+1)::T),[(.O,0)]⟩) :
    MacroAt (n+201093298) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*b7+31)::(.O,0)::(.W,2*b8+0)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b6+127)::(.O,1)::(.W,2*b5+505)::(.O,1)::(.W,2*b4+2017)::(.O,1)::(.W,2*b3+8065)::(.O,1)::(.W,2*b2+32257)::(.O,1)::(.W,2*b1+129025)::(.O,1)::(.W,2*b0+516097)::(.O,1)::(.W,2*v+491495)::(.O,1)::(.W,40*v+10354371)::(.O,1)::(.W,128*v+32995343)::(.O,1)::(.W,1024*v+265457055)::(.O,1)::(.W,11171849)::[]⟩ := by
  let L : List (TokL × Nat) := (.Z,1)::(.W,2*b7+33)::(.Z,1)::(.W,2*b8+1)::T
  have K := bP7OpeningToTwo (512*v+133661135) (64*v+16730822) (20*v+5235473) (v+260319)
      (b0+261691) (b1+65422) (b2+16355) (b3+4089) (b4+1022) (b5+255) (b6+63) L
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by
        simpa only [p7FixedOpeningWidths,passWidthStack,List.foldr_cons,List.foldr_nil,L,
          Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc] using h)
  have J := bP7FixedCorridor v b0 b1 b2 b3 b4 b5 b6 b7 b8 T (by
    simpa only [L,oddRelayFeed,corePack,Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc] using K)
  rw [show n+66797774+134295524=n+201093298 by omega] at J
  exact J

#print axioms bP7FixedOpening

def p7FixedOpeningFrame (v b0 b1 b2 b3 b4 b5 b6 b7 b8 : Nat) (T : List (TokL × Nat)) : Config :=
    ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*b7+31)::(.O,0)::(.W,2*b8+0)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b6+127)::(.O,1)::(.W,2*b5+505)::(.O,1)::(.W,2*b4+2017)::(.O,1)::(.W,2*b3+8065)::(.O,1)::(.W,2*b2+32257)::(.O,1)::(.W,2*b1+129025)::(.O,1)::(.W,2*b0+516097)::(.O,1)::(.W,2*v+491495)::(.O,1)::(.W,40*v+10354371)::(.O,1)::(.W,128*v+32995343)::(.O,1)::(.W,1024*v+265457055)::(.O,1)::(.W,11171849)::[]⟩

private theorem p7GeoWord (s x k : Nat) (L : List Nat) (H : 16≤s) (J : k≤L.length) :
    ∃ a : Nat, (2*s)*4^L.length+2*x+1=2*a+(32*4^k+1) := by
  have P : 4^k≤4^L.length := Nat.pow_le_pow_right (by decide : 0<4) J
  have B : 16*4^k≤s*4^L.length :=
    Nat.le_trans (Nat.mul_le_mul_left 16 P) (Nat.mul_le_mul_right _ H)
  refine ⟨s*4^L.length+x-16*4^k,?_⟩
  rw [Nat.mul_assoc]
  omega

set_option maxRecDepth 8192 in
/-- The modeled deep reset-six input has sufficient width for the
    finite corridor, including when its last exposed word is W2. -/
theorem bP7FixedOpeningGeo {n : Nat} (s : Nat) (L : List Nat)
    (Hs : 16≤s) (HL : 8≤L.length)
    (h : MacroAt n
      (let N := 4^(L.length+2)
       ⟨.mBR,passWidthStack
        ([256*N-185439,231937,32*N-34803,10*N-317,N/2-25]++geoWidths (2*s) L)
        passBase,[(.O,0)]⟩)) :
    ∃ v b0 b1 b2 b3 b4 b5 b6 b7 b8 T, (4^(L.length+2)=4*v+1048576) ∧
      MacroAt (n+201093298) (p7FixedOpeningFrame v b0 b1 b2 b3 b4 b5 b6 b7 b8 T) := by
  let N := 4^(L.length+2)
  let v := 4^(L.length+1)-262144
  have Nv : N=4*v+1048576 := by
    have HN : 4^9≤4^(L.length+1) :=
      Nat.pow_le_pow_right (by decide : 0<4) (by omega)
    rw [show (4:Nat)^9=262144 by decide] at HN
    change 4^(L.length+1+1)=4*v+1048576
    rw [Nat.pow_succ]
    dsimp [v]
    omega
  have W0 : 256*N-185439=1024*v+268250017 := by
    rw [Nv,Nat.mul_add,←Nat.mul_assoc,Nat.add_sub_assoc (by decide : 185439≤268435456)]
  have W1 : 32*N-34803=128*v+33519629 := by
    rw [Nv,Nat.mul_add,←Nat.mul_assoc,Nat.add_sub_assoc (by decide : 34803≤33554432)]
  have W2 : 10*N-317=40*v+10485443 := by
    rw [Nv,Nat.mul_add,←Nat.mul_assoc,Nat.add_sub_assoc (by decide : 317≤10485760)]
  have W3 : N/2-25=2*v+524263 := by omega
  change MacroAt n ⟨.mBR,passWidthStack
      ([256*N-185439,231937,32*N-34803,10*N-317,N/2-25]++geoWidths (2*s) L)
      passBase,[(.O,0)]⟩ at h
  change ∃ v b0 b1 b2 b3 b4 b5 b6 b7 b8 T, N=4*v+1048576 ∧ _
  rw [W0,W1,W2,W3] at h
  rcases L with _ | ⟨a0,L1⟩
  · simp at HL
  rcases L1 with _ | ⟨a1,L2⟩
  · simp at HL
  rcases L2 with _ | ⟨a2,L3⟩
  · simp at HL
  rcases L3 with _ | ⟨a3,L4⟩
  · simp at HL
  rcases L4 with _ | ⟨a4,L5⟩
  · simp at HL
  rcases L5 with _ | ⟨a5,L6⟩
  · simp at HL
  rcases L6 with _ | ⟨a6,L7⟩
  · simp at HL
  rcases L7 with _ | ⟨a7,L8⟩
  · simp at HL
  obtain ⟨b0,E0⟩ := p7GeoWord s a0 7 (a1::a2::a3::a4::a5::a6::a7::L8) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^7+1=524289 by decide] at E0
  obtain ⟨b1,E1⟩ := p7GeoWord s a1 6 (a2::a3::a4::a5::a6::a7::L8) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^6+1=131073 by decide] at E1
  obtain ⟨b2,E2⟩ := p7GeoWord s a2 5 (a3::a4::a5::a6::a7::L8) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^5+1=32769 by decide] at E2
  obtain ⟨b3,E3⟩ := p7GeoWord s a3 4 (a4::a5::a6::a7::L8) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^4+1=8193 by decide] at E3
  obtain ⟨b4,E4⟩ := p7GeoWord s a4 3 (a5::a6::a7::L8) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^3+1=2049 by decide] at E4
  obtain ⟨b5,E5⟩ := p7GeoWord s a5 2 (a6::a7::L8) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^2+1=513 by decide] at E5
  obtain ⟨b6,E6⟩ := p7GeoWord s a6 1 (a7::L8) Hs (by simp only [List.length_cons]; omega)
  rw [show (32:Nat)*4^1+1=129 by decide] at E6
  obtain ⟨b7,E7⟩ := p7GeoWord s a7 0 L8 Hs (Nat.zero_le _)
  rw [show (32:Nat)*4^0+1=33 by decide] at E7
  cases L8
  case nil =>
    have H := bP7FixedOpening v b0 b1 b2 b3 b4 b5 b6 b7 0 [(.O,1)] (by
      simpa only [p7FixedOpeningWidths,passBase,geoWidths,List.cons_append,List.nil_append,
        E0,E1,E2,E3,E4,E5,E6,E7] using h)
    exact ⟨v,b0,b1,b2,b3,b4,b5,b6,b7,0,[(.O,1)],Nv,H⟩
  case cons a R =>
    let b8 := s*4^R.length+a
    let T := (.Z,1)::passWidthStack (geoWidths (2*s) R) passBase
    have F : 2*s*4^R.length+2*a+1=2*b8+1 := by
      rw [Nat.mul_assoc]
      simp only [b8,Nat.mul_add,Nat.add_assoc]
    have H := bP7FixedOpening v b0 b1 b2 b3 b4 b5 b6 b7 b8 T (by
      simpa only [p7FixedOpeningWidths,geoWidths,List.cons_append,List.nil_append,
        passWidthStack_append,passWidthStack,List.foldr_cons,List.foldr_nil,
        E0,E1,E2,E3,E4,E5,E6,E7,F,T] using h)
    exact ⟨v,b0,b1,b2,b3,b4,b5,b6,b7,b8,T,Nv,H⟩

#print axioms bP7FixedOpeningGeo

/-- Uniform insertion reserve for the inherited left words after the
    recovered seventh-sweep opening. Neither the size nor count of the
    inherited slacks is restricted. -/
theorem p7CarryInsertBudget (s x y : Nat) (R : List Nat) (Hs : 16≤s) :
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

#print axioms p7CarryInsertBudget

def p7SealRightEnd (P : Nat) : List Nat :=
    [524288*P-32793,10485760*P-131389,33554432*P-559089,268435456*P-2978401,11171849]

def p7SealRightEndSpent (P : Nat) : List Nat :=
    [262144*P-25,9437184*P-317,29360128*P-34801,251658240*P-881249,67108864*P+2783241]

private theorem p7EvenSubParity (a b : Nat) (H : b≤2*a) : (2*a-b)%2=b%2 := by omega

/-- The five older right words pay the recovered seal's remaining
    charge. In physical widths the oldest word receives the debit. -/
theorem p7SealRightEndCertificate (P : Nat) (HP : 1≤P) :
    ClockBudget (262144*P-32768) (p7SealRightEnd P) ∧
       clockSweep (262144*P-32768) (p7SealRightEnd P)=p7SealRightEndSpent P := by
  let j := 262144*P-32768
  let a := 262144*P-25
  let b := 9437184*P-317
  let c := 29360128*P-34801
  let d := 251658240*P-881249
  have E : p7SealRightEnd P=[a+j,b+4*j,c+16*j,d+64*j,11171849] := by
    refine p7MiddleCons ?_ (p7MiddleCons ?_ (p7MiddleCons ?_ (p7MiddleCons ?_ rfl)))
    all_goals dsimp [p7SealRightEnd,a,b,c,d,j] <;> omega
  have J : j%2=0 := by
    change (262144*P-32768)%2=0
    rw [show 262144*P=2*(131072*P) by omega]
    exact (p7EvenSubParity (131072*P) 32768 (by omega)).trans (by decide)
  have A : a%2=1 := by
    change (262144*P-25)%2=1
    rw [show 262144*P=2*(131072*P) by omega]
    exact (p7EvenSubParity (131072*P) 25 (by omega)).trans (by decide)
  have B : b%2=1 := by
    change (9437184*P-317)%2=1
    rw [show 9437184*P=2*(4718592*P) by omega]
    exact (p7EvenSubParity (4718592*P) 317 (by omega)).trans (by decide)
  have C : c%2=1 := by
    change (29360128*P-34801)%2=1
    rw [show 29360128*P=2*(14680064*P) by omega]
    exact (p7EvenSubParity (14680064*P) 34801 (by omega)).trans (by decide)
  have D : d%2=1 := by
    change (251658240*P-881249)%2=1
    rw [show 251658240*P=2*(125829120*P) by omega]
    exact (p7EvenSubParity (125829120*P) 881249 (by omega)).trans (by decide)
  rw [E]
  constructor
  · change ClockBudget j [a+j,b+4*j,c+16*j,d+64*j,11171849]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by change (11171849:Nat)%2=1; decide⟩
  have K : clockSweep j [a+j,b+4*j,c+16*j,d+64*j,11171849]=[a,b,c,d,11171849+256*j] := by
    simp only [clockSweep,←Nat.mul_assoc,Nat.add_sub_cancel]
  change clockSweep j [a+j,b+4*j,c+16*j,d+64*j,11171849]=_
  rw [K,show 11171849+256*j=67108864*P+2783241 by dsimp [j]; omega]
  rfl

#print axioms p7SealRightEndCertificate

/-- Seven old front words carry an even affine debit per level. -/
def p7SealFeedPrefix (a j : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => (2*(a+x)+1+j)::p7SealFeedPrefix (4*a) (4*j) xs

private theorem p7SealFeedPrefixCert (a j : Nat) (U R : List Nat) (HR : R≠[])
    (hj : j%2=0) (B : ClockBudget (j*4^U.length) R) :
    ClockBudget j (p7SealFeedPrefix a j U++R) ∧
      clockSweep j (p7SealFeedPrefix a j U++R)=
      p7SealFeedPrefix a 0 U++clockSweep (j*4^U.length) R := by
  induction U generalizing a j with
  | nil => simpa [p7SealFeedPrefix] using (show ClockBudget j R ∧ clockSweep j R=clockSweep j R from
      ⟨by simpa using B,rfl⟩)
  | cons x U ih =>
    have H4 : (4*j)*4^U.length=j*4^(U.length+1) := by
      rw [Nat.pow_succ]
      ac_rfl
    have B0 : ClockBudget ((4*j)*4^U.length) R := by simpa [List.length_cons,H4] using B
    obtain ⟨B1,E1⟩ := ih (4*a) (4*j) (by omega) B0
    cases t : p7SealFeedPrefix (4*a) (4*j) U++R with
    | nil =>
      have q := congrArg List.length t
      simp only [List.length_append,List.length_nil] at q
      have z : R.length=0 := by omega
      exact (HR (List.length_eq_zero_iff.mp z)).elim
    | cons h T =>
      constructor
      · change ClockBudget j ((2*(a+x)+1+j)::(p7SealFeedPrefix (4*a) (4*j) U++R))
        rw [t]
        exact ⟨by omega,by omega,by simpa only [t] using B1⟩
      · simp only [p7SealFeedPrefix,List.cons_append,Nat.mul_zero,Nat.add_zero,List.length_cons]
        rw [t]
        change (2*(a+x)+1+j-j)::clockSweep (4*j) (h::T)=_
        rw [Nat.add_sub_cancel,←t,E1,H4]

/-- The recovered twelve-word packet can pay all later peel and seal
    charges once the seven inherited widths are in affine normal form. -/
theorem p7SealRightFullCertificate (P a : Nat) (U : List Nat) (HL : U.length=7) (HP : 1≤P) :
    let j := 16*P-2
    ClockBudget j (p7SealFeedPrefix a j U++p7SealRightEnd P) ∧
      clockSweep j (p7SealFeedPrefix a j U++p7SealRightEnd P)=
      p7SealFeedPrefix a 0 U++p7SealRightEndSpent P := by
  let j := 16*P-2
  have E : j*4^U.length=262144*P-32768 := by
    rw [HL,show (4:Nat)^7=16384 by decide]
    dsimp [j]
    omega
  have B := p7SealRightEndCertificate P HP
  have H := p7SealFeedPrefixCert a j U (p7SealRightEnd P) (by simp [p7SealRightEnd]) (by dsimp [j]; omega)
    (by simpa only [E] using B.1)
  exact ⟨H.1,by rw [H.2,E,B.2]⟩

#print axioms p7SealRightFullCertificate
/-- A list ending in two distinct retained positions gives both
    the final pair and the earlier generated donor words. -/
private theorem p7PeelSplitLast (V : List Nat) (g l p q : Nat) (R : List Nat)
    (h : p::q::R=V++[g,l]) :
    peelEnd p q R=(g,l) ∧ peelDonors p q R=V.map (fun x => 2*x+1) := by
  induction V generalizing p q R with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  | cons a V ih =>
    cases R with
    | nil =>
      have L := congrArg List.length h
      simp only [List.length_append,List.length_cons,List.length_nil] at L
      omega
    | cons b R =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,gH⟩ := h
      obtain ⟨E,F⟩ := ih q b R gH
      exact ⟨E,by simpa only [peelDonors,List.map_cons] using congrArg (fun L => (2*p+1)::L) F⟩

/-- After the recovered frame, each inherited old word pays exactly
    four times its original power-of-four place value. -/
theorem p7InheritedDebits (s g l p q : Nat) (U R : List Nat) (Hs : 16≤s)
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

#print axioms p7InheritedDebits
