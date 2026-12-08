import CanonicalD2LowReserve5
namespace BB6.H452
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
private theorem arcPow_pos (xs : List Nat) : 1≤arcPow xs :=
  Nat.one_le_pow _ _ (by decide)
private theorem p6PowLinear (k : Nat) : k+1≤4^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega


private theorem p6TallChainLeftOdd (k p q : Nat) (T U : List Nat)
    (J : U.length=k) (A : P6PrefixBudget 88 U) (P : 36≤p) :
    ∃ b c R, 36≤b ∧ (0<k → 35≤c) ∧ R.length=k+T.length ∧
      p6TallChainLeft k p (2*q+2) (phase6OddSuffix T) U =
        (.O,2)::(.W,2*b+5)::(.O,1)::(.W,2*c+4)::phase6OddSuffix R ∧
      p6GeneratedWidths k p q T U=(2*b+1)::(2*c+3)::R.map (fun v => 2*v+3) := by
  induction k generalizing p q T U with
  | zero =>
    have H := List.length_eq_zero_iff.mp J
    subst U
    exact ⟨p,q,T,P,by omega,by simp,rfl,rfl⟩
  | succ k ih =>
    cases U with
    | nil => simp at J
    | cons h U =>
      have E : U.length=k := by simpa using J
      have W : 88+1≤h := A.2.1
      have C : P6PrefixBudget 88 (p6PrefixDebit 48 U) :=
        p6PrefixBudgetDebit 48 88 U (by decide)
          (p6PrefixBudgetMono (48+88) (4*88) U (by decide) A.2.2)
      have V : (p6PrefixDebit 48 U).length=k := by simp [E]
      obtain ⟨b,c,R,H,Z,L,F,HW⟩ := ih ((h-17)/2) (p-1) (q::T) (p6PrefixDebit 48 U) V C (by omega)
      refine ⟨b,c,R,H,?_,by simp only [List.length_cons] at L; omega,?_,HW⟩
      · intro _
        cases k with
        | zero =>
          have w := List.length_eq_zero_iff.mp V
          rw [w] at F
          have j : 2*c+4=2*(p-1)+4 := by
            simp only [p6TallChainLeft,List.cons.injEq,Prod.mk.injEq] at F
            have K := F.2.2.2.1.1
            omega
          omega
        | succ k => exact Z (by omega)
      · change p6TallChainLeft k ((h-17)/2) (2*p) (phase6OddSuffix (q::T)) (p6PrefixDebit 48 U)=_
        rwa [show 2*p=2*(p-1)+2 by omega]


/-- After at least two generated rails the two head coordinates
are funded by the incoming packet, not by the starting fuel. -/
theorem h452P6TallChainLeftOddAfterFirst (k p q : Nat) (T U : List Nat)
    (J : U.length=k) (A : P6PrefixBudget 88 U) (P : 1≤p) (K : 2≤k) :
    ∃ b c R, 36≤b ∧ 35≤c ∧ R.length=k+T.length ∧
      p6TallChainLeft k p (2*q+2) (phase6OddSuffix T) U =
        (.O,2)::(.W,2*b+5)::(.O,1)::(.W,2*c+4)::phase6OddSuffix R ∧
      p6GeneratedWidths k p q T U=(2*b+1)::(2*c+3)::R.map (fun v => 2*v+3) := by
  cases k with
  | zero => omega
  | succ k =>
    cases U with
    | nil => simp at J
    | cons h U =>
      have E : U.length=k := by simpa using J
      have W : 88+1≤h := A.2.1
      have C : P6PrefixBudget 88 (p6PrefixDebit 48 U) :=
        p6PrefixBudgetDebit 48 88 U (by decide)
          (p6PrefixBudgetMono (48+88) (4*88) U (by decide) A.2.2)
      have V : (p6PrefixDebit 48 U).length=k := by simp [E]
      obtain ⟨b,c,R,H,Z,L,F,HW⟩ := p6TallChainLeftOdd k ((h-17)/2) (p-1) (q::T)
        (p6PrefixDebit 48 U) V C (by omega)
      refine ⟨b,c,R,H,Z (by omega),by simp only [List.length_cons] at L; omega,?_,HW⟩
      change p6TallChainLeft k ((h-17)/2) (2*p) (phase6OddSuffix (q::T)) (p6PrefixDebit 48 U)=_
      rwa [show 2*p=2*(p-1)+2 by omega]
#print axioms h452P6TallChainLeftOddAfterFirst

theorem bP6LiftedToResetWeak {n : Nat} (p q a b c d u v : Nat) (U V T : List Nat)
    (P : 1≤p) (H : U≠[]) (Klen : 2≤U.length) (A : P6PrefixBudget 88 U)
    (B : ClockBudget (p6TriadCharge U.length) V)
    (S : clockSweep (p6TriadCharge U.length) V=
      [2*d+129,2*c+133,2*b+525,2*a+2103,233,2*u+4991,251113,2*v+1])
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,2*p+5)::(.O,1)::(.W,2*q+4)::phase6OddSuffix T,
      oddRelayFeed (U++V)⟩) :
    ∃ e f xs, xs.length=U.length+T.length ∧
      (2*e+59)::(2*f+73)::xs.map (fun v => 2*v+3)=p6GeneratedWidths U.length p q T U ∧
      MacroAt (n+(p6TriadChainTime U.length 8+1380741+18*xs.length))
        ⟨.mBR,passWidthStack (phase6ResetWords u (v+7105) a b c d e f xs) passBase,[(.O,0)]⟩ := by
  have V8 : V.length=8 := by
    have H := clockSweep_length (p6TriadCharge U.length) V
    rw [S] at H
    exact H.symm
  have W : 0<U.length := by cases U <;> simp_all
  have G := bP6TallChain p (2*q+2) (phase6OddSuffix T) U V (by omega)
    (p6PrefixBudgetMono 16 88 U (by decide) A) B (by simpa only [Nat.add_assoc] using h)
  obtain ⟨j,k,xs,J,K,X,E,Hw⟩ := h452P6TallChainLeftOddAfterFirst U.length p q T U rfl A P Klen
  have K0 := K
  rw [V8,S,E] at G
  let L := (.W,2*j+5)::(.O,1)::(.W,2*k+4)::phase6OddSuffix xs
  have L1 := bP6SealLift (d+64) (2*c+133) L [2*b+525,2*a+2103,233,2*u+4991,251113,2*v+1] (by
    simpa only [L,Nat.mul_add,Nat.add_assoc,show (2:Nat)*64+1=129 by decide] using G)
  have L2 := bP6SealLift (c+66) (2*b+525) ((.W,2*d+129)::(.O,1)::L)
    [2*a+2103,233,2*u+4991,251113,2*v+1] (by
     simpa only [Nat.mul_add,Nat.add_assoc,show (2:Nat)*64+1=129 by decide,
       show (2:Nat)*66+1=133 by decide] using L1)
  let e := j-29
  let f := k-35
  have A1 : 2*e+63=2*j+5 := by dsimp [e]; omega
  have A2 : 2*f+74=2*k+4 := by dsimp [f]; omega
  have F := bP6LastTallToReset u v a b c d e f xs (by
    simpa only [phase6BeforeSmall,L,A1,A2,Nat.mul_add,Nat.add_assoc,
      show (2:Nat)*66+1=133 by decide] using L2)
  have E1 : 2*e+59=2*j+1 := by dsimp [e]; omega
  have E2 : 2*f+73=2*k+3 := by dsimp [f]; omega
  refine ⟨e,f,xs,X,by rw [E1,E2,Hw],?_⟩
  have Kt : n+p6TriadChainTime U.length 8+7+7+(1380727+18*xs.length)=
      n+(p6TriadChainTime U.length 8+1380741+18*xs.length) := by omega
  simp only [Nat.add_assoc] at Kt F
  rw [Kt] at F
  simpa only [Nat.add_assoc] using F


theorem bP6RestartClosedWeak {n : Nat}
    (a p q j u v r s c d : Nat) (xs U V : List Nat)
    (I : P6InsertBudget p q xs)
    (B : ClockBudget (peelCharge 46 xs.length) [2*a+1,9])
    (J : 1≤j) (H : U≠[]) (Klen : 2≤U.length) (A : P6PrefixBudget 88 U)
    (C : ClockBudget (p6TriadCharge U.length) V)
    (Q : 2≤(peelEnd p q xs).2)
    (F : ((2*(peelEnd p q xs).1+1)-10)::
         (debitPrefix 46 (peelDonors p q xs).reverse ++ clockSweep (48*arcPow xs-2) [2*a+1,9]) =
          (2*j+5)::(U++V))
    (S : clockSweep (p6TriadCharge U.length) V=
      [2*d+129,2*c+133,2*s+525,2*r+2103,233,2*u+4991,251113,2*v+1])
    (h : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
        peelLeft [(.Z,1),(.W,1),(.O,1)] xs,[(.O,0)]⟩) :
    ∃ e f ys, ys.length=U.length ∧
      (2*e+59)::(2*f+73)::ys.map (fun v => 2*v+3)=
        p6GeneratedWidths U.length j ((peelEnd p q xs).2-2) [] U ∧
      MacroAt (n+((3456*arcPow xs+38-xs.length)+p6TriadChainTime U.length 8+1380748+18*U.length))
        ⟨.mBR,passWidthStack (phase6ResetWords u (v+7105) r s c d e f ys) passBase,[(.O,0)]⟩ := by
  let z := (peelEnd p q xs).2-2
  have E : 2*(peelEnd p q xs).2=2*z+4 := by dsimp [z]; omega
  have R := bP6RestartToSeal a p q xs I B h
  rw [F,E] at R
  cases X : U++V with
  | nil => have Y := List.append_eq_nil_iff.mp X; exact (H Y.1).elim
  | cons g G =>
    have R1 := bP6SealLift (j+2) g ((.W,2*z+4)::phase6OddSuffix []) G (by
      simpa only [X,phase6OddSuffix,Nat.mul_add,Nat.add_assoc] using R)
    have R2 : MacroAt (n+(3456*arcPow xs+38-xs.length)+7)
      ⟨.mBR,(.O,2)::(.W,2*j+5)::(.O,1)::(.W,2*z+4)::phase6OddSuffix [],
       oddRelayFeed (U++V)⟩ := by
      simpa only [X,Nat.mul_add,Nat.add_assoc] using R1
    obtain ⟨e,f,ys,l,g0,N⟩ := bP6LiftedToResetWeak j z r s c d u v U V [] J H Klen A C S R2
    have l0 : ys.length=U.length := by simpa using l
    refine ⟨e,f,ys,l0,g0,?_⟩
    rw [l0] at N
    have Kt : n+(3456*arcPow xs+38-xs.length)+7+(p6TriadChainTime U.length 8+1380741+18*U.length)=
        n+((3456*arcPow xs+38-xs.length)+p6TriadChainTime U.length 8+1380748+18*U.length) := by omega
    rwa [Kt] at N


private theorem p6GeoPow (U : List Nat) :
    ∀ f x y g l, arcPow (p6GeoPeel (arcPow U) f x y g l U)=4096*arcPow U := by
  intro f x y g l
  change 4^(p6GeoPeel (arcPow U) f x y g l U).length=_
  have L : (p6GeoPeel (arcPow U) f x y g l U).length=U.length+6 := by
    simp [p6GeoPeel,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  rw [L,Nat.pow_add,show (4:Nat)^6=4096 by decide,Nat.mul_comm]
  rfl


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


theorem dFourClosedPass6GeoLowWeak {n : Nat} (f x y g l : Nat) (U : List Nat)
    (HF : 4≤f) (HU : U≠[]) (Klen : 2≤U.length)
    (HInner : P6PrefixBudget 88 (p6GeoFeedPrefix (16*f-24) U))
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
  obtain ⟨e,e',ys,Q,Hw,Y⟩ := bP6RestartClosedWeak a p q j (65536*P-17500)
      (524288*P-131072) (20480*P-699) (1024*P-147)
      (4*((16*f-32)*P)+x-34) ((16*f-32)*P+y-56) W A V
      (p6GeoInsertBudgetLow f x y g l U HP HF) B0 (by dsimp [j]; omega) NA (by rwa [LA])
      HInner CJ (by rw [F]; omega) SX
      (by rw [LC]; simpa only [V,p6GeoSpent,E] using V0) H0
  have T := p6GeoOrdinaryTime U W.length LW
  rw [PW,LA,T] at Y
  rw [LA,F] at Hw
  exact ⟨e,e',ys,LA ▸ Q,Hw,Y⟩


theorem dFourClosedPass6ExactLowWeak {n : Nat} (f x y g l : Nat) (U : List Nat)
    (HF : 4≤f) (HU : U≠[]) (Klen : 2≤U.length)
    (HInner : P6PrefixBudget 88 (p6GeoFeedPrefix (16*f-24) U))
    (h : MacroAt n
      ⟨.mBR,passWidthStack
        ((262144*arcPow U+185577)::(196608*arcPow U-46393)::(16384*arcPow U-3863)::
          (45056*arcPow U-319)::(3072*arcPow U-25)::geoWidths (2*f) ((x::y::U.reverse)++[g,l]))
        passBase,[(.O,0)]⟩) :
    MacroAt (n+(4608*(4096*arcPow U)+6*(U.length+5)-3337842))
      ⟨.mBR,passWidthStack
        ([1048576*arcPow U-185439,231937,131072*arcPow U-34803,40960*arcPow U-317,2048*arcPow U-25] ++
          geoWidths (2*f-4) ((x::y::U.reverse)++[g,l])) passBase,[(.O,0)]⟩ := by
  obtain ⟨e,e',R,_,Hw,H⟩ := dFourClosedPass6GeoLowWeak f x y g l U HF HU Klen HInner h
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


theorem dFourClosedPasses16LowWeak {n : Nat} (f x y z u v t : Nat) (xs : List Nat)
    (hf : 12≤f) (hd : 4≤arcPow xs)
    (HS : ∀ (V : List Nat) (g l : Nat), z::u::v::t::xs=V.reverse++[g,l] →
      P6PrefixBudget 88 (p6GeoFeedPrefix (16*(f-8)-24) V))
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
  have N := dFourClosedPass6ExactLowWeak F (x+1) y g l U (by dsimp [F]; omega) NU (by omega) (HS U g l E) H0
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


theorem dFourClosedPasses17DeepLowWeak {n : Nat} (f x y z u v t a b c : Nat) (U : List Nat)
    (hf : 12≤f) (hd : 1≤U.length)
    (HS : ∀ (V : List Nat) (g l : Nat), z::u::v::t::a::b::c::U=V.reverse++[g,l] →
      P6PrefixBudget 88 (p6GeoFeedPrefix (16*(f-8)-24) V))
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
  have K := dFourClosedPasses16LowWeak f x y z u v t W hf HW HS h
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


#print axioms dFourClosedPasses17DeepLowWeak
end BB6.H452
