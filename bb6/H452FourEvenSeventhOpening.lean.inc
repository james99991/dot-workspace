/-- Run the ordinary initial prefix of the seventh sweep without
    assuming that the subsequent right-clock lane remains ordinary. -/
theorem bP7RestartPeelPrefix {n : Nat} (j a p q : Nat) (U : List Nat) (T : List (TokL × Nat))
    (I : p7PeelInsert j p q U)
    (B : ClockBudget (peelCharge j U.length) [2*a+1,9])
    (h : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::peelLeft T U,
         [(.O,0)]⟩) :
    MacroAt (n+((144*arcPow U+44)-U.length))
      (peelFrame (peelEnd p q U).1 (peelEnd p q U).2 T
        (debitPrefix 0 (peelDonors p q U).reverse++clockSweep (peelCharge 0 U.length) [2*a+1,9])) ∧
    ClockBudget j (debitPrefix 0 (peelDonors p q U).reverse++clockSweep (peelCharge 0 U.length) [2*a+1,9]) := by
  obtain ⟨H,_⟩ := bRestartPeel a p (q+1) (peelLeft T U)
    (by simpa only [Nat.mul_add,Nat.add_assoc] using h)
  obtain ⟨d,S,k,P,BC⟩ := mintP7Peel j U p q (2*a+1) [9] I B
  obtain ⟨J,_⟩ := P.run (n+188) T (by simpa only [peelFrame,corePack,Nat.mul_add,Nat.add_assoc] using H)
  have V := P.sweptWidths 0
  rw [p6SweepZero] at V
  obtain ⟨L0,K⟩ := P.lengthAndTime
  simp only [List.length_cons,List.length_nil,Nat.add_sub_cancel] at L0 K
  have LS : S.length=1+U.length := by omega
  rw [LS] at K
  simp only [Nat.pow_add,Nat.pow_zero,Nat.one_mul,show 4^1=4 by decide] at K
  change k+U.length+144=36*(4*arcPow U) at K
  have R : n+188+k=n+(144*arcPow U+44-U.length) := by
    rw [←Nat.mul_assoc] at K
    omega
  rw [R,V] at J
  rw [V] at BC
  exact ⟨J,BC⟩

#print axioms bP7RestartPeelPrefix
def p7NineWidths (r s a b c d e f g : Nat) : List Nat :=
    [r+7247,s+1811,a+452,b+113,c+28,d+6,e+1,f,g]

def p7NineRight (p q r s a b c d e : Nat) : List Nat :=
    [2*e+3,2*d+7,2*c+27,2*b+101,2*a+395,2*s+1577,2*r+6305,2*q+25217,100865,2*p+403459,2097153]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem p7NineRightEq (p q r s a b c d e f g : Nat) :
    debitPrefix 0 (peelDonors 115967 (q+28991) (p7NineWidths r s a b c d e f g)).reverse ++
      clockSweep (peelCharge 0 (p7NineWidths r s a b c d e f g).length) [2*(p+463872)+1,9] =
      p7NineRight p q r s a b c d e := by
  let L : List Nat := [2*e+3,2*d+13,2*c+57,2*b+227,2*a+905,2*s+3623,2*r+14495,2*q+57983,231935]
  have F : (peelDonors 115967 (q+28991) (p7NineWidths r s a b c d e f g)).reverse=L := by
    simp [p7NineWidths,peelDonors,L,Nat.mul_add,Nat.add_assoc]
  have G : peelCharge 0 (p7NineWidths r s a b c d e f g).length=524286 := by
    change peelCharge 0 9=524286
    rw [peelCharge_formula] <;> decide
  rw [F,G]
  have L1 : debitPrefix 0 L=[2*e+3,2*d+7,2*c+27,2*b+101,2*a+395,2*s+1577,2*r+6305,2*q+25217,100865] := by
    simp only [L,debitPrefix]
    have hd : 2*d+13-6=2*d+7 := Nat.add_sub_assoc (by decide : 6≤13) (2*d)
    have hc : 2*c+57-30=2*c+27 := Nat.add_sub_assoc (by decide : 30≤57) (2*c)
    have hb : 2*b+227-126=2*b+101 := Nat.add_sub_assoc (by decide : 126≤227) (2*b)
    have ha : 2*a+905-510=2*a+395 := Nat.add_sub_assoc (by decide : 510≤905) (2*a)
    have hs : 2*s+3623-2046=2*s+1577 := Nat.add_sub_assoc (by decide : 2046≤3623) (2*s)
    have hr : 2*r+14495-8190=2*r+6305 := Nat.add_sub_assoc (by decide : 8190≤14495) (2*r)
    have hq : 2*q+57983-32766=2*q+25217 := Nat.add_sub_assoc (by decide : 32766≤57983) (2*q)
    simp only [Nat.sub_zero,hd,hc,hb,ha,hs,hr,hq]
  have K : 2*(p+463872)+1=2*p+927745 := by omega
  have P : clockSweep 524286 [2*(p+463872)+1,9]=[2*p+403459,2097153] := by
    rw [K]
    have Q : ∀ a b j, clockSweep j [a,b]=[a-j,b+4*j] := by intros; rfl
    rw [Q,Nat.add_sub_assoc (by decide : 524286≤927745)]
  rw [L1,P]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The first nine peels of the seventh sweep, under an affine
    packet that does not inspect the carried left suffix. -/
theorem bP7FirstNinePeels {n : Nat} (p q r s a b c d e f g : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.W,2*p+927747)::(.Z,1)::(.W,231937)::(.Z,1)::(.W,2*q+57985)::
        (.Z,1)::(.W,2*r+14497)::(.Z,1)::(.W,2*s+3625)::(.Z,1)::(.W,2*a+907)::(.Z,1)::(.W,2*b+229)::
        (.Z,1)::(.W,2*c+59)::(.Z,1)::(.W,2*d+15)::(.Z,1)::(.W,2*e+5)::(.Z,1)::(.W,2*f+3)::(.Z,1)::
        (.W,2*g+3)::T,[(.O,0)]⟩) :
    MacroAt (n+37748771) (peelFrame f g T (p7NineRight p q r s a b c d e)) := by
  let U := p7NineWidths r s a b c d e f g
  have I : p7PeelInsert 0 115967 (q+28991) U := by
    simp only [U,p7NineWidths,p7PeelInsert,peelCharge_formula,List.length_cons,List.length_nil]
    refine ⟨by decide,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,True.intro⟩
  have C : ClockBudget (peelCharge 0 U.length) [2*(p+463872)+1,9] := by
    have H : peelCharge 0 U.length=524286 := by change peelCharge 0 9=524286; rw [peelCharge_formula] <;> decide
    rw [H]
    exact ⟨by omega,by omega,by change 9%2=1; decide⟩
  have R := (bP7RestartPeelPrefix 0 (p+463872) 115967 (q+28991) U T I C (by
    simp only [U,p7NineWidths,peelLeft,Nat.mul_add,Nat.add_assoc,
      show 2*463872+3=927747 by decide,show 2*115967+3=231937 by decide,
      show 2*28991+3=57985 by decide,show 2*7247+3=14497 by decide,
      show 2*1811+3=3625 by decide,show 2*452+3=907 by decide,show 2*113+3=229 by decide,
      show 2*28+3=59 by decide,show 2*6+3=15 by decide,show 2*1+3=5 by decide]
    exact h)).1
  rw [p7NineRightEq] at R
  have L9 : U.length=9 := rfl
  have Kt : 144*arcPow U+44-U.length=37748771 := by
    unfold arcPow
    rw [L9] <;> decide
  rw [Kt] at R
  exact R

#print axioms bP7FirstNinePeels
/-- The first depleted-clock detour after the nine ordinary peels
    is one tall core between two lifts and one seven-step return. -/
theorem bP7DoubleLiftCore {n : Nat} (p c d : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : ClockBudget 4 (c::d::R))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::T,oddRelayFeed ((2*p+5)::c::d::R)⟩) :
    ∃ b e S, clockSweep 4 (c::d::R)=(2*b+1)::(2*e+1)::S ∧ S.length=R.length ∧
      MacroAt (n+coreCount (R.length+1)+21)
        ⟨.mBR,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,2*p+4)::(.Z,0)::(.W,0)::T,
          oddRelayFeed ((2*e+1)::S)⟩ := by
  have H := bP6SealLift (p+2) c ((.W,0)::T) (d::R)
    (by simpa only [Nat.mul_add,Nat.add_assoc] using h)
  obtain ⟨b,e,S,E,L,J⟩ := bP6TallCore (2*p+3) c d R ((.O,1)::(.W,0)::T) B
    (by simpa only [Nat.mul_add,Nat.add_assoc] using H)
  have K := bP6ThirdTallReturn (p+1) b e T (corePack S)
    (by simpa only [Nat.mul_add,Nat.add_assoc] using J)
  have G := bP6SealLift b (2*e+1) ((.W,2*p+4)::(.Z,0)::(.W,0)::T) S
    (by simpa only [Nat.mul_add,Nat.add_assoc,oddRelayFeed,corePack] using K)
  have Y : n+7+coreCount (R.length+1)+7+7=n+coreCount (R.length+1)+21 := by omega
  simp only [Nat.add_assoc] at Y G
  rw [Y] at G
  exact ⟨b,e,S,E,L,by simpa only [Nat.add_assoc] using G⟩

#print axioms bP7DoubleLiftCore
private theorem p7AddBudgetWord (j b v c : Nat) (R : List Nat)
    (Hj : j+1≤b) (Ho : b%2=1) (H : ClockBudget (4*j) (c::R)) :
    ClockBudget j ((2*v+b)::c::R) := by
  exact ⟨by omega,by omega,H⟩

private theorem p7NineClockBudget (p q r s a b c d : Nat) :
    ClockBudget 4 [2*d+7,2*c+27,2*b+101,2*a+395,2*s+1577,2*r+6305,2*q+25217,100865,2*p+403459,2097153] := by
  apply p7AddBudgetWord 4 7 d <;> try decide
  apply p7AddBudgetWord 16 27 c <;> try decide
  apply p7AddBudgetWord 64 101 b <;> try decide
  apply p7AddBudgetWord 256 395 a <;> try decide
  apply p7AddBudgetWord 1024 1577 s <;> try decide
  apply p7AddBudgetWord 4096 6305 r <;> try decide
  apply p7AddBudgetWord 16384 25217 q <;> try decide
  have B : ClockBudget 262144 [2*p+403459,2097153] :=
    p7AddBudgetWord 262144 403459 p 2097153 [] (by decide) (by decide) (by change 2097153%2=1; decide)
  exact ⟨by decide,by decide,B⟩

set_option maxRecDepth 32768 in
/-- Reach the next tall frame after the first nine peels. The narrow
    front word is lifted, one tall core runs, and the next word is lifted. -/
theorem bP7AfterNineToSecondLift {n : Nat} (p q r s a b c d e f g : Nat)
    (T : List (TokL × Nat))
    (he : 1≤e)
    (h : MacroAt n (peelFrame f g T (p7NineRight p q r s a b c d e))) :
    let V := [2*b+101,2*a+395,2*s+1577,2*r+6305,2*q+25217,100865,2*p+403459,2097153]
    ∃ B C S, clockSweep 4 ((2*d+7)::(2*c+27)::V)=(2*B+1)::(2*C+1)::S ∧ S.length=8 ∧
      MacroAt (n+18874370)
        ⟨.mBR,(.O,2)::(.W,2*B+1)::(.O,1)::(.W,2*e+2)::(.Z,0)::(.W,0)::
          (.Z,0)::(.W,2*f+1)::(.O,0)::(.W,2*g+2)::T,
          oddRelayFeed ((2*C+1)::S)⟩ := by
  let V := [2*b+101,2*a+395,2*s+1577,2*r+6305,2*q+25217,100865,2*p+403459,2097153]
  let L : List (TokL × Nat) := (.Z,0)::(.W,2*f+1)::(.O,0)::(.W,2*g+2)::T
  have B : ClockBudget 4 ((2*d+7)::(2*c+27)::V) := p7NineClockBudget p q r s a b c d
  have J : 2*e+3=2*(e-1)+5 := by omega
  obtain ⟨B,C,S,E,F,H⟩ := bP7DoubleLiftCore (e-1) (2*d+7) (2*c+27) V L B
    (by simpa only [peelFrame,p7NineRight,oddRelayFeed,corePack,V,L,J] using h)
  have Cv : coreCount (V.length+1)=18874349 := by change coreCount 9=18874349; decide
  have Ct : n+coreCount (V.length+1)+21=n+18874370 := by
    calc
      _ = n+(18874349+21) := by rw [Cv,Nat.add_assoc]
      _ = _ := congrArg (n+·) (show (18874349:Nat)+21=18874370 by decide)
  rw [Ct,show 2*(e-1)+4=2*e+2 by omega] at H
  exact ⟨B,C,S,E,F,H⟩

#print axioms bP7AfterNineToSecondLift
/-- Two tall cores followed by two lifts, used in the fixed
    opening of the seventh sweep before the narrow-word detour. -/
theorem bP7DuoTwoLifts {n : Nat} (p q c d e : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : ClockBudget 8 (c::d::e::R))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,2*p+5)::(.O,1)::(.W,q+2)::T,oddRelayFeed (c::d::e::R)⟩) :
    ∃ a b f S, clockSweep 8 (c::d::e::R)=(2*a+1)::(2*b+1)::f::S ∧ S.length=R.length ∧
      MacroAt (n+(2*coreCount (R.length+2)+46))
        ⟨.mBR,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,2*p+3)::
          (.O,1)::(.W,0)::(.Z,0)::(.W,q)::T,oddRelayFeed (f::S)⟩ := by
  have H := bP6TallDuo p q c d (e::R) T B h
  have W := clockBudgetSweep 8 0 (c::d::e::R) (by decide) B
  have L := clockSweep_length 8 (c::d::e::R)
  cases E : clockSweep 8 (c::d::e::R) with
  | nil => rw [E] at L; simp at L
  | cons u S =>
    rw [E] at W L H
    obtain ⟨a,rfl⟩ := p6OddHead 0 u S W
    cases S with
    | nil => simp at L
    | cons v S =>
      obtain ⟨b,rfl⟩ := p6OddHead 0 v S W.2.2
      cases S with
      | nil => simp at L
      | cons f S =>
        have G := bP6SealLift a (2*b+1) ((.W,2*p+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,q)::T) (f::S) H
        have J := bP6SealLift b f
          ((.W,2*a+1)::(.O,1)::(.W,2*p+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,q)::T) S G
        have Tm : (n+(2*coreCount ((e::R).length+1)+32))+7+7=n+(2*coreCount (R.length+2)+46) := by
          simp only [List.length_cons]
          have P : R.length+1+1=R.length+2 := by omega
          rw [P] <;> omega
        rw [Tm] at J
        exact ⟨a,b,f,S,rfl,by simpa using L,J⟩

#print axioms bP7DuoTwoLifts
def p7SecondLiftClock (p q r s a b c : Nat) : List Nat :=
    [2*c+11,2*b+37,2*a+139,2*s+553,2*r+2209,2*q+8833,35329,2*p+141315,3145729]

def p7MiddleLiftsClock (p q r s a : Nat) : List Nat :=
    [2*a+11,2*s+41,2*r+161,2*q+641,2561,2*p+10243,3670017]

def p7NarrowClock (p q r s : Nat) : List Nat :=
    [2*s+9,2*r+33,2*q+129,513,2*p+2051,3702785]

private theorem p7MiddleCons {a b : Nat} {U V : List Nat} (h : a=b) (k : U=V) :
    a::U=b::V := by cases h; cases k; rfl

private theorem p7SecondLiftClockEq (p q r s a b c d : Nat) :
    clockSweep 4 ((2*d+7)::(2*c+27)::[2*b+101,2*a+395,2*s+1577,2*r+6305,2*q+25217,100865,2*p+403459,2097153]) = (2*d+3)::p7SecondLiftClock p q r s a b c := by
  change [(2*d+7)-4,(2*c+27)-16,(2*b+101)-64,(2*a+395)-256,(2*s+1577)-1024,(2*r+6305)-4096,(2*q+25217)-16384,(100865)-65536,(2*p+403459)-262144,(2097153)+1048576]=[2*d+3,2*c+11,2*b+37,2*a+139,2*s+553,2*r+2209,2*q+8833,35329,2*p+141315,3145729]
  exact p7MiddleCons (show (2*d+7)-4=2*d+3 by omega) (p7MiddleCons (show (2*c+27)-16=2*c+11 by omega) (p7MiddleCons (show (2*b+101)-64=2*b+37 by omega) (p7MiddleCons (show (2*a+395)-256=2*a+139 by omega) (p7MiddleCons (show (2*s+1577)-1024=2*s+553 by omega) (p7MiddleCons (show (2*r+6305)-4096=2*r+2209 by omega) (p7MiddleCons (show (2*q+25217)-16384=2*q+8833 by omega) (p7MiddleCons (show (100865)-65536=35329 by omega) (p7MiddleCons (show (2*p+403459)-262144=2*p+141315 by omega) (p7MiddleCons (show (2097153)+1048576=3145729 by omega) (rfl))))))))))

private theorem p7SecondLiftDebit (p q r s a b c : Nat) :
    clockSweep 8 (p7SecondLiftClock p q r s a b c) = (2*c+3)::(2*b+5)::p7MiddleLiftsClock p q r s a := by
  change [(2*c+11)-8,(2*b+37)-32,(2*a+139)-128,(2*s+553)-512,(2*r+2209)-2048,(2*q+8833)-8192,(35329)-32768,(2*p+141315)-131072,(3145729)+524288]=[2*c+3,2*b+5,2*a+11,2*s+41,2*r+161,2*q+641,2561,2*p+10243,3670017]
  exact p7MiddleCons (show (2*c+11)-8=2*c+3 by omega) (p7MiddleCons (show (2*b+37)-32=2*b+5 by omega) (p7MiddleCons (show (2*a+139)-128=2*a+11 by omega) (p7MiddleCons (show (2*s+553)-512=2*s+41 by omega) (p7MiddleCons (show (2*r+2209)-2048=2*r+161 by omega) (p7MiddleCons (show (2*q+8833)-8192=2*q+641 by omega) (p7MiddleCons (show (35329)-32768=2561 by omega) (p7MiddleCons (show (2*p+141315)-131072=2*p+10243 by omega) (p7MiddleCons (show (3145729)+524288=3670017 by omega) (rfl)))))))))

private theorem p7MiddleLiftsDebit (p q r s a : Nat) :
    clockSweep 8 (p7MiddleLiftsClock p q r s a) = (2*a+3)::p7NarrowClock p q r s := by
  change [(2*a+11)-8,(2*s+41)-32,(2*r+161)-128,(2*q+641)-512,(2561)-2048,(2*p+10243)-8192,(3670017)+32768]=[2*a+3,2*s+9,2*r+33,2*q+129,513,2*p+2051,3702785]
  exact p7MiddleCons (show (2*a+11)-8=2*a+3 by omega) (p7MiddleCons (show (2*s+41)-32=2*s+9 by omega) (p7MiddleCons (show (2*r+161)-128=2*r+33 by omega) (p7MiddleCons (show (2*q+641)-512=2*q+129 by omega) (p7MiddleCons (show (2561)-2048=513 by omega) (p7MiddleCons (show (2*p+10243)-8192=2*p+2051 by omega) (p7MiddleCons (show (3670017)+32768=3702785 by omega) (rfl)))))))

private theorem p7NarrowDebit (p q r s : Nat) :
    clockSweep 8 (p7NarrowClock p q r s) = [2*s+1,2*r+1,2*q+1,1,2*p+3,3710977] := by
  change [(2*s+9)-8,(2*r+33)-32,(2*q+129)-128,(513)-512,(2*p+2051)-2048,(3702785)+8192]=[2*s+1,2*r+1,2*q+1,1,2*p+3,3710977]
  exact p7MiddleCons (show (2*s+9)-8=2*s+1 by omega) (p7MiddleCons (show (2*r+33)-32=2*r+1 by omega) (p7MiddleCons (show (2*q+129)-128=2*q+1 by omega) (p7MiddleCons (show (513)-512=1 by omega) (p7MiddleCons (show (2*p+2051)-2048=2*p+3 by omega) (p7MiddleCons (show (3702785)+8192=3710977 by omega) (rfl))))))

private theorem p7SecondLiftBudget (p q r s a b c : Nat) :
    ClockBudget 8 (p7SecondLiftClock p q r s a b c) := by
  unfold p7SecondLiftClock
  apply p7AddBudgetWord 8 11 c <;> try decide
  apply p7AddBudgetWord 32 37 b <;> try decide
  apply p7AddBudgetWord 128 139 a <;> try decide
  apply p7AddBudgetWord 512 553 s <;> try decide
  apply p7AddBudgetWord 2048 2209 r <;> try decide
  apply p7AddBudgetWord 8192 8833 q <;> try decide
  have B : ClockBudget 131072 [2*p+141315,3145729] :=
    p7AddBudgetWord 131072 141315 p 3145729 [] (by decide) (by decide) (by change 3145729%2=1; decide)
  exact ⟨by decide,by decide,B⟩

private theorem p7MiddleLiftsBudget (p q r s a : Nat) :
    ClockBudget 8 (p7MiddleLiftsClock p q r s a) := by
  unfold p7MiddleLiftsClock
  apply p7AddBudgetWord 8 11 a <;> try decide
  apply p7AddBudgetWord 32 41 s <;> try decide
  apply p7AddBudgetWord 128 161 r <;> try decide
  apply p7AddBudgetWord 512 641 q <;> try decide
  have B : ClockBudget 8192 [2*p+10243,3670017] :=
    p7AddBudgetWord 8192 10243 p 3670017 [] (by decide) (by decide) (by change 3670017%2=1; decide)
  exact ⟨by decide,by decide,B⟩

private theorem p7NarrowBudget (p q r s : Nat) :
    ClockBudget 8 (p7NarrowClock p q r s) := by
  unfold p7NarrowClock
  apply p7AddBudgetWord 8 9 s <;> try decide
  apply p7AddBudgetWord 32 33 r <;> try decide
  apply p7AddBudgetWord 128 129 q <;> try decide
  have B : ClockBudget 2048 [2*p+2051,3702785] :=
    p7AddBudgetWord 2048 2051 p 3702785 [] (by decide) (by decide) (by change 3702785%2=1; decide)
  exact ⟨by decide,by decide,B⟩

set_option maxRecDepth 8192 in
/-- Reach the narrow right word from the exact post-nine-peel packet,
    without assuming any shape for the carried left suffix. -/
theorem bP7AfterNineToNarrow {n : Nat} (p q r s a b c d e f g : Nat)
    (T : List (TokL × Nat)) (hd : 1≤d) (ha : 1≤a) (he : 1≤e)
    (h : MacroAt n (peelFrame f g T (p7NineRight p q r s a b c d e))) :
    MacroAt (n+29048837)
      ⟨.mBR,(.O,2)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*c+1)::
        (.O,1)::(.W,2*d+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*e)::(.Z,0)::(.W,0)::
        (.Z,0)::(.W,2*f+1)::(.O,0)::(.W,2*g+2)::T,
        oddRelayFeed [2*s+1,2*r+1,2*q+1,1,2*p+3,3710977]⟩ := by
  obtain ⟨B,C,S,E,F,H⟩ := bP7AfterNineToSecondLift p q r s a b c d e f g T he h
  rw [p7SecondLiftClockEq] at E
  obtain ⟨B0,E⟩ := List.cons.inj E
  obtain ⟨C0,rfl⟩ := List.cons.inj E
  let L : List (TokL × Nat) := (.Z,0)::(.W,0)::(.Z,0)::(.W,2*f+1)::(.O,0)::(.W,2*g+2)::T
  let R : List Nat := [2*s+553,2*r+2209,2*q+8833,35329,2*p+141315,3145729]
  have K : 2*(d-1)+5=2*d+3 := by omega
  obtain ⟨X,Y,z,U,E2,_,H2⟩ := bP7DuoTwoLifts (d-1) (2*e) (2*c+11) (2*b+37) (2*a+139) R L
    (p7SecondLiftBudget p q r s a b c) (by simpa only [L,K,B0,C0] using H)
  rw [show (2*c+11)::(2*b+37)::(2*a+139)::R=p7SecondLiftClock p q r s a b c by rfl,
    p7SecondLiftDebit] at E2
  obtain ⟨X0,E2⟩ := List.cons.inj E2
  obtain ⟨Y0,E2⟩ := List.cons.inj E2
  obtain ⟨rfl,rfl⟩ := List.cons.inj E2
  let M : List (TokL × Nat) := (.O,1)::(.W,2*d+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*e)::L
  let R2 : List Nat := [2*r+161,2*q+641,2561,2*p+10243,3670017]
  have K2 : 2*(d-1)+3=2*d+1 := by omega
  have H3 := bP6TallDuo b (2*c+1) (2*a+11) (2*s+41) R2 M
    (p7MiddleLiftsBudget p q r s a) (by
      simpa only [p7MiddleLiftsClock,M,R2,K2,←X0,←Y0,Nat.add_assoc] using H2)
  rw [show (2*a+11)::(2*s+41)::R2=p7MiddleLiftsClock p q r s a by rfl,
    p7MiddleLiftsDebit] at H3
  have J : 2*(a+1)+1=2*a+3 := by omega
  have H4 := bP6SealLift (a+1) (2*s+9)
    ((.W,2*b+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*c+1)::M)
    [2*r+33,2*q+129,513,2*p+2051,3702785]
    (by simpa only [J,p7NarrowClock] using H3)
  let N : List (TokL × Nat) := (.O,1)::(.W,0)::(.Z,0)::(.W,2*c+1)::M
  -- The second lift exposes the old head; it still has its narrow separator.
  have K3 : 2*(a-1)+5=2*a+3 := by omega
  let R3 : List Nat := [2*q+129,513,2*p+2051,3702785]
  have H5 := bP6TallDuo (a-1) (2*b+1) (2*s+9) (2*r+33) R3 N
    (p7NarrowBudget p q r s) (by simpa only [N,R3,J,K3] using H4)
  rw [show (2*s+9)::(2*r+33)::R3=p7NarrowClock p q r s by rfl,p7NarrowDebit] at H5
  -- Output includes the two old narrow separator words.
  have Ti : 18874370+(2*coreCount (R.length+2)+46)=28311562 := by
    change 18874370+(2*coreCount 8+46)=28311562
    decide
  have C2 : 2*coreCount (R2.length+1)+32=589818 := by
    change 2*coreCount 6+32=589818
    decide
  have C3 : 2*coreCount (R3.length+1)+32=147450 := by
    change 2*coreCount 5+32=147450
    decide
  rw [Ti,C2,C3,show n+28311562+589818+7+147450=n+29048837 by omega,
    show 2*(a-1)+3=2*a+1 by omega] at H5
  exact H5

#print axioms bP7AfterNineToNarrow
/-- Resolve the W2 right-lane diversion in the seventh sweep. -/
theorem bP7NarrowRightToTwo {n : Nat} (a b c d e f g : Nat) (T : List (TokL × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*c+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩) :
    MacroAt (n+166) ⟨.mBR,(.O,2)::(.W,2*e+9)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*f+5)::(.O,1)::(.W,2*g+15)::[]⟩ := by
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.W,2*c+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.Z,0)::(.W,2*c+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mBR,(.O,3)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.Z,0)::(.W,2*c+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.W,2*c+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*c+8)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*c+8)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.Z,0)::(.O,0)::(.W,2*d+7)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*d+7)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.W,2*d+7)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.Z,0)::(.W,2*d+7)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.Z,0)::(.W,2*d+7)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.W,2*d+7)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mAR,(.O,0)::(.W,2*d+8)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,1)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h11 (by core_step)
  have h13 : MacroAt (n+13) ⟨.mFL,(.O,0)::(.W,2*d+8)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.Z,0)::(.O,0)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h12 (by core_step)
  have h14 : MacroAt (n+14) ⟨.mBR,(.O,2)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h13 (by core_step)
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h14 (by core_step)
  have h16 : MacroAt (n+16) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.Z,0)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h15 (by core_step)
  have h17 : MacroAt (n+17) ⟨.mBR,(.O,3)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.Z,0)::(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h16 (by core_step)
  have h18 : MacroAt (n+18) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.W,2*e+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h17 (by core_step)
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,2*e+8)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,1)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h18 (by core_step)
  have h20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.W,2*e+8)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h19 (by core_step)
  have h21 : MacroAt (n+21) ⟨.mBR,(.O,2)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h20 (by core_step)
  have h22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h21 (by core_step)
  have h23 : MacroAt (n+23) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.Z,0)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h22 (by core_step)
  have h24 : MacroAt (n+24) ⟨.mBR,(.O,3)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h23 (by core_step)
  have h25 : MacroAt (n+25) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.W,1)::(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h24 (by core_step)
  have h26 : MacroAt (n+26) ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,1)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h25 (by core_step)
  have h27 : MacroAt (n+27) ⟨.mFL,(.O,0)::(.W,2)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.Z,0)::(.O,0)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h26 (by core_step)
  have h28 : MacroAt (n+28) ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h27 (by core_step)
  have h29 : MacroAt (n+29) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h28 (by core_step)
  have h30 : MacroAt (n+30) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.Z,0)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h29 (by core_step)
  have h31 : MacroAt (n+31) ⟨.mBR,(.O,3)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.Z,0)::(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h30 (by core_step)
  have h32 : MacroAt (n+32) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.W,2*f+7)::(.O,1)::(.W,2*g+7)::[]⟩ := .next h31 (by core_step)
  have h33 : MacroAt (n+33) ⟨.mAR,(.O,0)::(.W,2*f+8)::(.O,1)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,1)::(.W,2*g+7)::[]⟩ := .next h32 (by core_step)
  have h34 : MacroAt (n+34) ⟨.mFL,(.O,0)::(.W,2*f+8)::(.O,1)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.Z,0)::(.O,0)::(.W,2*g+7)::[]⟩ := .next h33 (by core_step)
  have h35 : MacroAt (n+35) ⟨.mBR,(.O,2)::(.W,2*f+7)::(.O,1)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*g+7)::[]⟩ := .next h34 (by core_step)
  have h88 : MacroAt (n+88) ⟨.mBR,(.O,1)::(.W,2*f+6)::(.O,1)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.W,2*g+12)::[]⟩ := by
    exact ((CorePlan.last (g+3)).runWithNoEThree (2*f+5) (n+35) ((.O,1)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T) h35).1
  have h89 : MacroAt (n+89) ⟨.mCL,(.O,1)::(.W,2*f+6)::(.O,1)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,2)::(.W,2*g+11)::[]⟩ := .next h88 (by core_step)
  have h90 : MacroAt (n+90) ⟨.mEL,(.W,2*f+6)::(.O,1)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.W,0)::(.O,1)::(.W,2*g+11)::[]⟩ := .next h89 (by core_step)
  have h91 : MacroAt (n+91) ⟨.mEL,(.O,1)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.W,2*f+7)::(.O,1)::(.W,2*g+11)::[]⟩ := .next h90 (by core_step)
  have h92 : MacroAt (n+92) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.W,2*f+7)::(.O,1)::(.W,2*g+11)::[]⟩ := .next h91 (by core_step)
  have h93 : MacroAt (n+93) ⟨.mAR,(.O,0)::(.W,2*f+7)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,1)::(.W,2*g+11)::[]⟩ := .next h92 (by core_step)
  have h94 : MacroAt (n+94) ⟨.mFL,(.O,0)::(.W,2*f+7)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.Z,0)::(.O,0)::(.W,2*g+11)::[]⟩ := .next h93 (by core_step)
  have h95 : MacroAt (n+95) ⟨.mBR,(.O,2)::(.W,2*f+6)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*g+11)::[]⟩ := .next h94 (by core_step)
  have h148 : MacroAt (n+148) ⟨.mBR,(.O,1)::(.W,2*f+5)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.W,2*g+16)::[]⟩ := by
    exact ((CorePlan.last (g+5)).runWithNoEThree (2*f+4) (n+95) ((.Z,0)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T) h95).1
  have h149 : MacroAt (n+149) ⟨.mCL,(.O,1)::(.W,2*f+5)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,2)::(.W,2*g+15)::[]⟩ := .next h148 (by core_step)
  have h150 : MacroAt (n+150) ⟨.mEL,(.W,2*f+5)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.W,0)::(.O,1)::(.W,2*g+15)::[]⟩ := .next h149 (by core_step)
  have h151 : MacroAt (n+151) ⟨.mEL,(.Z,0)::(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.W,2*f+6)::(.O,1)::(.W,2*g+15)::[]⟩ := .next h150 (by core_step)
  have h152 : MacroAt (n+152) ⟨.mCL,(.W,1)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.W,2*f+6)::(.O,1)::(.W,2*g+15)::[]⟩ := .next h151 (by core_step)
  have h153 : MacroAt (n+153) ⟨.mAR,(.O,2)::(.W,0)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.W,2*f+6)::(.O,1)::(.W,2*g+15)::[]⟩ := .next h152 (by core_step)
  have h154 : MacroAt (n+154) ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.Z,0)::(.W,2*f+6)::(.O,1)::(.W,2*g+15)::[]⟩ := .next h153 (by core_step)
  have h155 : MacroAt (n+155) ⟨.mBR,(.O,4)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*f+6)::(.O,1)::(.W,2*g+15)::[]⟩ := .next h154 (by core_step)
  have h156 : MacroAt (n+156) ⟨.mAR,(.O,0)::(.W,0)::(.O,2)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.Z,0)::(.W,2*f+6)::(.O,1)::(.W,2*g+15)::[]⟩ := .next h155 (by core_step)
  have h157 : MacroAt (n+157) ⟨.mFL,(.O,0)::(.W,0)::(.O,2)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.Z,1)::(.W,2*f+6)::(.O,1)::(.W,2*g+15)::[]⟩ := .next h156 (by core_step)
  have h158 : MacroAt (n+158) ⟨.mBR,(.O,5)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.Z,1)::(.W,2*f+6)::(.O,1)::(.W,2*g+15)::[]⟩ := .next h157 (by core_step)
  have h159 : MacroAt (n+159) ⟨.mBR,(.O,1)::(.W,0)::(.O,3)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.W,2*f+6)::(.O,1)::(.W,2*g+15)::[]⟩ := .next h158 (by core_step)
  have h160 : MacroAt (n+160) ⟨.mCL,(.O,1)::(.W,0)::(.O,3)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,2)::(.W,2*f+5)::(.O,1)::(.W,2*g+15)::[]⟩ := .next h159 (by core_step)
  have h161 : MacroAt (n+161) ⟨.mEL,(.W,0)::(.O,3)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.W,0)::(.O,1)::(.W,2*f+5)::(.O,1)::(.W,2*g+15)::[]⟩ := .next h160 (by core_step)
  have h162 : MacroAt (n+162) ⟨.mEL,(.O,3)::(.W,2*e+7)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.W,1)::(.O,1)::(.W,2*f+5)::(.O,1)::(.W,2*g+15)::[]⟩ := .next h161 (by core_step)
  have h163 : MacroAt (n+163) ⟨.mAR,(.O,0)::(.W,2*e+8)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.W,1)::(.O,1)::(.W,2*f+5)::(.O,1)::(.W,2*g+15)::[]⟩ := .next h162 (by core_step)
  have h164 : MacroAt (n+164) ⟨.mAR,(.O,0)::(.W,2*e+10)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,1)::(.W,2*f+5)::(.O,1)::(.W,2*g+15)::[]⟩ := .next h163 (by core_step)
  have h165 : MacroAt (n+165) ⟨.mFL,(.O,0)::(.W,2*e+10)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.Z,0)::(.O,0)::(.W,2*f+5)::(.O,1)::(.W,2*g+15)::[]⟩ := .next h164 (by core_step)
  have h166 : MacroAt (n+166) ⟨.mBR,(.O,2)::(.W,2*e+9)::(.O,1)::(.W,2*d+7)::(.O,1)::(.W,2*c+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+7)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*f+5)::(.O,1)::(.W,2*g+15)::[]⟩ := .next h165 (by core_step)
  exact h166

#print axioms bP7NarrowRightToTwo
/-- The guarded, affine first segment of sweep seven. The two
    right clocks are the entrance to the remaining fifteen cores. -/
theorem bP7OpeningToTwo {n : Nat} (p q r s a b c d e f g : Nat)
    (T : List (TokL × Nat)) (hp : 2≤p) (hq : 3≤q) (hr : 3≤r) (hs : 3≤s)
    (ha : 3≤a) (hb : 3≤b) (hd : 1≤d) (he : 1≤e)
    (h : MacroAt n ⟨.mBR,(.W,2*p+927747)::(.Z,1)::(.W,231937)::(.Z,1)::(.W,2*q+57985)::
        (.Z,1)::(.W,2*r+14497)::(.Z,1)::(.W,2*s+3625)::(.Z,1)::(.W,2*a+907)::(.Z,1)::(.W,2*b+229)::
        (.Z,1)::(.W,2*c+59)::(.Z,1)::(.W,2*d+15)::(.Z,1)::(.W,2*e+5)::(.Z,1)::(.W,2*f+3)::(.Z,1)::
        (.W,2*g+3)::T,[(.O,0)]⟩) :
    MacroAt (n+66797774)
      ⟨.mBR,(.O,2)::(.W,2*q+3)::(.O,1)::(.W,2*r+1)::(.O,1)::(.W,2*s+1)::(.O,1)::(.W,2*a+1)::
        (.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*c+1)::
        (.O,1)::(.W,2*d+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*e)::(.Z,0)::(.W,0)::
        (.Z,0)::(.W,2*f+1)::(.O,0)::(.W,2*g+2)::T,
        oddRelayFeed [2*p+1,3710985]⟩ := by
  let L : List (TokL × Nat) := (.O,1)::(.W,0)::(.Z,0)::(.W,2*c+1)::
        (.O,1)::(.W,2*d+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*e)::(.Z,0)::(.W,0)::
        (.Z,0)::(.W,2*f+1)::(.O,0)::(.W,2*g+2)::T
  have H := bP7FirstNinePeels p q r s a b c d e f g T h
  have K := bP7AfterNineToNarrow p q r s a b c d e f g T hd (by omega) he H
  have A : 2*(a-3)+7=2*a+1 := by omega
  have B : 2*(b-3)+7=2*b+1 := by omega
  have C : 2*(s-3)+7=2*s+1 := by omega
  have D : 2*(r-3)+7=2*r+1 := by omega
  have E : 2*(q-3)+7=2*q+1 := by omega
  have F : 2*(p-2)+7=2*p+3 := by omega
  have G : 2*1855485+7=3710977 := by decide
  have P := bP7NarrowRightToTwo (a-3) (b-3) (s-3) (r-3) (q-3) (p-2) 1855485 L (by
    simpa only [A,B,C,D,E,F,G,L,oddRelayFeed,corePack] using K)
  rw [show n+37748771+29048837+166=n+66797774 by omega,
    show 2*(q-3)+9=2*q+3 by omega,show 2*(p-2)+5=2*p+1 by omega,
    show 2*1855485+15=3710985 by decide,A,B,C,D] at P
  exact P

#print axioms bP7OpeningToTwo
