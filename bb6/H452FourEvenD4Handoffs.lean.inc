/-- Right words added consecutively by a peel transcript, before
any later deposits spend their budgets. -/
def peelDonors : Nat → Nat → List Nat → List Nat
  | _, _, [] => []
  | p, q, s::xs => (2*p+1)::peelDonors q s xs

@[simp] theorem peelDonors_length (p q : Nat) (xs : List Nat) :
    (peelDonors p q xs).length=xs.length := by
  induction xs generalizing p q with
  | nil => rfl
  | cons s xs ih => simp [peelDonors,ih]

/-- The extra six is the charge spent just before each prepend. -/
def peelCharge (j : Nat) : Nat → Nat
  | 0 => j
  | k+1 => 6+4*peelCharge j k

/-- Debit the deposited prefix before applying the ordinary
clock sweep to the older list. -/
def debitPrefix (j : Nat) : List Nat → List Nat
  | [] => []
  | b::R => (b-j)::debitPrefix (6+4*j) R

private theorem peelCharge_turn (j k : Nat) :
    peelCharge (6+4*j) k = 6+4*peelCharge j k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [peelCharge,ih]

theorem peelCharge_formula (j k : Nat) :
    peelCharge j k=(j+2)*4^k-2 := by
  induction k with
  | zero => simp [peelCharge]
  | succ k ih =>
    rw [peelCharge,ih,Nat.pow_succ,←Nat.mul_assoc]
    have LP : 1≤4^k := Nat.one_le_pow _ _ (by decide)
    have h := Nat.mul_le_mul_left (j+2) LP
    omega

private theorem debitPrefix_append (j : Nat) (A B : List Nat) :
    debitPrefix j (A++B)=debitPrefix j A++debitPrefix (peelCharge j A.length) B := by
  induction A generalizing j with
  | nil => simp [debitPrefix,peelCharge]
  | cons a A ih =>
    simp [debitPrefix,ih,peelCharge,peelCharge_turn]

/-- Every deposited width is accounted for. A later charge j
against the right stack becomes (j+2)*4^k−2 at the old right
tail when k words have been deposited. More recent deposits are
debited less than earlier ones. -/
theorem PeelPlan.sweptWidths {p q f g k : Nat} {xs I J : List Nat}
    (P : PeelPlan p q xs I f g J k) (j : Nat) :
    clockSweep j J =
      debitPrefix j (peelDonors p q xs).reverse ++ clockSweep (peelCharge j xs.length) I := by
  induction P with
  | nil p q c R => rfl
  | @cons p q s c d f g xs R U V k budget sweep rest ih =>
    rw [ih]
    simp only [peelDonors,List.reverse_cons,debitPrefix_append,List.length_reverse,peelDonors_length,List.length_cons]
    have H : clockSweep (peelCharge j xs.length) ((2*p+1)::d::U) =
        [(2*p+1)-peelCharge j xs.length] ++ clockSweep (peelCharge j (xs.length+1)) (c::R) := by
      change ((2*p+1)-peelCharge j xs.length)::clockSweep (4*peelCharge j xs.length) (d::U)=_
      rw [←sweep,clockSweep_add,peelCharge]
      rfl
    simp [H,debitPrefix,List.append_assoc]

#print axioms PeelPlan.sweptWidths

def peelEnd (p q : Nat) : List Nat → Nat × Nat
  | [] => (p,q)
  | s::xs => peelEnd q s xs

theorem PeelPlan.endParameters {p q f g k : Nat} {xs I J : List Nat}
    (P : PeelPlan p q xs I f g J k) : peelEnd p q xs=(f,g) := by
  induction P with
  | nil => rfl
  | cons _ _ _ IH => exact IH

/-- At the final sealed pass, the last deposited word pays 14
and the other deposits enter the geometric formula at charge 62.
This is the width list before its exact reversal on the left. -/
theorem PeelPlan.finishedWidths {p q f g k : Nat} {xs I J : List Nat}
    (P : PeelPlan p q xs I f g J k) :
    clockSweep 14 ((2*f+1)::clockSweep 6 J)=
      ((2*f+1)-14)::(debitPrefix 62 (peelDonors p q xs).reverse ++
        clockSweep (64*4^xs.length-2) I) := by
  have nJ : J ≠ [] := by
    induction P with
    | nil => simp
    | cons _ _ _ IH => exact IH
  cases hJ : clockSweep 6 J with
  | nil =>
    have H := clockSweep_length 6 J
    rw [hJ] at H
    cases J <;> simp_all
  | cons d R =>
    have rhs := P.sweptWidths 62
    rw [peelCharge_formula] at rhs
    have H : clockSweep 56 (d::R)=clockSweep 62 J := by
      rw [←hJ,clockSweep_add]
    change ((2*f+1)-14)::clockSweep 56 (d::R)=_
    exact congrArg (((2*f+1)-14)::·) (H.trans rhs)

#print axioms PeelPlan.finishedWidths
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem bTinySecondEntry {n : Nat} (p q s a d z : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,1)::(.O,1)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩) :
    MacroAt (n+21) ⟨.mBR,(.O,2)::(.W,2*d+11)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*z+1)::[]⟩ ∧ CoreShield T n 21 ∧ CoreNoEThree n 21 := by
  have p0 := coreShieldRoot h ⟨[(.O,2),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.W,2*a+3)::(.O,1)::(.W,1)::(.O,1)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,1)::(.O,1)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by intro hm; cases hm) e1
  have h3 : MacroAt (n+3) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,1)::(.O,1)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,3),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by intro hm; cases hm) e2
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.W,2*a+3)::(.O,1)::(.W,1)::(.O,1)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,0),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,1)::(.W,1)::(.O,1)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,0),(.W,2*a+4),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,0),(.W,2*a+4),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,2),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.W,1)::(.O,1)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.Z,0)::(.W,1)::(.O,1)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,3),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.W,1)::(.O,1)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,0),(.W,0),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,1)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,0),(.W,2),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mFL,(.O,0)::(.W,2)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.Z,0)::(.O,0)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.O,0),(.W,2),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by intro hm; cases hm) e12
  have h14 : MacroAt (n+14) ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.O,2),(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by intro hm; cases hm) e13
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.O,0),(.W,0),(.O,0),(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by intro hm; cases hm) e14
  have h16 : MacroAt (n+16) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.Z,0)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.O,0),(.W,0),(.O,0),(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mBR,(.O,3)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.Z,0)::(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,3),(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.W,2*d+11)::(.O,1)::(.W,2*z+1)::[]⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,0),(.W,0),(.O,1),(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,2*d+12)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,1)::(.W,2*z+1)::[]⟩ := .next h18 (by core_step)
  have p19 := coreShieldExtend (k := 18) h19 ⟨[(.O,0),(.W,2*d+12),(.O,1),(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p18
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.W,2*d+12)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.Z,0)::(.O,0)::(.W,2*z+1)::[]⟩ := .next h19 (by core_step)
  have p20 := coreShieldExtend (k := 19) h20 ⟨[(.O,0),(.W,2*d+12),(.O,1),(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p19
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  have h21 : MacroAt (n+21) ⟨.mBR,(.O,2)::(.W,2*d+11)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*z+1)::[]⟩ := .next h20 (by core_step)
  have p21 := coreShieldExtend (k := 20) h21 ⟨[(.O,2),(.W,2*d+11),(.O,1),(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p20
  have e21 := coreNoEThreeExtend (k := 20) h21 (by intro hm; cases hm) e20
  exact ⟨h21,p21,e21⟩

#print axioms bTinySecondEntry

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem bTinySecondCross {n : Nat} (p q s a d z : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*d+9)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.W,2*z+10)::[]⟩) :
    MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,2*a+5)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*d+9)::(.O,1)::(.W,2*z+9)::[]⟩ ∧ CoreShield T n 18 ∧ CoreNoEThree n 18 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,2*d+9),(.Z,0),(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*d+9)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,2)::(.W,2*z+9)::[]⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*d+9),(.Z,0),(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*d+9)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.W,0)::(.O,1)::(.W,2*z+9)::[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*d+9),(.Z,0),(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.W,2*d+10)::(.O,1)::(.W,2*z+9)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.Z,0),(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.W,2*d+10)::(.O,1)::(.W,2*z+9)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.W,2*d+10)::(.O,1)::(.W,2*z+9)::[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,2),(.W,0),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.Z,0)::(.W,2*d+10)::(.O,1)::(.W,2*z+9)::[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,2),(.W,0),(.O,1),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,4)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*d+10)::(.O,1)::(.W,2*z+9)::[]⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,4),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,2)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.Z,0)::(.W,2*d+10)::(.O,1)::(.W,2*z+9)::[]⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,0),(.O,2),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,2)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.Z,1)::(.W,2*d+10)::(.O,1)::(.W,2*z+9)::[]⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.W,0),(.O,2),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,5)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.Z,1)::(.W,2*d+10)::(.O,1)::(.W,2*z+9)::[]⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,5),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,3)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.W,2*d+10)::(.O,1)::(.W,2*z+9)::[]⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,1),(.W,0),(.O,3),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,3)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,2)::(.W,2*d+9)::(.O,1)::(.W,2*z+9)::[]⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,1),(.W,0),(.O,3),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,3)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.W,0)::(.O,1)::(.W,2*d+9)::(.O,1)::(.W,2*z+9)::[]⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.W,0),(.O,3),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by rintro _ ⟨_,he⟩; cases he) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,3)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.W,1)::(.O,1)::(.W,2*d+9)::(.O,1)::(.W,2*z+9)::[]⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.O,3),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.W,1)::(.O,1)::(.W,2*d+9)::(.O,1)::(.W,2*z+9)::[]⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.O,0),(.W,2*a+4),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by intro hm; cases hm) e14
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,2*a+6)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,1)::(.W,2*d+9)::(.O,1)::(.W,2*z+9)::[]⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.O,0),(.W,2*a+6),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,2*a+6)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.Z,0)::(.O,0)::(.W,2*d+9)::(.O,1)::(.W,2*z+9)::[]⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,0),(.W,2*a+6),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,2*a+5)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*d+9)::(.O,1)::(.W,2*z+9)::[]⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,2),(.W,2*a+5),(.O,1),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  exact ⟨h18,p18,e18⟩

#print axioms bTinySecondCross

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem bTinySecondRejoin {n : Nat} (p q s a d z : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.W,2*d+2)::(.O,1)::(.W,2*z+41)::[]⟩) :
    MacroAt (n+24) ⟨.mBR,(.O,2)::(.W,2*p+2)::(.Z,0)::(.W,2*q+3)::(.O,0)::(.W,2*s+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ ∧ CoreShield T n 24 ∧ CoreNoEThree n 24 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,2*a+3),(.Z,0),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,2)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*a+3),(.Z,0),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.W,0)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*a+3),(.Z,0),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.W,2*a+4)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.Z,0),(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.W,0),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,2),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,2),(.Z,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.Z,0),(.O,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.Z,0),(.O,0),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,1)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,0)::(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,1),(.W,2*p+1),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,2*p+2)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.W,2*a+4)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,1),(.W,2*p+2),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,2*p+2)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.O,2)::(.W,2*a+3)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,1),(.W,2*p+2),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,2*p+2)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.W,2*p+2),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by rintro _ ⟨_,he⟩; cases he) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,(.W,2*p+3)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mEL,(.Z,1)::(.W,2*s+3)::T,(.W,2*q+2)::(.Z,0)::(.W,2*p+3)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.Z,1),(.W,2*s+3)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by rintro _ ⟨_,he⟩; cases he) e14
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,2*s+3)::T,(.O,0)::(.W,2*q+2)::(.Z,0)::(.W,2*p+3)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.O,0),(.W,2*s+3)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,2*s+3)::T,(.Z,0)::(.W,2*q+2)::(.Z,0)::(.W,2*p+3)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,0),(.W,2*s+3)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,2*s+2)::T,(.O,0)::(.Z,0)::(.W,2*q+2)::(.Z,0)::(.W,2*p+3)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,2),(.W,2*s+2)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*s+2)::T,(.W,2*q+2)::(.Z,0)::(.W,2*p+3)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h18 (by core_step)
  have p19 := coreShieldExtend (k := 18) h19 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*s+2)],by simp,rfl⟩ p18
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mBR,(.W,2*q+3)::(.O,0)::(.W,2*s+2)::T,(.O,0)::(.Z,0)::(.W,2*p+3)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h19 (by simp [stepMacro,pushOL,pushWL,pushZ1L,pushZL,pushOR,pushZ1R,pushWR,push01PairsR,tailOL,tailWL,tailZL,tailOR,tailZR,tailWR,Nat.add_mod,Nat.mul_mod,Nat.add_assoc]; rw [show 2*(q+1)=(2*q+1)+1 by omega]; simp; omega)
  have p20 := coreShieldExtend (k := 19) h20 ⟨[(.W,2*q+3),(.O,0),(.W,2*s+2)],by simp,rfl⟩ p19
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  have h21 : MacroAt (n+21) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*q+3)::(.O,0)::(.W,2*s+2)::T,(.W,2*p+3)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h20 (by core_step)
  have p21 := coreShieldExtend (k := 20) h21 ⟨[(.O,0),(.Z,0),(.W,2*q+3),(.O,0),(.W,2*s+2)],by simp,rfl⟩ p20
  have e21 := coreNoEThreeExtend (k := 20) h21 (by intro hm; cases hm) e20
  have h22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,2*p+3)::(.Z,0)::(.W,2*q+3)::(.O,0)::(.W,2*s+2)::T,(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h21 (by core_step)
  have p22 := coreShieldExtend (k := 21) h22 ⟨[(.O,0),(.W,2*p+3),(.Z,0),(.W,2*q+3),(.O,0),(.W,2*s+2)],by simp,rfl⟩ p21
  have e22 := coreNoEThreeExtend (k := 21) h22 (by intro hm; cases hm) e21
  have h23 : MacroAt (n+23) ⟨.mFL,(.O,0)::(.W,2*p+3)::(.Z,0)::(.W,2*q+3)::(.O,0)::(.W,2*s+2)::T,(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h22 (by core_step)
  have p23 := coreShieldExtend (k := 22) h23 ⟨[(.O,0),(.W,2*p+3),(.Z,0),(.W,2*q+3),(.O,0),(.W,2*s+2)],by simp,rfl⟩ p22
  have e23 := coreNoEThreeExtend (k := 22) h23 (by intro hm; cases hm) e22
  have h24 : MacroAt (n+24) ⟨.mBR,(.O,2)::(.W,2*p+2)::(.Z,0)::(.W,2*q+3)::(.O,0)::(.W,2*s+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,2*d+1)::(.O,1)::(.W,2*z+41)::[]⟩ := .next h23 (by core_step)
  have p24 := coreShieldExtend (k := 23) h24 ⟨[(.O,2),(.W,2*p+2),(.Z,0),(.W,2*q+3),(.O,0),(.W,2*s+2)],by simp,rfl⟩ p23
  have e24 := coreNoEThreeExtend (k := 23) h24 (by intro hm; cases hm) e23
  exact ⟨h24,p24,e24⟩

#print axioms bTinySecondRejoin

/-- When the third pass encounters a second packed right word of
size two, the normal short core is unavailable. Four smaller cores
and a fixed corridor reconnect the pass to the ordinary tall stage. -/
theorem bTinySecondDetour {n : Nat} (p q s a d z : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T,
      [(.O,0),(.Z,0),(.O,0),(.W,2*a+3),(.O,1),(.W,1),(.O,1),(.W,2*d+11),(.O,1),(.W,2*z+1)]⟩) :
    MacroAt (n+721) ⟨.mBR,(.O,2)::(.W,2*p+2)::(.Z,0)::(.W,2*q+3)::(.O,0)::(.W,2*s+2)::T,
      [(.O,0),(.Z,0),(.O,0),(.W,2*a+3),(.O,1),(.W,2*d+1),(.O,1),(.W,2*z+41)]⟩ ∧
    CoreNoEThree n 721 := by
  obtain ⟨h1,_,e1⟩ := bTinySecondEntry p q s a d z T h
  obtain ⟨h2,_,e2⟩ := (CorePlan.last z).runWithNoEThree (2*d+9) _
    ((.O,1)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T) h1
  obtain ⟨h3,_,e3⟩ := coreTurn (d+5) (2*z+5) 1
    ((.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T) []
    (by simpa [Nat.mul_add,Nat.add_assoc] using h2)
  obtain ⟨h4,_,e4⟩ := (CorePlan.last (z+2)).runWithNoEThree (2*d+8) _
    ((.Z,0)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T)
    (by simpa [Nat.mul_add,Nat.add_assoc] using h3)
  obtain ⟨h5,_,e5⟩ := bTinySecondCross p q s a d z T (by simpa [Nat.mul_add,Nat.add_assoc] using h4)
  have P : CorePlan (2*d+9) [(.O,1),(.W,2*z+9)] (2*d+6) [(.O,1),(.W,2*z+25)] 269 := by
    have H := CorePlan.more (d+2) (CorePlan.last (z+4)) (CorePlan.last (z+6))
      (CorePlan.last (z+8)) (CorePlan.last (z+10))
    simpa [Nat.mul_add,Nat.add_assoc] using H
  have P' : CorePlan (2*d+5) [(.O,1),(.W,2*z+25)] (2*d+2) [(.O,1),(.W,2*z+41)] 269 := by
    have H := CorePlan.more d (CorePlan.last (z+12)) (CorePlan.last (z+14))
      (CorePlan.last (z+16)) (CorePlan.last (z+18))
    simpa [Nat.mul_add,Nat.add_assoc] using H
  obtain ⟨h6,_,e6⟩ := P.runWithNoEThree (2*a+3) _
    ((.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T) h5
  obtain ⟨h7,_,e7⟩ := coreTurn (a+2) (2*d+5) 0
    ((.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T) [(.O,1),(.W,2*z+25)]
    (by simpa [Nat.mul_add,Nat.add_assoc] using h6)
  obtain ⟨h8,_,e8⟩ := P'.runWithNoEThree (2*a+2) _
    ((.Z,0)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+3)::T)
    (by simpa [Nat.mul_add,Nat.add_assoc] using h7)
  obtain ⟨h9,_,e9⟩ := bTinySecondRejoin p q s a d z T h8
  have E2 := coreNoEThreeJoin e1 e2
  have E3 := coreNoEThreeJoin E2 (by simpa [Nat.add_assoc] using e3)
  have E4 := coreNoEThreeJoin E3 (by simpa [Nat.add_assoc] using e4)
  have E5 := coreNoEThreeJoin E4 (by simpa [Nat.add_assoc] using e5)
  have E6 := coreNoEThreeJoin E5 (by simpa [Nat.add_assoc] using e6)
  have E7 := coreNoEThreeJoin E6 (by simpa [Nat.add_assoc] using e7)
  have E8 := coreNoEThreeJoin E7 (by simpa [Nat.add_assoc] using e8)
  have E9 := coreNoEThreeJoin E8 (by simpa [Nat.add_assoc] using e9)
  exact ⟨by simpa [Nat.add_assoc] using h9,E9⟩

#print axioms bTinySecondDetour
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem bD4LastShortToTall {n : Nat} (a c g : Nat) (T : List (TokL × Nat))
    (arg : MacroAt n ⟨.mBR,(.O,1)::(.W,2*c+2)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*g+1)::T,(.W,102)::(.O,1)::(.W,2*a+19)::(.O,1)::(.W,65)::[]⟩) :
    MacroAt (n+13) ⟨.mBR,(.O,2)::(.W,2*c+2)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*g)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,101)::(.O,1)::(.W,2*a+19)::(.O,1)::(.W,65)::[]⟩ ∧ CoreShield T n 13 ∧ CoreNoEThree n 13 := by
  have p0 := coreShieldRoot arg ⟨[(.O,1),(.W,2*c+2),(.O,0),(.W,0),(.Z,1),(.W,2*g+1)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot arg (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*c+2)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*g+1)::T,(.O,2)::(.W,101)::(.O,1)::(.W,2*a+19)::(.O,1)::(.W,65)::[]⟩ := .next arg (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*c+2),(.O,0),(.W,0),(.Z,1),(.W,2*g+1)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*c+2)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*g+1)::T,(.W,0)::(.O,1)::(.W,101)::(.O,1)::(.W,2*a+19)::(.O,1)::(.W,65)::[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*c+2),(.O,0),(.W,0),(.Z,1),(.W,2*g+1)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,0)::(.W,0)::(.Z,1)::(.W,2*g+1)::T,(.W,2*c+3)::(.O,1)::(.W,101)::(.O,1)::(.W,2*a+19)::(.O,1)::(.W,65)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,0),(.W,0),(.Z,1),(.W,2*g+1)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mEL,(.Z,1)::(.W,2*g+1)::T,(.W,0)::(.Z,0)::(.W,2*c+3)::(.O,1)::(.W,101)::(.O,1)::(.W,2*a+19)::(.O,1)::(.W,65)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.Z,1),(.W,2*g+1)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by rintro _ ⟨_,he⟩; cases he) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*g+1)::T,(.O,0)::(.W,0)::(.Z,0)::(.W,2*c+3)::(.O,1)::(.W,101)::(.O,1)::(.W,2*a+19)::(.O,1)::(.W,65)::[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,0),(.W,2*g+1)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*g+1)::T,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*c+3)::(.O,1)::(.W,101)::(.O,1)::(.W,2*a+19)::(.O,1)::(.W,65)::[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,0),(.W,2*g+1)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*g)::T,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*c+3)::(.O,1)::(.W,101)::(.O,1)::(.W,2*a+19)::(.O,1)::(.W,65)::[]⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,2),(.W,2*g)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*g)::T,(.W,0)::(.Z,0)::(.W,2*c+3)::(.O,1)::(.W,101)::(.O,1)::(.W,2*a+19)::(.O,1)::(.W,65)::[]⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*g)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mBR,(.W,1)::(.O,0)::(.W,2*g)::T,(.O,0)::(.Z,0)::(.W,2*c+3)::(.O,1)::(.W,101)::(.O,1)::(.W,2*a+19)::(.O,1)::(.W,65)::[]⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.W,1),(.O,0),(.W,2*g)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*g)::T,(.W,2*c+3)::(.O,1)::(.W,101)::(.O,1)::(.W,2*a+19)::(.O,1)::(.W,65)::[]⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,0),(.Z,0),(.W,1),(.O,0),(.W,2*g)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,2*c+3)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*g)::T,(.O,1)::(.W,101)::(.O,1)::(.W,2*a+19)::(.O,1)::(.W,65)::[]⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,0),(.W,2*c+3),(.Z,0),(.W,1),(.O,0),(.W,2*g)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mFL,(.O,0)::(.W,2*c+3)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*g)::T,(.Z,0)::(.O,0)::(.W,101)::(.O,1)::(.W,2*a+19)::(.O,1)::(.W,65)::[]⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,0),(.W,2*c+3),(.Z,0),(.W,1),(.O,0),(.W,2*g)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mBR,(.O,2)::(.W,2*c+2)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*g)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,101)::(.O,1)::(.W,2*a+19)::(.O,1)::(.W,65)::[]⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.O,2),(.W,2*c+2),(.Z,0),(.W,1),(.O,0),(.W,2*g)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by intro hm; cases hm) e12
  exact ⟨h13,p13,e13⟩

#print axioms bD4LastShortToTall

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem bD4LastTallToDonor {n : Nat} (a c g : Nat) (T : List (TokL × Nat))
    (arg : MacroAt n ⟨.mBR,(.O,1)::(.W,2*c+1)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*g)::T,(.W,98)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,129)::[]⟩) :
    MacroAt (n+14) ⟨.mEL,(.O,2)::(.W,2*g)::T,(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::(.W,97)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,129)::[]⟩ ∧ CoreShield T n 14 := by
  have p0 := coreShieldRoot arg ⟨[(.O,1),(.W,2*c+1),(.Z,0),(.W,1),(.O,0),(.W,2*g)],by simp,rfl⟩
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*c+1)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*g)::T,(.O,2)::(.W,97)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,129)::[]⟩ := .next arg (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*c+1),(.Z,0),(.W,1),(.O,0),(.W,2*g)],by simp,rfl⟩ p0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*c+1)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*g)::T,(.W,0)::(.O,1)::(.W,97)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,129)::[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*c+1),(.Z,0),(.W,1),(.O,0),(.W,2*g)],by simp,rfl⟩ p1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,1)::(.O,0)::(.W,2*g)::T,(.W,2*c+2)::(.O,1)::(.W,97)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,129)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.Z,0),(.W,1),(.O,0),(.W,2*g)],by simp,rfl⟩ p2
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,1)::(.O,0)::(.W,2*g)::T,(.O,0)::(.W,2*c+2)::(.O,1)::(.W,97)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,129)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.W,1),(.O,0),(.W,2*g)],by simp,rfl⟩ p3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,0)::(.O,0)::(.W,2*g)::T,(.O,0)::(.W,2*c+2)::(.O,1)::(.W,97)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,129)::[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,2),(.W,0),(.O,0),(.W,2*g)],by simp,rfl⟩ p4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,0)::(.O,0)::(.W,2*g)::T,(.Z,0)::(.W,2*c+2)::(.O,1)::(.W,97)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,129)::[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,2),(.W,0),(.O,0),(.W,2*g)],by simp,rfl⟩ p5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,3)::(.W,2*g)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*c+2)::(.O,1)::(.W,97)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,129)::[]⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,3),(.W,2*g)],by simp,rfl⟩ p6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*g)::T,(.O,0)::(.Z,0)::(.W,2*c+2)::(.O,1)::(.W,97)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,129)::[]⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,0),(.O,1),(.W,2*g)],by simp,rfl⟩ p7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,1)::(.W,2*g)::T,(.Z,1)::(.W,2*c+2)::(.O,1)::(.W,97)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,129)::[]⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.W,0),(.O,1),(.W,2*g)],by simp,rfl⟩ p8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,4)::(.W,2*g)::T,(.O,0)::(.Z,1)::(.W,2*c+2)::(.O,1)::(.W,97)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,129)::[]⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,4),(.W,2*g)],by simp,rfl⟩ p9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,2)::(.W,2*g)::T,(.W,2*c+2)::(.O,1)::(.W,97)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,129)::[]⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,1),(.W,0),(.O,2),(.W,2*g)],by simp,rfl⟩ p10
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,2)::(.W,2*g)::T,(.O,2)::(.W,2*c+1)::(.O,1)::(.W,97)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,129)::[]⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,1),(.W,0),(.O,2),(.W,2*g)],by simp,rfl⟩ p11
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,2)::(.W,2*g)::T,(.W,0)::(.O,1)::(.W,2*c+1)::(.O,1)::(.W,97)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,129)::[]⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.W,0),(.O,2),(.W,2*g)],by simp,rfl⟩ p12
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,2)::(.W,2*g)::T,(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::(.W,97)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,129)::[]⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.O,2),(.W,2*g)],by simp,rfl⟩ p13
  exact ⟨h14,p14⟩

#print axioms bD4LastTallToDonor

/-- After the fourth redistributed packet, the markers W106 and W2
replace the generic terminator and spawn the exact four-word donor. -/
theorem bFourthPacketToD4 {n : Nat} (a c h : Nat) (T : List (TokL × Nat))
    (h0 : MacroAt n ⟨.mBR,(.W,2*a+35)::(.Z,1)::(.W,105)::(.Z,1)::(.W,2*c+3)::(.Z,1)::
      (.W,1)::(.Z,1)::(.W,2*h+1)::T,[(.O,0)]⟩) :
    MacroAt (n+2342) ⟨.mEL,(.O,2)::(.W,2*h)::T,
      [(.W,1),(.O,1),(.W,2*c+1),(.O,1),(.W,97),(.O,1),(.W,2*a+3),(.O,1),(.W,129)]⟩ := by
  obtain ⟨h1,_⟩ := bRestartPeel (a+16) 51 (c+1) ((.Z,1)::(.W,1)::(.Z,1)::(.W,2*h+1)::T)
    (by simpa [Nat.mul_add,Nat.add_assoc] using h0)
  have B : ClockBudget 6 [2*a+33,9] := ⟨by omega,by omega,by change 9%2=1; decide⟩
  obtain ⟨x,R,SE,h2,_⟩ := bPeelOne 51 c 0 (2*a+33) [9] ((.Z,1)::(.W,2*h+1)::T) B
    (by simpa [corePack,Nat.mul_add,Nat.add_assoc] using h1)
  have SE' : clockSweep 6 [2*a+33,9]=[2*a+27,33] := by
    change [2*a+33-6,9+24]=_
    rw [show 2*a+33-6=2*a+27 by omega]
  rw [SE'] at SE
  obtain ⟨rfl,rfl⟩ := List.cons.inj SE
  have B2 : ClockBudget 2 [103,2*a+27,33] :=
    ⟨by decide,by decide,⟨by omega,by omega,by change 33%2=1; decide⟩⟩
  obtain ⟨y,S,S1,P⟩ := shortCorePlanOfBudget 103 [2*a+27,33] B2
  have S1' : clockSweep 2 [103,2*a+27,33]=[101,2*a+19,65] := by
    change [101,2*a+27-8,65]=_
    rw [show 2*a+27-8=2*a+19 by omega]
  rw [S1'] at S1
  obtain ⟨rfl,rfl⟩ := List.cons.inj S1
  obtain ⟨h3,_,_⟩ := P.run (2*c+1) _
    ((.O,0)::(.W,0)::(.Z,1)::(.W,2*h+1)::T) (by simpa [corePack] using h2)
  obtain ⟨h4,_,_⟩ := bD4LastShortToTall a c h T (by simpa [corePack] using h3)
  have B4 : ClockBudget 4 [101,2*a+19,65] :=
    ⟨by decide,by decide,⟨by omega,by omega,by change 65%2=1; decide⟩⟩
  obtain ⟨z,U,S2,Q⟩ := corePlanOfBudget 101 [2*a+19,65] B4
  have S2' : clockSweep 4 [101,2*a+19,65]=[97,2*a+3,129] := by
    change [97,2*a+19-16,129]=_
    rw [show 2*a+19-16=2*a+3 by omega]
  rw [S2'] at S2
  obtain ⟨rfl,rfl⟩ := List.cons.inj S2
  obtain ⟨h5,_,_⟩ := Q.runWithNoEThree (2*c) _ ((.Z,0)::(.W,1)::(.O,0)::(.W,2*h)::T)
    (by simpa [corePack] using h4)
  obtain ⟨h6,_⟩ := bD4LastTallToDonor a c h T (by simpa [corePack] using h5)
  simpa [coreCount,shortCount,Nat.add_assoc] using h6

#print axioms bFourthPacketToD4
