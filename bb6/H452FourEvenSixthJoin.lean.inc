/-- Ordinary reset through the third sealed core of sweep six.
The left words are passed in half-width coordinates; the right-width
charge includes just the three cores actually run. -/
theorem bP6RestartToSeal {n : Nat} (a p q : Nat) (xs : List Nat)
    (I : P6InsertBudget p q xs)
    (B : ClockBudget (peelCharge 46 xs.length) [2*a+1,9])
    (h : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
        peelLeft [(.Z,1),(.W,1),(.O,1)] xs,[(.O,0)]⟩) :
    MacroAt (n+((3456*arcPow xs)+38-xs.length))
      ⟨.mBR,[(.O,2),(.W,2*(peelEnd p q xs).2),(.Z,0),(.W,0),(.Z,0),(.O,0)],
       oddRelayFeed (((2*(peelEnd p q xs).1+1)-10)::
         (debitPrefix 46 (peelDonors p q xs).reverse ++ clockSweep (48*arcPow xs-2) [2*a+1,9]))⟩ := by
  obtain ⟨H,_⟩ := bRestartPeel a p (q+1) (peelLeft [(.Z,1),(.W,1),(.O,1)] xs)
    (by simpa only [Nat.mul_add,Nat.add_assoc] using h)
  have J := bP6LeavesOrdinarySeal p q (2*a+1) xs [9] I B
    (by simpa only [peelFrame,corePack,Nat.mul_add,Nat.add_assoc] using H)
  simp only [List.length_cons,List.length_nil,Nat.zero_add,show 4^1=4 by decide] at J
  have E : 4^(1+xs.length)=4*arcPow xs := Nat.pow_add 4 1 xs.length
  have G : xs.length ≤ arcPow xs := by
    change xs.length ≤ 4^xs.length
    generalize xs.length = k
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; have H : 1≤4^k := Nat.one_le_pow _ _ (by decide); omega
  have P := arcPow_pos xs
  rw [E,←Nat.mul_assoc] at J
  have K : n+188+(3456*arcPow xs-144-(xs.length+6)) =
           n+(3456*arcPow xs+38-xs.length) := by omega
  -- 188 − 144 − 6 = 38; keep the arithmetic normalization separate.
  rw [K] at J
  exact J

/-- After the third ordinary core, move the first right width onto
the left. The surviving left width and the entire remaining right
feed are carried without inspection. -/
theorem bP6SealLift {n : Nat} (b c : Nat) (L : List (TokL × Nat)) (R : List Nat)
    (h : MacroAt n ⟨.mBR,(.O,2)::L,oddRelayFeed ((2*b+1)::c::R)⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+1)::(.O,1)::L,oddRelayFeed (c::R)⟩ := by
  have H0 : MacroAt n ⟨.mBR,(.O,2)::L,
      (.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,c)::corePack R⟩ := h
  have H1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::L,(.O,0)::(.W,2*b+1)::(.O,1)::(.W,c)::corePack R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::L,(.Z,0)::(.W,2*b+1)::(.O,1)::(.W,c)::corePack R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mBR,(.O,3)::L,(.O,0)::(.Z,0)::(.W,2*b+1)::(.O,1)::(.W,c)::corePack R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::L,(.W,2*b+1)::(.O,1)::(.W,c)::corePack R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*b+2)::(.O,1)::L,(.O,1)::(.W,c)::corePack R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*b+2)::(.O,1)::L,(.Z,0)::(.O,0)::(.W,c)::corePack R⟩ := .next H5 (by core_step)
  exact .next H6 (by core_step)

#print axioms bP6RestartToSeal
#print axioms bP6SealLift
theorem bP6FirstTallReturn {n : Nat} (p q b c : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*p+2)::(.O,1)::(.W,q+2)::T,(.W,2*b+2)::(.O,1)::(.W,2*c+1)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*p+2)::(.Z,0)::(.W,q+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*p+2)::(.O,1)::(.W,q+2)::T,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*p+2)::(.O,1)::(.W,q+2)::T,(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,q+2)::T,(.W,2*p+3)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,q+2)::T,(.W,2*p+3)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*p+3)::(.Z,0)::(.W,q+2)::T,(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*p+3)::(.Z,0)::(.W,q+2)::T,(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h5 (by core_step)
  exact .next h6 (by core_step)

#print axioms bP6FirstTallReturn

theorem bP6SecondTallReturn {n : Nat} (p q b c : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*p+3)::(.Z,0)::(.W,q+2)::T,(.W,2*b+2)::(.O,1)::(.W,2*c+1)::R⟩) :
    MacroAt (n+25) ⟨.mBR,(.O,2)::(.W,2*p+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,q)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*p+3)::(.Z,0)::(.W,q+2)::T,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*p+3)::(.Z,0)::(.W,q+2)::T,(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,q+2)::T,(.W,2*p+4)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,q+2)::T,(.O,0)::(.W,2*p+4)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,q+1)::T,(.O,0)::(.W,2*p+4)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,q+1)::T,(.Z,0)::(.W,2*p+4)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,q)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*p+4)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,q)::T,(.O,0)::(.Z,0)::(.W,2*p+4)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,q)::T,(.Z,1)::(.W,2*p+4)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,q)::T,(.O,0)::(.Z,1)::(.W,2*p+4)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,q)::T,(.W,2*p+4)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,q)::T,(.O,2)::(.W,2*p+3)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h11 (by core_step)
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,q)::T,(.W,0)::(.O,1)::(.W,2*p+3)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h12 (by core_step)
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,q)::T,(.W,1)::(.O,1)::(.W,2*p+3)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h13 (by core_step)
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,q)::T,(.W,1)::(.O,1)::(.W,2*p+3)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h14 (by core_step)
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,q)::T,(.O,1)::(.W,2*p+3)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h15 (by core_step)
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,q)::T,(.Z,0)::(.O,0)::(.W,2*p+3)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h16 (by core_step)
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,q)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+3)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h17 (by core_step)
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,q)::T,(.O,0)::(.W,2*p+3)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h18 (by core_step)
  have h20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,q)::T,(.Z,0)::(.W,2*p+3)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h19 (by core_step)
  have h21 : MacroAt (n+21) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,q)::T,(.O,0)::(.Z,0)::(.W,2*p+3)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h20 (by core_step)
  have h22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,q)::T,(.W,2*p+3)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h21 (by core_step)
  have h23 : MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,2*p+4)::(.O,1)::(.W,0)::(.Z,0)::(.W,q)::T,(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h22 (by core_step)
  have h24 : MacroAt (n+24) ⟨.mFL,(.O,0)::(.W,2*p+4)::(.O,1)::(.W,0)::(.Z,0)::(.W,q)::T,(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h23 (by core_step)
  exact .next h24 (by core_step)

#print axioms bP6SecondTallReturn


theorem bP6ThirdTallReturn {n : Nat} (p b c : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*p+2)::(.O,1)::(.W,0)::T,(.W,2*b+2)::(.O,1)::(.W,2*c+1)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*p+2)::(.Z,0)::(.W,0)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*p+2)::(.O,1)::(.W,0)::T,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*p+2)::(.O,1)::(.W,0)::T,(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,0)::T,(.W,2*p+3)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::T,(.W,2*p+3)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*p+3)::(.Z,0)::(.W,0)::T,(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*p+3)::(.Z,0)::(.W,0)::T,(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,2*c+1)::R⟩ := .next h5 (by core_step)
  exact .next h6 (by core_step)

/-- A single tall core with right input in odd-width clock coordinates.
The output retains the first right width as an odd actual word. -/
private theorem bP6TallCore {n : Nat} (a c d : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : ClockBudget 4 (c::d::R))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (c::d::R)⟩) :
    ∃ b e S, clockSweep 4 (c::d::R)=(2*b+1)::(2*e+1)::S ∧ S.length=R.length ∧
      MacroAt (n+coreCount (R.length+1))
        ⟨.mBR,(.O,1)::(.W,a+1)::T,(.W,2*b+2)::(.O,1)::(.W,2*e+1)::corePack S⟩ := by
  obtain ⟨j,J,s,P⟩ := corePlanOfBudget c (d::R) B
  have B0 := clockBudgetSweep 4 0 (c::d::R) (by decide) B
  have l := clockSweep_length 4 (c::d::R)
  rw [s] at B0 l
  obtain ⟨b,rfl⟩ := p6OddHead 0 j J B0
  cases J with
  | nil => simp at l
  | cons e S =>
    obtain ⟨f,rfl⟩ := p6OddHead 0 e S B0.2.2
    have H := (P.runWithNoEThree a n T h).1
    exact ⟨b,f,S,s,by simpa using l,by simpa only [List.length_cons,corePack] using H⟩

/-- First two tall cores after a lift in sweep six. The right stream
pays charge 8, the left needs one even width and one width of at least three, and all
more distant left words remain untouched. -/
theorem bP6TallDuo {n : Nat} (p q c d : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : ClockBudget 8 (c::d::R))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,2*p+5)::(.O,1)::(.W,q+2)::T,oddRelayFeed (c::d::R)⟩) :
    MacroAt (n+(2*coreCount (R.length+1)+32))
      ⟨.mBR,(.O,2)::(.W,2*p+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,q)::T,
        oddRelayFeed (clockSweep 8 (c::d::R))⟩ := by
  let k := coreCount (R.length+1)
  have B4 := clockBudgetMono (by decide : 4≤8) _ B
  obtain ⟨b,e,S,E,L,H⟩ := bP6TallCore (2*p+3) c d R
    ((.O,1)::(.W,q+2)::T) B4 h
  have C := clockBudgetSweep 4 4 (c::d::R) (by decide) B
  rw [E] at C
  have H1 := bP6FirstTallReturn (p+1) q b e T (corePack S) (by
    simpa only [Nat.mul_add,Nat.add_assoc] using H)
  obtain ⟨b2,e2,S2,E2,L2,H2⟩ := bP6TallCore (2*p+2) (2*b+1) (2*e+1) S
    ((.Z,0)::(.W,q+2)::T) C (by
      simpa only [oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc] using H1)
  have H3 := bP6SecondTallReturn p q b2 e2 T (corePack S2) H2
  rw [show (8:Nat)=4+4 by decide,←clockSweep_add,E,E2]
  rw [L] at H3
  have K : n+(k+7)+k+25=n+(2*k+32) := by omega
  change MacroAt (n+(2*k+32)) _
  rw [K] at H3
  exact H3

/-- All three tall cores after a lift in sweep six. The right stream
pays charge 12, the left needs one even width and one width of at least three, and all
more distant left words remain untouched. -/
theorem bP6TallTriad {n : Nat} (p q c d : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : ClockBudget 12 (c::d::R))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,2*p+5)::(.O,1)::(.W,q+2)::T,oddRelayFeed (c::d::R)⟩) :
    MacroAt (n+(3*coreCount (R.length+1)+39))
      ⟨.mBR,(.O,2)::(.W,2*p+2)::(.Z,0)::(.W,0)::(.Z,0)::(.W,q)::T,
        oddRelayFeed (clockSweep 12 (c::d::R))⟩ := by
  let k := coreCount (R.length+1)
  have B4 := clockBudgetMono (by decide : 4≤12) _ B
  obtain ⟨b,e,S,E,L,H⟩ := bP6TallCore (2*p+3) c d R
    ((.O,1)::(.W,q+2)::T) B4 h
  have C := clockBudgetSweep 4 8 (c::d::R) (by decide) B
  rw [E] at C
  have H1 := bP6FirstTallReturn (p+1) q b e T (corePack S) (by
    simpa only [Nat.mul_add,Nat.add_assoc] using H)
  obtain ⟨b2,e2,S2,E2,L2,H2⟩ := bP6TallCore (2*p+2) (2*b+1) (2*e+1) S
    ((.Z,0)::(.W,q+2)::T) (clockBudgetMono (by decide : 4≤8) _ C) (by
      simpa only [oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc] using H1)
  have C2 := clockBudgetSweep 4 4 ((2*b+1)::(2*e+1)::S) (by decide) C
  rw [E2] at C2
  have H3 := bP6SecondTallReturn p q b2 e2 T (corePack S2) H2
  obtain ⟨b3,e3,S3,E3,L3,H4⟩ := bP6TallCore (2*p+1) (2*b2+1) (2*e2+1) S2
    ((.O,1)::(.W,0)::(.Z,0)::(.W,q)::T) C2 (by
      simpa only [oddRelayFeed,corePack,Nat.add_assoc] using H3)
  have H5 := bP6ThirdTallReturn p b3 e3 ((.Z,0)::(.W,q)::T) (corePack S3) H4
  -- The third connector's second left word is W1, not a wide word.
  rw [show (12:Nat)=4+4+4 by decide,←clockSweep_add,←clockSweep_add,E,E2,E3]
  rw [L2,L] at H5
  have K : n+(k+(7+(k+25)))+k+7=n+(3*k+39) := by omega
  change MacroAt (n+(3*k+39)) _
  rw [K] at H5
  exact H5

#print axioms bP6TallTriad

#print axioms bP6TallDuo
def phase6BeforeSmall (p q a b c d e f : Nat) (xs : List Nat) : Config :=
  ⟨.mBR,(.O,2)::(.W,2*c+133)::(.O,1)::(.W,2*d+129)::(.O,1)::
       (.W,2*e+63)::(.O,1)::(.W,2*f+74)::phase6OddSuffix xs,
    oddRelayFeed [2*b+525,2*a+2103,233,2*p+4991,251113,2*q+1]⟩

private theorem p6WidthEq {x y : Nat} {xs ys : List Nat} (h : x=y) (j : xs=ys) :
    x::xs=y::ys := by cases h; cases j; rfl

private theorem p6SmallSweep12 (p q a b : Nat) :
    clockSweep 12 [2*b+525,2*a+2103,233,2*p+4991,251113,2*q+1]=
       [2*b+513,2*a+2055,41,2*p+4223,248041,2*q+12289] := by
  change [2*b+525-12,2*a+2103-48,233-192,2*p+4991-768,251113-3072,2*q+1+12288]=_
  exact p6WidthEq (by omega) (p6WidthEq (by omega) (p6WidthEq rfl (p6WidthEq (by omega)
    (p6WidthEq rfl (p6WidthEq (by omega) rfl)))))

private theorem p6SmallSweep8 (p q a : Nat) :
    clockSweep 8 [2*a+2055,41,2*p+4223,248041,2*q+12289]=
       [2*a+2047,9,2*p+4095,247529,2*q+14337] := by
  change [2*a+2055-8,41-32,2*p+4223-128,248041-512,2*q+12289+2048]=_
  exact p6WidthEq (by omega) (p6WidthEq rfl (p6WidthEq (by omega)
    (p6WidthEq rfl (p6WidthEq (by omega) rfl))))

set_option maxRecDepth 8192 in
/-- Finish the last two tall stages from the six-right-word mode.
The second stage has only two cores, so the remaining W10 is kept
intact for the independently verified thin-word recovery. -/
theorem bP6LastTallToThin {n : Nat} (p q a b c d e f : Nat) (xs : List Nat)
    (h : MacroAt n (phase6BeforeSmall p q a b c d e f xs)) :
    MacroAt (n+258038) (phase6Thin p (q+7105) a b c d e f xs) := by
  let T := (.O,1)::(.W,2*e+63)::(.O,1)::(.W,2*f+74)::phase6OddSuffix xs
  have B : ClockBudget 12 [2*b+525,2*a+2103,233,2*p+4991,251113,2*q+1] := by
    simp [ClockBudget,Nat.add_mod,Nat.mul_mod]
  have C : ClockBudget 8 [2*a+2055,41,2*p+4223,248041,2*q+12289] := by
    simp [ClockBudget,Nat.add_mod,Nat.mul_mod]
  have H := bP6TallTriad (c+64) (2*d+127) (2*b+525) (2*a+2103) [233,2*p+4991,251113,2*q+1] T B
    (by simpa only [phase6BeforeSmall,T,Nat.mul_add,Nat.add_assoc,show (2:Nat)*64+5=133 by decide] using h)
  have k5 : coreCount 5=73709 := by have Z := coreCount_formula 5; omega
  have k4 : coreCount 4=18413 := by have Z := coreCount_formula 4; omega
  simp only [p6SmallSweep12,List.length_cons,List.length_nil,show (0+1+1+1+1+1:Nat)=5 by decide,k5] at H
  have J := bP6SealLift (b+256) (2*a+2055)
    ((.W,2*c+130)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*d+127)::T)
    [41,2*p+4223,248041,2*q+12289] (by
      simpa only [Nat.mul_add,Nat.add_assoc,show (2:Nat)*256+1=513 by decide] using H)
  let U := (.Z,0)::(.W,0)::(.Z,0)::(.W,2*d+127)::T
  have K := bP6TallDuo (b+254) (2*c+128) (2*a+2055) 41 [2*p+4223,248041,2*q+12289] U C
    (by simpa only [U,Nat.mul_add,Nat.add_assoc,show (2:Nat)*254+5=513 by decide] using J)
  simp only [p6SmallSweep8,List.length_cons,List.length_nil,show (0+1+1+1+1:Nat)=4 by decide,k4] at K
  have F := bP6SealLift (a+1023) 9
    ((.W,2*b+511)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*c+128)::U)
    [2*p+4095,247529,2*q+14337] (by
      simpa only [Nat.mul_add,Nat.add_assoc,show (2:Nat)*1023+1=2047 by decide,
        show (2:Nat)*254+3=511 by decide,show (2:Nat)*64+2=130 by decide] using K)
  simpa only [phase6Thin,U,T,Nat.mul_add,Nat.add_assoc,show (2:Nat)*7105+127=14337 by decide] using F

#print axioms bP6LastTallToThin

/-- The final small tall corridor, W10 detour and unbounded odd
tail together finish the sixth reset. -/
theorem bP6LastTallToReset {n : Nat} (p q a b c d e f : Nat) (xs : List Nat)
    (h : MacroAt n (phase6BeforeSmall p q a b c d e f xs)) :
    MacroAt (n+(1380727+18*xs.length))
      ⟨.mBR,passWidthStack (phase6ResetWords p (q+7105) a b c d e f xs) passBase,[(.O,0)]⟩ := by
  have H := bP6LastTallToThin p q a b c d e f xs h
  have J := bPhase6ThinToReset p (q+7105) a b c d e f xs H
  have K : n+258038+(1122689+18*xs.length)=n+(1380727+18*xs.length) := by omega
  rwa [K] at J

#print axioms bP6LastTallToReset
/-- Debit every word in the departing prefix. In contrast with
clockSweep, the last word of this prefix is not a terminal word. -/
def p6PrefixDebit (j : Nat) : List Nat → List Nat
  | [] => []
  | c::R => (c-j)::p6PrefixDebit (4*j) R

@[simp] theorem p6PrefixDebit_length (j : Nat) (R : List Nat) :
    (p6PrefixDebit j R).length=R.length := by
  induction R generalizing j with
  | nil => rfl
  | cons c R ih => simp [p6PrefixDebit,ih]

def P6PrefixBudget (j : Nat) : List Nat → Prop
  | [] => True
  | c::R => c%2=1 ∧ j+1≤c ∧ P6PrefixBudget (4*j) R

theorem p6PrefixSweep (j : Nat) (U V : List Nat) (hn : V ≠ []) :
    clockSweep j (U++V) =
      p6PrefixDebit j U ++ clockSweep (j*4^U.length) V := by
  induction U generalizing j with
  | nil => simp [p6PrefixDebit]
  | cons c U ih =>
    have H : U++V ≠ [] := by intro E; exact hn ((List.append_eq_nil_iff.mp E).2)
    cases C : U++V with
    | nil => exact (H C).elim
    | cons d R =>
      simp only [List.cons_append,p6PrefixDebit,List.length_cons,Nat.pow_succ]
      change clockSweep j (c::(U++V))=_
      rw [C]
      change (c-j)::clockSweep (4*j) (d::R)=_
      rw [←C,ih]
      have K : 4*j*4^U.length=j*(4^U.length*4) := by ac_rfl
      rw [K]

theorem p6PrefixBudgetDebit (a b : Nat) (U : List Nat) (ha : a%2=0)
    (B : P6PrefixBudget (a+b) U) : P6PrefixBudget b (p6PrefixDebit a U) := by
  induction U generalizing a b with
  | nil => trivial
  | cons c U ih =>
    obtain ⟨H,J,K⟩ := B
    exact ⟨by omega,by omega,ih (4*a) (4*b) (by omega) (by simpa only [←Nat.mul_add] using K)⟩

theorem p6BudgetJoin (a b : Nat) (U V : List Nat) (hab : a≤b) (hn : V ≠ [])
    (B : P6PrefixBudget b U) (C : ClockBudget (a*4^U.length) V) :
    ClockBudget a (U++V) := by
  induction U generalizing a b with
  | nil => simpa using C
  | cons c U ih =>
    have H : U++V ≠ [] := by intro E; exact hn ((List.append_eq_nil_iff.mp E).2)
    have D : ClockBudget (4*a) (U++V) := ih (4*a) (4*b) (by omega) B.2.2 (by
      simpa only [List.length_cons,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_right_comm a,Nat.mul_comm a 4] using C)
    change ClockBudget a (c::(U++V))
    cases E : U++V with
    | nil => exact (H E).elim
    | cons d R => rw [E] at D; exact ⟨B.1,by have J := B.2.1; omega,D⟩

def p6TriadCharge (k : Nat) : Nat := 16*(4^k-1)

private theorem p6ChargeStep (k : Nat) :
    48*4^k+p6TriadCharge k=p6TriadCharge (k+1) := by
  have P : 1≤4^k := Nat.one_le_pow _ _ (by decide)
  unfold p6TriadCharge
  rw [Nat.pow_succ,Nat.mul_comm (4^k)]
  omega

def p6TallChainLeft (k p q : Nat) (T : List (TokL × Nat)) (U : List Nat) :
    List (TokL × Nat) :=
  match k,U with
  | k+1,c::R => p6TallChainLeft k ((c-17)/2) (2*p) ((.Z,0)::(.W,0)::(.Z,0)::(.W,q)::T)
      (p6PrefixDebit 48 R)
  | _,_ => (.O,2)::(.W,2*p+5)::(.O,1)::(.W,q+2)::T

def p6TriadChainTime (k v : Nat) : Nat := 72*4^v*(4^k-1)-11*k

private theorem p6PowLinear (k : Nat) : k+1≤4^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem p6TriadTimeStep (k v : Nat) (hv : 1≤v) :
    (3*coreCount (k+v)+39)+7+p6TriadChainTime k v=p6TriadChainTime (k+1) v := by
  let A := 4^k
  let B := 4^v
  let M := A*B
  have P : k+1≤A := p6PowLinear k
  have Q : 1≤B := Nat.one_le_pow _ _ (by decide)
  have L : k+1≤M := Nat.le_trans P (by
    change A≤A*B
    simpa using Nat.mul_le_mul_left A Q)
  have C := coreCount_formula (k+v)
  rw [Nat.pow_add] at C
  change coreCount (k+v)+19=72*M at C
  have X : B*(A-1)=M-B := by rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm B A]
  have Y : B*(A*4-1)=4*M-B := by rw [Nat.mul_sub,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm B A,Nat.mul_comm M]
  unfold p6TriadChainTime
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.pow_succ]
  change 3*coreCount (k+v)+39+7+(72*(B*(A-1))-11*k)=72*(B*(A*4-1))-11*(k+1)
  rw [X,Y]
  have LB : k≤M-B := by
    rw [←X]
    exact Nat.le_trans (by omega : k≤A-1) (by
      simpa using Nat.mul_le_mul_right (A-1) Q)
  have BM : B≤M := by
    change B≤A*B
    simpa using Nat.mul_le_mul_right B (show 1≤A by omega)
  have LC : k+1≤4*M-B := by omega
  omega

private theorem p6SweepZero (V : List Nat) : clockSweep 0 V=V := by
  induction V with
  | nil => rfl
  | cons c V ih => cases V <;> simp [clockSweep,ih]

/-- An arbitrary departing prefix passes through the three-core
cycle once per word. The shared surviving tail pays a single
exact clock charge rather than a separate charge per cycle. -/
theorem bP6TallChain {n : Nat} (p q : Nat) (T : List (TokL × Nat)) (U V : List Nat)
    (HV : 2≤V.length)
    (A : P6PrefixBudget 16 U) (B : ClockBudget (p6TriadCharge U.length) V)
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,2*p+5)::(.O,1)::(.W,q+2)::T,oddRelayFeed (U++V)⟩) :
    MacroAt (n+p6TriadChainTime U.length V.length)
      ⟨.mBR,p6TallChainLeft U.length p q T U,oddRelayFeed (clockSweep (p6TriadCharge U.length) V)⟩ := by
  generalize E : U.length = k
  induction k generalizing n p q T U V with
  | zero =>
    have H := List.length_eq_zero_iff.mp E
    subst U
    simpa [p6TallChainLeft,p6TriadChainTime,p6TriadCharge,p6SweepZero] using h
  | succ k ih =>
    cases U with
    | nil => simp at E
    | cons c U =>
      have UK : U.length=k := by simpa using E
      have V0 : V≠[] := by intro V0; simp [V0] at HV
      have UV0 : U++V≠[] := by intro E; exact V0 ((List.append_eq_nil_iff.mp E).2)
      have L : (U++V).length=k+V.length := by simp [UK]
      rw [E] at B
      have S : p6TriadCharge (k+1)=48*4^k+p6TriadCharge k := (p6ChargeStep k).symm
      have aa : 1≤4^k := Nat.one_le_pow _ _ (by decide)
      have BB : ClockBudget (12*4^(k+1)) V := by
        change ClockBudget (p6TriadCharge (k+1)) V at B
        exact clockBudgetMono (by rw [S,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_right_comm 12]; omega) _ B
      have C : ClockBudget 12 ((c::U)++V) := p6BudgetJoin 12 16 (c::U) V (by decide) V0 A (by
        simpa only [E] using BB)
      have Rform : clockSweep 12 ((c::U)++V)=
          (c-12)::(p6PrefixDebit 48 U++clockSweep (48*4^k) V) := by
        change clockSweep 12 (c::(U++V))=_
        cases H : U++V with
        | nil => exact (UV0 H).elim
        | cons d R =>
          change clockSweep 12 (c::d::R)=_
          change (c-12)::clockSweep 48 (d::R)=_
          rw [←H,p6PrefixSweep 48 U V V0,UK]
      obtain ⟨b,be⟩ : ∃ b, c-12=2*b+5 := by
        obtain ⟨o,j⟩ := A.1, A.2.1
        exact ⟨(c-17)/2,by omega⟩
      have bl : b=(c-17)/2 := by have H := A.2.1; omega
      generalize XR : p6PrefixDebit 48 U++clockSweep (48*4^k) V = X at Rform
      have Xl : X.length=k+V.length := by rw [←XR,List.length_append,p6PrefixDebit_length,clockSweep_length,UK]
      cases Y : U++V with
      | nil => exact (UV0 Y).elim
      | cons d R =>
        have HK : R.length+1=k+V.length := by simpa [Y] using L
        have J := bP6TallTriad p q c d R T (by simpa only [List.cons_append,Y] using C)
          (by simpa only [List.cons_append,Y] using h)
        have Rform2 : clockSweep 12 (c::d::R)=(2*b+5)::X := by simpa only [be,List.cons_append,Y] using Rform
        rw [HK,Rform2] at J
        cases X with
        | nil => simp at Xl; omega
        | cons f X =>
          have G := bP6SealLift (b+2) f
            ((.W,2*p+2)::(.Z,0)::(.W,0)::(.Z,0)::(.W,q)::T) X (by
              simpa only [Nat.mul_add,Nat.add_assoc] using J)
          rw [←XR] at G
          have A1 : P6PrefixBudget 16 (p6PrefixDebit 48 U) :=
            p6PrefixBudgetDebit 48 16 U (by decide) A.2.2
          have B1 : ClockBudget (p6TriadCharge k) (clockSweep (48*4^k) V) := by
            change ClockBudget (p6TriadCharge (k+1)) V at B
            rw [S] at B
            exact clockBudgetSweep (48*4^k) (p6TriadCharge k) V (by omega) B
          have HL : (p6PrefixDebit 48 U).length=k := by simp [UK]
          have I := ih b (2*p) ((.Z,0)::(.W,0)::(.Z,0)::(.W,q)::T)
            (p6PrefixDebit 48 U) (clockSweep (48*4^k) V) (by simpa using HV) A1
            (by simpa only [HL] using B1)
            (by simpa only [Nat.mul_add,Nat.add_assoc] using G) HL
          simp only [clockSweep_length,clockSweep_add,←S,bl] at I
          have K : n+(3*coreCount (k+V.length)+39)+7+p6TriadChainTime k V.length=
              n+p6TriadChainTime (k+1) V.length := by
            have Tm := p6TriadTimeStep k V.length (by omega)
            omega
          simp only [Nat.add_assoc] at K I
          rw [K] at I
          exact I

#print axioms p6PrefixSweep
#print axioms bP6TallChain
theorem p6PrefixBudgetMono (a b : Nat) (U : List Nat) (h : a≤b) (B : P6PrefixBudget b U) :
    P6PrefixBudget a U := by
  induction U generalizing a b with
  | nil => trivial
  | cons c U ih =>
    obtain ⟨o,j,K⟩ := B
    exact ⟨o,by omega,ih (4*a) (4*b) (by omega) K⟩

def p6GeneratedWidths (k p q : Nat) (T U : List Nat) : List Nat :=
  match k,U with
  | k+1,c::R => p6GeneratedWidths k ((c-17)/2) (p-1) (q::T) (p6PrefixDebit 48 R)
  | _,_ => (2*p+1)::(2*q+3)::T.map (fun v => 2*v+3)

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

/-- From the first lifted tall frame, run the variable-length
third-core chain, take two further lifts, and finish reset six.
The eight survivor widths specify the input to the fixed suffix. -/
theorem bP6LiftedToReset {n : Nat} (p q a b c d u v : Nat) (U V T : List Nat)
    (P : 36≤p) (H : U≠[]) (A : P6PrefixBudget 88 U)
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
  obtain ⟨j,k,xs,J,K,X,E,Hw⟩ := p6TallChainLeftOdd U.length p q T U rfl A P
  have K0 := K W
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

#print axioms bP6LiftedToReset

/-- The sixth reset is reduced to explicit arithmetic on the
restart packet. No macro-reachability premise between the two
resets is required. -/
theorem bP6RestartClosed {n : Nat}
    (a p q j u v r s c d : Nat) (xs U V : List Nat)
    (I : P6InsertBudget p q xs)
    (B : ClockBudget (peelCharge 46 xs.length) [2*a+1,9])
    (J : 36≤j) (H : U≠[]) (A : P6PrefixBudget 88 U)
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
    obtain ⟨e,f,ys,l,g0,N⟩ := bP6LiftedToReset j z r s c d u v U V [] J H A C S R2
    have l0 : ys.length=U.length := by simpa using l
    refine ⟨e,f,ys,l0,g0,?_⟩
    rw [l0] at N
    have Kt : n+(3456*arcPow xs+38-xs.length)+7+(p6TriadChainTime U.length 8+1380741+18*U.length)=
        n+((3456*arcPow xs+38-xs.length)+p6TriadChainTime U.length 8+1380748+18*U.length) := by omega
    rwa [Kt] at N

#print axioms bP6RestartClosed
