section

/-- An underfunded tall rail with residue 9 mod 16 reaches a W2 leaf
through child 2. This arithmetic does not assert reachability of the
starting frame or a continuation from the leaf. -/
theorem dTwoShallowLeafDigits (m w : Nat)
    (H : w ≤ 4^(m+2)) (M : w%16=9) :
    (agedTallDigits (m+1) w).2=1 ∧
    ∃ ds, (agedTallDigits (m+1) w).1=ds++[2] := by
  induction m generalizing w with
  | zero =>
    have E : w=9 := by change w ≤ 16 at H; omega
    subst w
    exact ⟨by decide, [], by decide⟩
  | succ m ih =>
    let P : Nat := 4^(m+2)
    let k : Nat := if 3*P+1≤w then 3 else if 2*P+1≤w then 2 else if P+1≤w then 1 else 0
    have H' : w≤4*P := by
      change w≤4^(m+2+1) at H
      rwa [Nat.pow_succ,Nat.mul_comm] at H
    have Po : P%16=0 := by
      dsimp [P]
      rw [Nat.pow_add]
      omega
    have bk : k*P≤w ∧ w-k*P≤P := by
      dsimp [k]
      split
      · omega
      · split
        · omega
        · split <;> omega
    have MK : (k*P)%16=0 := by rw [Nat.mul_mod,Po,Nat.mul_zero]
    have M' : (w-k*P)%16=9 := by omega
    obtain ⟨F,L,E⟩ := ih (w-k*P) bk.2 M'
    change (agedTallDigits (m+1) (w-k*P)).2=1 ∧
      ∃ ds, k::(agedTallDigits (m+1) (w-k*P)).1=ds++[2]
    exact ⟨F,k::L,by simp [E]⟩

theorem dTwoShallowLeafArithmetic (m w : Nat)
    (E : w+dTwoShallowDeficit+1=4^(m+2)) :
    (agedTallDigits (m+1) w).2=1 ∧
    ∃ ds, (agedTallDigits (m+1) w).1=ds++[2] := by
  have P : 4^(m+2)%16=0 := by rw [Nat.pow_add]; omega
  have K : (dTwoShallowDeficit+1)%16=7 := by decide
  apply dTwoShallowLeafDigits m w (by omega)
  omega

#print axioms dTwoShallowLeafDigits
#print axioms dTwoShallowLeafArithmetic
end

section

/-- Conditional machine-level reduction of the shallow failed tall core.
The marked physical W2 and its neighboring left prefix differ from the
previous buried-depletion bypass. Only the marked rail may be unpaid. -/
theorem bTallShallowReachLeaf {n : Nat} (a w m : Nat) (A R : List Nat)
    (T : List (TokL × Nat)) (L : A.length=m+1) (NR : R≠[])
    (E : w+dTwoShallowDeficit+1=4^(m+2))
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (A++w::R)⟩) :
    ∃ b c S U, b%2=1 ∧ S.length=R.length ∧ S≠[] ∧ ClockBudget 4 (5::S) ∧
      MacroAt (n+agedDescentTime R.length (agedTallDigits A.length w).1)
        ⟨.mBR,(.O,2)::(.W,b+2)::(.O,1)::(.W,0)::(.Z,0)::(.W,c)::U,oddRelayFeed (1::S)⟩ := by
  have P : 4^(m+2)%16=0 := by rw [Nat.pow_add]; omega
  have K : (dTwoShallowDeficit+1)%16=7 := by decide
  have M : w%16=9 := by omega
  obtain ⟨F,ds,D⟩ := dTwoShallowLeafDigits m w (by omega) M
  rw [←L] at F D
  obtain ⟨b,S,U,LS,NS,B,Odd,_Z,Path,_Data,At⟩ :=
    bTallAgedDescent a w A R T NR (by omega) V H
  rw [D,List.foldl_append] at Odd
  have Odd' : b%2=1 := by simpa using Odd
  rw [D] at Path
  obtain ⟨c,X,_,Tail⟩ := Path.split
  cases Tail with
  | cons c z k X Tail =>
    cases Tail
    rw [F] at At
    exact ⟨2*z+3-2,c,S,X,Odd',LS,NS,B,At⟩

#print axioms bTallShallowReachLeaf
end

/-- The first two right words reenter a tall core in fourteen macros.
The left suffix is untouched and the external left width has no parity premise. -/
set_option maxRecDepth 8192 in
theorem bTallTwoWordReentry {n : Nat} (a b c : Nat)
    (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩) :
    MacroAt (n+14) ⟨.mBR,(.O,2)::(.W,2*b+3)::(.O,1)::(.W,1)::(.O,1)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*c+1)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,a+2)::T,(.O,0)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,a+2)::T,(.Z,0)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mBR,(.O,3)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,a+2)::T,(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,a+2)::T,(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2)::(.O,1)::(.W,a+2)::T,(.Z,0)::(.O,0)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,a+2)::T,(.O,0)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,a+2)::T,(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,1)::(.O,1)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,a+2)::T,(.W,2*b+3)::(.O,1)::(.W,2*c+1)::R⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mAR,(.O,0)::(.W,2*b+4)::(.O,1)::(.W,1)::(.O,1)::(.W,a+2)::T,(.O,1)::(.W,2*c+1)::R⟩ := .next h11 (by core_step)
  have h13 : MacroAt (n+13) ⟨.mFL,(.O,0)::(.W,2*b+4)::(.O,1)::(.W,1)::(.O,1)::(.W,a+2)::T,(.Z,0)::(.O,0)::(.W,2*c+1)::R⟩ := .next h12 (by core_step)
  have h14 : MacroAt (n+14) ⟨.mBR,(.O,2)::(.W,2*b+3)::(.O,1)::(.W,1)::(.O,1)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*c+1)::R⟩ := .next h13 (by core_step)
  exact h14

#print axioms bTallTwoWordReentry
