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

set_option maxRecDepth 8192 in
/-- The first two right words reenter a tall core in fourteen macros.
The left suffix is untouched and the external left width has no parity premise. -/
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

section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-- All deeper instances repeat child 3 before a single fixed finite
descent word. The tail has 291 digits, independent of the scale. -/
theorem dTwoShallowRepeatedDigit (j : Nat) :
    agedTallDigits (j+291) (4^(j+292)-dTwoShallowDeficit-1) =
      let base := agedTallDigits 291 (4^292-dTwoShallowDeficit-1)
      (List.replicate j 3 ++ base.1,base.2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let P : Nat := 4^(j+292)
    let w : Nat := 4*P-dTwoShallowDeficit-1
    have H : dTwoShallowDeficit+2≤P := by
      exact Nat.le_trans (by decide : dTwoShallowDeficit+2≤4^292)
        (Nat.pow_le_pow_right (by decide : 0<4) (by omega))
    have D : 3*P+1≤w := by dsimp only [w]; omega
    have E : w-3*P=P-dTwoShallowDeficit-1 := by dsimp only [w]; omega
    have Ew : 4^(j+1+292)-dTwoShallowDeficit-1=w := by
      rw [show j+1+292=(j+292)+1 by omega,Nat.pow_succ,Nat.mul_comm]
    rw [Ew]
    change (let k := if 3*P+1≤w then 3 else if 2*P+1≤w then 2 else if P+1≤w then 1 else 0
            let F := agedTallDigits (j+291) (w-k*P)
            (k::F.1,F.2)) = _
    simp only [if_pos D,E,show P-dTwoShallowDeficit-1=4^(j+292)-dTwoShallowDeficit-1 from rfl,ih,
      List.replicate_succ,List.cons_append]
#print axioms dTwoShallowRepeatedDigit
end

section
/-- The extra high base-four digits have a geometric clock.
The identity is stated in a form that cannot truncate a subtraction. -/
theorem dTwoShallowRepeatedTime (r j : Nat) (tail : List Nat) :
    agedDescentTime r (List.replicate j 3++tail)+11*j+72*4^(r+tail.length)=
      72*4^(r+tail.length+j)+agedDescentTime r tail := by
  induction j with
  | zero => simp [Nat.add_comm]
  | succ j ih =>
    simp only [List.replicate_succ,List.cons_append,agedDescentTime,tallChildOffset,
      List.length_append,List.length_replicate]
    have K := coreCount_formula (j+tail.length+r)
    rw [show j+tail.length+r=r+tail.length+j by omega] at K ⊢
    rw [show r+tail.length+(j+1)=(r+tail.length+j)+1 by omega,Nat.pow_succ]
    have M : 72*(4^(r+tail.length+j)*4)=4*(72*4^(r+tail.length+j)) := by ac_rfl
    rw [M]
    omega
#print axioms dTwoShallowRepeatedTime
end

section
/-- The descended W2 leaf consumes two right words and exposes a tall
packet whose *real* budget pays. This is still only one local reentry,
not the unwind or complete return to the donor section. -/
theorem bTallShallowReachPaying {n : Nat} (a w m : Nat) (A R : List Nat)
    (T : List (TokL × Nat)) (L : A.length=m+1) (LR : 2≤R.length)
    (E : w+dTwoShallowDeficit+1=4^(m+2))
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (A++w::R)⟩) :
    ∃ b p c U S, 17≤p ∧ S.length+1=R.length ∧ ClockBudget 4 S ∧
      MacroAt (n+agedDescentTime R.length (agedTallDigits A.length w).1+14)
        ⟨.mBR,(.O,2)::(.W,p)::(.O,1)::(.W,1)::(.O,1)::(.W,b+2)::
          (.O,1)::(.W,0)::(.Z,0)::(.W,c)::U,oddRelayFeed S⟩ := by
  obtain ⟨b,c,S,U,_Odd,LS,_NS,B,At⟩ :=
    bTallShallowReachLeaf a w m A R T L (by intro Z; simp [Z] at LR) E V H
  cases S with
  | nil => simp at LS; omega
  | cons p S =>
    cases S with
    | nil => simp at LS; omega
    | cons q S =>
      have B16 : ClockBudget 16 (p::q::S) := B.2.2
      have P : p%2=1 ∧ 17≤p := ⟨B16.1,B16.2.1⟩
      have B64 : ClockBudget 64 (q::S) := B16.2.2
      have Q : q%2=1 := by cases S <;> first | exact B64 | exact B64.1
      have Ep : 2*((p-3)/2)+3=p := by omega
      have Eq : 2*(q/2)+1=q := by omega
      refine ⟨b,p,c,U,q::S,P.2,by simpa using LS,clockBudgetMono (by decide : 4≤64) _ B64,?_⟩
      have K := bTallTwoWordReentry b ((p-3)/2) (q/2) ((.O,1)::(.W,0)::(.Z,0)::(.W,c)::U)
        (corePack S) (by simpa only [Ep,Eq,oddRelayFeed,corePack] using At)
      simpa only [Ep,Eq,oddRelayFeed] using K
#print axioms bTallShallowReachPaying
end

section
/-- The later buried-depletion rail has a different high-digit itinerary,
but the same terminal W2 and last child 2 as the shallow family. -/
theorem dTwoLaterBuriedLeafResidue (m w : Nat)
    (E : 3*(w+1)+76250530=4^(m+2)) :
    w≤4^(m+2) ∧ w%16=9 := by
  have P3 (k : Nat) : (4:Nat)^k%3=1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  have P : (4:Nat)^(m+2)%48=16 := by
    rw [Nat.pow_add]
    change (4^m*16)%48=16
    have X := P3 m
    omega
  omega

theorem dTwoLaterBuriedLeafDigits (m w : Nat)
    (E : 3*(w+1)+76250530=4^(m+2)) :
    (agedTallDigits (m+1) w).2=1 ∧
    ∃ ds, (agedTallDigits (m+1) w).1=ds++[2] := by
  obtain ⟨B,M⟩ := dTwoLaterBuriedLeafResidue m w E
  exact dTwoShallowLeafDigits m w B M
#print axioms dTwoLaterBuriedLeafResidue
#print axioms dTwoLaterBuriedLeafDigits
end

/-- Conditional machine-level reduction of a failed tall core.
The same exit leaf applies to any underfunded width whose stored
residue is 9 mod 16. Only one rail may be unpaid. -/
theorem bTallResidueNineReachLeaf {n : Nat} (a w m : Nat) (A R : List Nat)
    (T : List (TokL × Nat)) (L : A.length=m+1) (NR : R≠[])
    (Bound : w≤4^(m+2)) (M : w%16=9)
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (A++w::R)⟩) :
    ∃ b c S U, b%2=1 ∧ S.length=R.length ∧ S≠[] ∧ ClockBudget 4 (5::S) ∧
      MacroAt (n+agedDescentTime R.length (agedTallDigits A.length w).1)
        ⟨.mBR,(.O,2)::(.W,b+2)::(.O,1)::(.W,0)::(.Z,0)::(.W,c)::U,oddRelayFeed (1::S)⟩ := by
  obtain ⟨F,ds,D⟩ := dTwoShallowLeafDigits m w Bound M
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


theorem bTallResidueNineReachPaying {n : Nat} (a w m : Nat) (A R : List Nat)
    (T : List (TokL × Nat)) (L : A.length=m+1) (LR : 2≤R.length)
    (Bound : w≤4^(m+2)) (M : w%16=9)
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (A++w::R)⟩) :
    ∃ b p c U S, 17≤p ∧ S.length+1=R.length ∧ ClockBudget 4 S ∧
      MacroAt (n+agedDescentTime R.length (agedTallDigits A.length w).1+14)
        ⟨.mBR,(.O,2)::(.W,p)::(.O,1)::(.W,1)::(.O,1)::(.W,b+2)::
          (.O,1)::(.W,0)::(.Z,0)::(.W,c)::U,oddRelayFeed S⟩ := by
  obtain ⟨b,c,S,U,_Odd,LS,_NS,B,At⟩ :=
    bTallResidueNineReachLeaf a w m A R T L (by intro Z; simp [Z] at LR) Bound M V H
  cases S with
  | nil => simp at LS; omega
  | cons p S =>
    cases S with
    | nil => simp at LS; omega
    | cons q S =>
      have B16 : ClockBudget 16 (p::q::S) := B.2.2
      have P : p%2=1 ∧ 17≤p := ⟨B16.1,B16.2.1⟩
      have B64 : ClockBudget 64 (q::S) := B16.2.2
      have Q : q%2=1 := by cases S <;> first | exact B64 | exact B64.1
      have Ep : 2*((p-3)/2)+3=p := by omega
      have Eq : 2*(q/2)+1=q := by omega
      refine ⟨b,p,c,U,q::S,P.2,by simpa using LS,clockBudgetMono (by decide : 4≤64) _ B64,?_⟩
      have K := bTallTwoWordReentry b ((p-3)/2) (q/2) ((.O,1)::(.W,0)::(.Z,0)::(.W,c)::U)
        (corePack S) (by simpa only [Ep,Eq,oddRelayFeed,corePack] using At)
      simpa only [Ep,Eq,oddRelayFeed] using K

#print axioms bTallResidueNineReachLeaf
#print axioms bTallResidueNineReachPaying

section
/-- The later buried family has a homogeneous second-child corridor
above its fixed 13-digit floor. This is exact clock-width arithmetic. -/
theorem dTwoLaterBuriedRepeatedDigit (j : Nat) :
    agedTallDigits (j+13) ((4^(j+14)-76250530)/3-1) =
      (List.replicate j 1++[0,3,3,1,0,1,2,0,0,0,3,0,2],1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    let P : Nat := 4^(j+14)
    let w : Nat := (4*P-76250530)/3-1
    have H : 76250536≤P :=
      Nat.le_trans (by decide : 76250536≤4^14)
        (Nat.pow_le_pow_right (by decide : 0<4) (by omega))
    have D1 : P+1≤w := by dsimp only [w]; omega
    have D2 : ¬2*P+1≤w := by dsimp only [w]; omega
    have D3 : ¬3*P+1≤w := by dsimp only [w]; omega
    have E : w-P=(P-76250530)/3-1 := by dsimp only [w]; omega
    have Ew : (4^(j+1+14)-76250530)/3-1=w := by
      rw [show j+1+14=(j+14)+1 by omega,Nat.pow_succ,Nat.mul_comm]
    rw [Ew]
    change (let k := if 3*P+1≤w then 3 else if 2*P+1≤w then 2 else if P+1≤w then 1 else 0
            let F := agedTallDigits (j+13) (w-k*P)
            (k::F.1,F.2)) = _
    simp only [if_neg D3,if_neg D2,if_pos D1,Nat.one_mul,E,
      show (P-76250530)/3-1=(4^(j+14)-76250530)/3-1 from rfl,ih,
      List.replicate_succ,List.cons_append]
#print axioms dTwoLaterBuriedRepeatedDigit
end

section
/-- The extra high base-four digits have a geometric clock.
The identity is stated in a form that cannot truncate a subtraction. -/
theorem dTwoLaterBuriedRepeatedTime (r j : Nat) (tail : List Nat) :
    agedDescentTime r (List.replicate j 1++tail)+5*j+24*4^(r+tail.length)=
      24*4^(r+tail.length+j)+agedDescentTime r tail := by
  induction j with
  | zero => simp [Nat.add_comm]
  | succ j ih =>
    simp only [List.replicate_succ,List.cons_append,agedDescentTime,tallChildOffset,Nat.one_mul,
      List.length_append,List.length_replicate]
    have K := coreCount_formula (j+tail.length+r)
    rw [show j+tail.length+r=r+tail.length+j by omega] at K ⊢
    rw [show r+tail.length+(j+1)=(r+tail.length+j)+1 by omega,Nat.pow_succ]
    have M : 24*(4^(r+tail.length+j)*4)=4*(24*4^(r+tail.length+j)) := by ac_rfl
    rw [M]
    omega
#print axioms dTwoLaterBuriedRepeatedTime
end
