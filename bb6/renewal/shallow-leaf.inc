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

section
private theorem leafClockSweepZero (V : List Nat) : clockSweep 0 V=V := by
  induction V with
  | nil => rfl
  | cons c V ih => cases V <;> simp [clockSweep,ih]
private theorem leafPrefixLength (j : Nat) (A : List Nat) :
    (sweepOlderPrefix j A).length=A.length := by
  induction A generalizing j with
  | nil => rfl
  | cons a A ih => simp only [sweepOlderPrefix,List.length_cons,ih]

private theorem dTwoRailDigitFacts (m w : Nat) (O : w%2=1) :
    let d := agedNextDigit (m+1) w*4^(m+1)
    d≤w ∧ (w-d)%2=1 := by
  let k := agedNextDigit (m+1) w
  let P := 4^(m+1)
  have PE : P%2=0 := by
    dsimp [P]
    rw [Nat.pow_succ]
    omega
  have K : k*P≤w := by
    dsimp [k,agedNextDigit,P]
    split
    · omega
    · split
      · omega
      · split <;> omega
  have KE : (k*P)%2=0 := by rw [Nat.mul_mod,PE,Nat.mul_zero]
  exact ⟨K,by change (w-k*P)%2=1; omega⟩

/-- All of the right tail's debits from a marked-rail descent are
one clock sweep. Its debit is four times the exact width the marked
rail lost. This works independently of the shape or values on the left. -/
theorem dTwoAgedLeafTailSweep (A : List Nat) (a w : Nat) (R : List Nat)
    (T : List (TokL × Nat)) (O : w%2=1) :
    (agedLeafData A.length a w A R T).2.1 =
      clockSweep (4*(w-(agedTallDigits A.length w).2)) R ∧
    (agedTallDigits A.length w).2≤w := by
  generalize EL : A.length=m
  induction m generalizing A a w R T with
  | zero =>
    cases A with
    | nil => simp [agedLeafData,agedTallDigits,leafClockSweepZero]
    | cons h A => simp at EL
  | succ m ih =>
    cases A with
    | nil => simp at EL
    | cons c A =>
      have EA : A.length=m := by simpa using EL
      let k := agedNextDigit (m+1) w
      let d := k*4^(m+1)
      let T' := tallChildSuffix a T k
      let A' := sweepOlderPrefix (4*k) A
      let w' := w-d
      have L : A'.length=m := (leafPrefixLength _ _).trans EA
      have D : (4*k)*4^m=d := by dsimp [d]; rw [Nat.pow_succ]; ac_rfl
      obtain ⟨DK,OD⟩ := dTwoRailDigitFacts m w O
      change d≤w at DK
      change w'%2=1 at OD
      have J : (agedTallDigits (m+1) w).2=(agedTallDigits m w').2 := rfl
      have H := ih A' (2*((c-5)/2)+3-k) w' (clockSweep (4*d) R) T' OD L
      have H' : (agedLeafData (m+1) a w (c::A) R T).2.1 =
          (agedLeafData m (2*((c-5)/2)+3-k) w' A' (clockSweep (4*d) R) T').2.1 := by
        simp only [agedLeafData]; change _ = _; rw [D]
      rw [J,H',H.1,clockSweep_add]
      have B : (agedTallDigits m w').2≤w' := H.2
      have E : 4*(w'-(agedTallDigits m w').2)+4*d=4*(w-(agedTallDigits m w').2) := by
        dsimp only [w'] at B ⊢
        omega
      constructor
      · congr 2
        omega
      · dsimp only [w'] at B
        omega

#print axioms dTwoAgedLeafTailSweep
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
      S=clockSweep (4*(w-1)) R ∧
      MacroAt (n+agedDescentTime R.length (agedTallDigits A.length w).1)
        ⟨.mBR,(.O,2)::(.W,b+2)::(.O,1)::(.W,0)::(.Z,0)::(.W,c)::U,oddRelayFeed (1::S)⟩ := by
  obtain ⟨F,ds,D⟩ := dTwoShallowLeafDigits m w Bound M
  rw [←L] at F D
  obtain ⟨b,S,U,LS,NS,B,Odd,_Z,Path,Data,At⟩ :=
    bTallAgedDescent a w A R T NR (by omega) V H
  have TailSweep := (dTwoAgedLeafTailSweep A a w R T (by omega)).1
  rw [Data,F] at TailSweep
  rw [D,List.foldl_append] at Odd
  have Odd' : b%2=1 := by simpa using Odd
  rw [D] at Path
  obtain ⟨c,X,_,Tail⟩ := Path.split
  cases Tail with
  | cons c z k X Tail =>
    cases Tail
    rw [F] at At
    exact ⟨2*z+3-2,c,S,X,Odd',LS,NS,B,TailSweep,At⟩


theorem bTallResidueNineReachPaying {n : Nat} (a w m : Nat) (A R : List Nat)
    (T : List (TokL × Nat)) (L : A.length=m+1) (LR : 2≤R.length)
    (Bound : w≤4^(m+2)) (M : w%16=9)
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (A++w::R)⟩) :
    ∃ b p c U S, p%2=1 ∧ 17≤p ∧ S.length+1=R.length ∧ ClockBudget 64 S ∧
      clockSweep (4*(w-1)) R=p::S ∧
      MacroAt (n+agedDescentTime R.length (agedTallDigits A.length w).1+14)
        ⟨.mBR,(.O,2)::(.W,p)::(.O,1)::(.W,1)::(.O,1)::(.W,b+2)::
          (.O,1)::(.W,0)::(.Z,0)::(.W,c)::U,oddRelayFeed S⟩ := by
  obtain ⟨b,c,S,U,_Odd,LS,_NS,B,TailSweep,At⟩ :=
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
      refine ⟨b,p,c,U,q::S,P.1,P.2,by simpa using LS,B64,TailSweep.symm,?_⟩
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
section
set_option maxHeartbeats 0
private def laterBuriedFloor : List Nat := [0,3,3,1,0,1,2,0,0,0,3,0,2]

private def leafDigitValue : List Nat → Nat
  | [] => 0
  | k::ks => k*4^ks.length+leafDigitValue ks

private theorem leafClockWeighted (r : Nat) (ks : List Nat) :
    agedDescentTime r ks+19*ks.sum =
      72*4^r*leafDigitValue ks+(ks.map tallChildOffset).sum := by
  induction ks with
  | nil => simp [agedDescentTime,leafDigitValue]
  | cons k ks ih =>
    have E := congrArg (fun x : Nat => k*x) (coreCount_formula (ks.length+r))
    simp only [Nat.mul_add] at E
    simp only [agedDescentTime,List.sum_cons,List.map_cons,leafDigitValue,Nat.mul_add]
    calc
      _ = (k*coreCount (ks.length+r)+k*19)+(agedDescentTime r ks+19*ks.sum)+tallChildOffset k := by ac_rfl
      _ = _ := by
        rw [E,ih,Nat.pow_add]
        ac_rfl

private theorem laterBuriedFloorClock (r : Nat) :
    agedDescentTime r laterBuriedFloor = 1153109520*4^r+1 := by
  have E := leafClockWeighted r laterBuriedFloor
  change agedDescentTime r laterBuriedFloor+285 = 72*4^r*16015410+286 at E
  have K : 72*4^r*16015410=1153109520*4^r := by omega
  rw [K] at E
  omega

/-- Exact location of the W2 leaf in macro time, once the later
buried phase has reached its failed tall core. The signed constant is
kept on the other side of the equation. -/
theorem dTwoLaterBuriedDescentClock (r j : Nat) :
    agedDescentTime r (agedTallDigits (j+13) ((4^(j+14)-76250530)/3-1)).1+
      5*j+457503216*4^r = 24*4^(r+13+j)+1 := by
  rw [dTwoLaterBuriedRepeatedDigit]
  change agedDescentTime r (List.replicate j 1++laterBuriedFloor)+
      5*j+457503216*4^r = 24*4^(r+13+j)+1
  have H := dTwoLaterBuriedRepeatedTime r j laterBuriedFloor
  rw [laterBuriedFloorClock] at H
  change _+24*4^(r+13)=24*4^(r+13+j)+(1153109520*4^r+1) at H
  rw [Nat.pow_add 4 r 13,show (4:Nat)^13=67108864 by decide,
    show ∀ v : Nat, 24*(v*67108864)=1610612736*v by intro v; omega] at H
  omega

#print axioms dTwoLaterBuriedDescentClock
end
section
/-- Having completed the W2 reentry, the next whole B core pays.
Its duration depends only on the number of words originally after
the mark, not on the scale or the widths on the left. -/
theorem bTallResidueNineAcrossPaying {n : Nat} (a w m : Nat) (A R : List Nat)
    (T : List (TokL × Nat)) (L : A.length=m+1) (LR : 2≤R.length)
    (Bound : w≤4^(m+2)) (M : w%16=9)
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (A++w::R)⟩) :
    let start := n+agedDescentTime R.length (agedTallDigits A.length w).1+14
    let time := coreCount (R.length-2)
    ∃ b p c U S v Zs, p%2=1 ∧ 17≤p ∧ ClockBudget 60 (v::Zs) ∧
      clockSweep (4*(w-1)) R=p::S ∧ clockSweep 4 S=v::Zs ∧
      (let left := (.O,1)::(.W,1)::(.O,1)::(.W,b+2)::
                    (.O,1)::(.W,0)::(.Z,0)::(.W,c)::U
       MacroAt (start+time) ⟨.mBR,(.O,1)::(.W,p-1)::left,(.W,v+1)::corePack Zs⟩ ∧
       CoreShield left start time ∧ CoreNoEThree start time) := by
  obtain ⟨b,p,c,U,S,Odd,P,LS,BS,Sweep,At⟩ :=
    bTallResidueNineReachPaying a w m A R T L LR Bound M V H
  cases S with
  | nil => exact False.elim BS
  | cons s S =>
    obtain ⟨v,Zs,E,plan⟩ := corePlanOfBudget s S (clockBudgetMono (by decide : 4≤64) _ BS)
    have Len : S.length=R.length-2 := by simp at LS; omega
    let left := (.O,1)::(.W,1)::(.O,1)::(.W,b+2)::(.O,1)::(.W,0)::(.Z,0)::(.W,c)::U
    let start := n+agedDescentTime R.length (agedTallDigits A.length w).1+14
    have In : MacroAt start ⟨.mBR,(.O,2)::(.W,(p-2)+2)::left,oddRelayFeed (s::S)⟩ := by
      simpa only [left,start,show p-2+2=p by omega] using At
    have Run := plan.runWithNoEThree (p-2) start left In
    have SweepBudget := clockBudgetSweep 4 60 (s::S) (by decide) BS
    rw [E] at SweepBudget
    refine ⟨b,p,c,U,s::S,v,Zs,Odd,P,SweepBudget,Sweep,E,?_⟩
    rw [←Len]
    simpa only [left,start,show p-2+1=p-1 by omega] using Run

#print axioms bTallResidueNineAcrossPaying
end
section
/-- The first paid reentry leaves sixty units of right reserve.
The O2 turn takes seven macros and immediately pays for a second
whole tall core, still with the same right packet length. -/
theorem bTallResidueNineAcrossSecond {n : Nat} (a w m : Nat) (A R : List Nat)
    (T : List (TokL × Nat)) (L : A.length=m+1) (LR : 3≤R.length)
    (Bound : w≤4^(m+2)) (M : w%16=9)
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (A++w::R)⟩) :
    let start := n+agedDescentTime R.length (agedTallDigits A.length w).1+14
    let time := coreCount (R.length-2)
    ∃ b p c U v Zs, 17≤p ∧ p%2=1 ∧ ClockBudget 56 (v::Zs) ∧
      clockSweep 8 ((clockSweep (4*(w-1)) R).drop 1)=v::Zs ∧
      MacroAt (start+time+7+time) ⟨.mBR,(.O,1)::(.W,p-2)::(.Z,0)::(.W,1)::
        (.O,1)::(.W,b+2)::(.O,1)::(.W,0)::(.Z,0)::(.W,c)::U,(.W,v+1)::corePack Zs⟩ := by
  obtain ⟨b,p,c,U,S,v,Zs,Odd,P,B60,Sweep,E,At,_,_⟩ :=
    bTallResidueNineAcrossPaying a w m A R T L (by omega) Bound M V H
  have SL : S.length+1=R.length := by
    have Q := clockSweep_length (4*(w-1)) R
    rw [Sweep] at Q
    simpa using Q
  have ZL : Zs.length=R.length-2 := by
    have Q := clockSweep_length 4 S
    rw [E] at Q
    simp at Q
    omega
  cases Zs with
  | nil => simp at ZL; omega
  | cons u Zs =>
    have Hpar : 2*((p-1)/2)=p-1 := by omega
    let tail := (.O,1)::(.W,b+2)::(.O,1)::(.W,0)::(.Z,0)::(.W,c)::U
    let right := (.W,u)::corePack Zs
    have Turn := bAgedUnwindToTall ((p-1)/2) 1 v tail right (by
      simpa only [Hpar,tail,right,corePack] using At)
    obtain ⟨z,Wz,F,plan⟩ := corePlanOfBudget v (u::Zs) (clockBudgetMono (by decide : 4≤60) _ B60)
    have NewBudget := clockBudgetSweep 4 56 (v::u::Zs) (by decide) B60
    rw [F] at NewBudget
    let start := n+agedDescentTime R.length (agedTallDigits A.length w).1+14
    let time := coreCount (R.length-2)
    have Tin : MacroAt (start+time+7)
        ⟨.mBR,(.O,2)::(.W,(p-3)+2)::(.Z,0)::(.W,1)::tail,oddRelayFeed (v::u::Zs)⟩ := by
      simpa only [Hpar,tail,right,oddRelayFeed,corePack,show p-3+2=p-1 by omega] using Turn
    have Run := (plan.runWithNoEThree (p-3) (start+time+7) ((.Z,0)::(.W,1)::tail) Tin).1
    refine ⟨b,p,c,U,z,Wz,P,Odd,NewBudget,?_,?_⟩
    · simpa only [←clockSweep_add (4:Nat) 4,Sweep,List.drop_succ_cons,List.drop_zero,E] using F
    · simpa only [tail,start,time,ZL,show p-3+1=p-2 by omega] using Run

#print axioms bTallResidueNineAcrossSecond
end
set_option maxRecDepth 8192 in
/-- After two paying cores, this exact eighteen-macro turn returns
the failed-rail path to a tall B frame, preserving both tails. -/
theorem bResidueNineSecondToThird {n : Nat} (a b d : Nat)
    (T : List (TokL × Nat)) (Q : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,a)::(.Z,0)::(.W,1)::(.O,1)::(.W,b)::T,(.W,d+1)::(.O,1)::Q⟩) :
    MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,b+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,a)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,a)::(.Z,0)::(.W,1)::(.O,1)::(.W,b)::T,(.O,2)::(.W,d)::(.O,1)::Q⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,a)::(.Z,0)::(.W,1)::(.O,1)::(.W,b)::T,(.W,0)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,1)::(.O,1)::(.W,b)::T,(.W,a+1)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,1)::(.O,1)::(.W,b)::T,(.O,0)::(.W,a+1)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,0)::(.O,1)::(.W,b)::T,(.O,0)::(.W,a+1)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,b)::T,(.Z,0)::(.W,a+1)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,4)::(.W,b)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,a+1)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,2)::(.W,b)::T,(.O,0)::(.Z,0)::(.W,a+1)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,2)::(.W,b)::T,(.Z,1)::(.W,a+1)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,5)::(.W,b)::T,(.O,0)::(.Z,1)::(.W,a+1)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,3)::(.W,b)::T,(.W,a+1)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,3)::(.W,b)::T,(.O,2)::(.W,a)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := .next h11 (by core_step)
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,3)::(.W,b)::T,(.W,0)::(.O,1)::(.W,a)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := .next h12 (by core_step)
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,3)::(.W,b)::T,(.W,1)::(.O,1)::(.W,a)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := .next h13 (by core_step)
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.W,b+1)::T,(.W,1)::(.O,1)::(.W,a)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := .next h14 (by core_step)
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,b+3)::T,(.O,1)::(.W,a)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := .next h15 (by core_step)
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,b+3)::T,(.Z,0)::(.O,0)::(.W,a)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := .next h16 (by core_step)
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,b+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,a)::(.O,1)::(.W,d)::(.O,1)::Q⟩ := .next h17 (by core_step)
  exact h18
#print axioms bResidueNineSecondToThird
section
/-- The eighteen-macro turn supplies a real paying third tall core.
Its packet has one additional word, the transported left head. -/
theorem bTallResidueNineAcrossThird {n : Nat} (a w m : Nat) (A R : List Nat)
    (T : List (TokL × Nat)) (L : A.length=m+1) (LR : 3≤R.length)
    (Bound : w≤4^(m+2)) (M : w%16=9)
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (A++w::R)⟩) :
    let start := n+agedDescentTime R.length (agedTallDigits A.length w).1+14
    let time := coreCount (R.length-2)
    ∃ b p c U v Zs, 17≤p ∧
      clockSweep 4 ((p-2)::clockSweep 8 ((clockSweep (4*(w-1)) R).drop 1))=v::Zs ∧
      MacroAt (start+time+7+time+18+coreCount (R.length-1))
        ⟨.mBR,(.O,1)::(.W,b+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,c)::U,
          (.W,v+1)::corePack Zs⟩ := by
  obtain ⟨b,p,c,U,v,Zs,P,O,B56,E,H2⟩ :=
    bTallResidueNineAcrossSecond a w m A R T L LR Bound M V H
  have Len : (v::Zs).length=R.length-1 := by
    have Q := clockSweep_length 8 ((clockSweep (4*(w-1)) R).drop 1)
    rw [E,List.length_drop,clockSweep_length] at Q
    exact Q
  cases Zs with
  | nil => simp at Len; omega
  | cons u Zs =>
    let tail := (.O,1)::(.W,0)::(.Z,0)::(.W,c)::U
    let Q := (.W,u)::corePack Zs
    let start := n+agedDescentTime R.length (agedTallDigits A.length w).1+14
    let time := coreCount (R.length-2)
    have Turn := bResidueNineSecondToThird (p-2) (b+2) v tail Q (by
      simpa only [tail,Q,corePack] using H2)
    have Tin : MacroAt (start+time+7+time+18)
        ⟨.mBR,(.O,2)::(.W,(b+2)+2)::tail,oddRelayFeed ((p-2)::v::u::Zs)⟩ := by
      simpa only [tail,Q,oddRelayFeed,corePack] using Turn
    have B : ClockBudget 4 ((p-2)::v::u::Zs) := by
      change (p-2)%2=1 ∧ 4+1≤p-2 ∧ ClockBudget (4*4) (v::u::Zs)
      exact ⟨by omega,by omega,clockBudgetMono (by decide : 4*4≤56) _ B56⟩
    obtain ⟨z,Wz,F,plan⟩ := corePlanOfBudget (p-2) (v::u::Zs) B
    have Run := (plan.runWithNoEThree (b+2) (start+time+7+time+18) tail Tin).1
    refine ⟨b,p,c,U,z,Wz,P,?_,?_⟩
    · simpa only [E] using F
    · simpa only [tail,start,time,Len,Nat.add_assoc] using Run

#print axioms bTallResidueNineAcrossThird
end
section
/-- The clock of a homogeneous short-core unwind depends only on
the right length at entry and the number of removed words. The
subtraction-free form makes the bound meaningful even at length one. -/
theorem dTwoAgedShortChainClock (p : Nat) (ps R : List Nat) (NR : R≠[]) :
    let f := agedShortChainResult p ps R
    f.2.1.length=R.length+ps.length ∧
    f.2.2+12*4^(R.length-1)=12*4^(R.length-1+ps.length)+5*ps.length := by
  induction ps generalizing p R with
  | nil => simp [agedShortChainResult]
  | cons q qs ih =>
    let S := agedShortChainOne p R
    have SL : S.length=R.length+1 := by simp [S,agedShortChainOne,clockSweep_length]
    have NS : S≠[] := by intro Z; simp [Z] at SL
    obtain ⟨len,clock⟩ := ih q S NS
    have r : 1≤R.length := List.length_pos_iff.mpr NR
    have ES : S.length-1=(R.length-1)+1 := by omega
    have M1 : 12*4^(S.length-1)=48*4^(R.length-1) := by
      rw [ES,Nat.pow_succ]
      omega
    have M2 : S.length-1+qs.length=R.length-1+(q::qs).length := by simp; omega
    have core := shortCount_formula (R.length-1)
    rw [M1,M2] at clock
    constructor
    · change (agedShortChainResult q qs S).2.1.length=R.length+(q::qs).length
      rw [len,SL,List.length_cons]
      omega
    · change (shortCount (R.length-1)+18)+(agedShortChainResult q qs S).2.2+
        12*4^(R.length-1)=12*4^(R.length-1+(q::qs).length)+5*(q::qs).length
      simp only [List.length_cons] at clock ⊢
      omega
#print axioms dTwoAgedShortChainClock
end
section
/-- Each new short-core deposit pushes the old rails one place
deeper. The net debit to the original right words is exactly the
initial reserve required by the short-chain theorem. -/
theorem dTwoAgedShortChainTail (p : Nat) (ps R : List Nat) (NR : R≠[]) :
    (agedShortChainResult p ps R).2.1.drop ps.length=
      clockSweep (agedShortReserve ps.length) R := by
  induction ps generalizing p R with
  | nil => simp [agedShortChainResult,agedShortReserve,leafClockSweepZero]
  | cons q qs ih =>
    let S := agedShortChainOne p R
    have NS : S≠[] := by simp [S,agedShortChainOne]
    have Q := ih q S NS
    have NE : clockSweep 2 R≠[] := by
      intro N
      have K := clockSweep_length 2 R
      rw [N,List.length_nil] at K
      exact NR (List.length_eq_zero_iff.mp K.symm)
    change (agedShortChainResult q qs S).2.1.drop (qs.length+1)=
      clockSweep (2+4*agedShortReserve qs.length) R
    rw [←List.drop_drop,Q]
    dsimp only [S,agedShortChainOne]
    cases J : clockSweep 2 R with
    | nil => exact False.elim (NE J)
    | cons h U =>
      have E :
          (clockSweep (agedShortReserve qs.length) ((2*p+3)::h::U)).drop 1 =
          clockSweep (4*agedShortReserve qs.length) (h::U) := by
        simp [clockSweep]
      rw [E,←J,clockSweep_add]
#print axioms dTwoAgedShortChainTail
end
section
/-- An even sweep can be pulled back through a budget check. The
positive residual condition rules out truncated Nat subtractions. -/
theorem dTwoClockBudgetSweepIff (a b : Nat) (R : List Nat) (E : a%2=0) :
    ClockBudget b (clockSweep a R) ↔ ClockBudget (a+b) R := by
  refine ⟨?_,clockBudgetSweep a b R E⟩
  induction R generalizing a b with
  | nil => exact id
  | cons c R ih =>
    cases R with
    | nil =>
      change (c+a)%2=1 → c%2=1
      omega
    | cons d R =>
      have N : clockSweep (4*a) (d::R) ≠ [] := by
        intro Z
        have L := clockSweep_length (4*a) (d::R)
        simp [Z] at L
      cases S : clockSweep (4*a) (d::R) with
      | nil => exact (N S).elim
      | cons h U =>
        intro B
        change ClockBudget b ((c-a)::clockSweep (4*a) (d::R)) at B
        rw [S] at B
        have B' : ClockBudget (4*b) (clockSweep (4*a) (d::R)) := S.symm ▸ B.2.2
        have K := ih (4*a) (4*b) (by omega) B'
        change c%2=1 ∧ a+b+1≤c ∧ ClockBudget (4*(a+b)) (d::R)
        exact ⟨by have H := B.1; have F := B.2.1; omega, by have F := B.2.1; omega,
          by simpa only [Nat.mul_add] using K⟩

/-- The two inequalities in the combined short-chain check are
both necessary and sufficient on an odd stored input of length at
least two. The hypothesis on the left chain is still separate. -/
theorem dTwoAgedShortChainBudgetIff (p : Nat) (ps R : List Nat)
    (L : 2≤R.length) (Odd : ClockBudget 0 R) :
    agedShortChainBudget p ps R ↔
      ClockBudget (agedShortReserve ps.length) R ∧ agedShortDeposits p ps := by
  induction ps generalizing p R with
  | nil => simp [agedShortChainBudget,agedShortReserve,agedShortDeposits,Odd]
  | cons q qs ih =>
    let S := agedShortChainOne p R
    have SL : 2≤S.length := by simp [S,agedShortChainOne]; omega
    have N : clockSweep 2 R≠[] := by
      intro Z
      have K := clockSweep_length 2 R
      simp [Z] at K
      omega
    constructor
    · rintro ⟨_,B,C⟩
      have E : ClockBudget 0 (clockSweep 2 R) := clockBudgetSweep 2 0 R (by decide) B
      have OS : ClockBudget 0 S := by
        cases J : clockSweep 2 R with
        | nil => exact (N J).elim
        | cons h U =>
          rw [J] at E
          change ClockBudget 0 ((2*p+3)::clockSweep 2 R)
          rw [J]
          exact ⟨by omega,by omega,E⟩
      obtain ⟨BS,D⟩ := (ih q S SL OS).1 C
      change ClockBudget (agedShortReserve qs.length) ((2*p+3)::clockSweep 2 R) at BS
      cases J : clockSweep 2 R with
      | nil => exact (N J).elim
      | cons h U =>
        rw [J] at BS
        have K : ClockBudget (4*agedShortReserve qs.length) (clockSweep 2 R) := J.symm ▸ BS.2.2
        exact ⟨(dTwoClockBudgetSweepIff 2 (4*agedShortReserve qs.length) R (by decide)).1 K,
          BS.2.1,D⟩
    · rintro ⟨B,D⟩
      exact agedShortChainBudgetOfReserve p (q::qs) R L B D

#print axioms dTwoClockBudgetSweepIff
#print axioms dTwoAgedShortChainBudgetIff
end
section
/-- Deposits are emitted newest first; an older deposit pays
exactly the short reserve of its age. -/
def dTwoAgedShortDepositedFront : Nat → List Nat → List Nat
  | _,[] => []
  | p,q::qs => dTwoAgedShortDepositedFront q qs ++ [2*p+3-agedShortReserve qs.length]

/-- Exact full output packet, including the deposited front. As
arithmetic this also holds for truncated Nat subtraction; use the
budget iff to ensure the output corresponds to real macro steps. -/
theorem dTwoAgedShortFullVector (p : Nat) (ps R : List Nat) (N : R≠[]) :
    (agedShortChainResult p ps R).2.1 =
      dTwoAgedShortDepositedFront p ps++clockSweep (agedShortReserve ps.length) R := by
  induction ps generalizing p R with
  | nil => simp [agedShortChainResult,dTwoAgedShortDepositedFront,agedShortReserve,leafClockSweepZero]
  | cons q qs ih =>
    let S := agedShortChainOne p R
    have NS : S≠[] := by simp [S,agedShortChainOne]
    have K := ih q S NS
    have NE : clockSweep 2 R≠[] := by
      intro Z
      have l := clockSweep_length 2 R
      rw [Z,List.length_nil] at l
      exact N (List.length_eq_zero_iff.mp l.symm)
    change (agedShortChainResult q qs S).2.1 =
      (dTwoAgedShortDepositedFront q qs++[2*p+3-agedShortReserve qs.length])++
        clockSweep (2+4*agedShortReserve qs.length) R
    rw [K]
    have A :
        clockSweep (agedShortReserve qs.length) S =
          (2*p+3-agedShortReserve qs.length)::clockSweep (4*agedShortReserve qs.length) (clockSweep 2 R) := by
      dsimp only [S,agedShortChainOne]
      cases J : clockSweep 2 R with
      | nil => exact False.elim (NE J)
      | cons h U => rfl
    simp only [A,clockSweep_add,List.append_assoc,List.cons_append,List.nil_append]
#print axioms dTwoAgedShortFullVector
end
set_option maxRecDepth 8192 in
/-- The chain ends on Z1 W1, not another narrow word. After the
last paid short core, this exact connector opens the tall feed again. -/
theorem bAgedShortTerminalTurn {n : Nat} (a d : Nat) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,[(.O,1),(.W,2*a+3),(.Z,0),(.W,0)],(.W,d+1)::(.O,1)::R⟩) :
    MacroAt (n+29) ⟨.mBR,[(.O,2),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.O,0)],(.O,0)::(.Z,0)::(.O,0)::(.W,d)::(.O,1)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,[(.O,1),(.W,2*a+3),(.Z,0),(.W,0)],(.O,2)::(.W,d)::(.O,1)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,[(.W,2*a+3),(.Z,0),(.W,0)],(.W,0)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,[(.Z,0),(.W,0)],(.W,2*a+4)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mCL,[(.W,0)],(.O,0)::(.W,2*a+4)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,[(.O,2)],(.O,0)::(.W,2*a+4)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,[(.O,2)],(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,[(.O,0)],(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,[(.O,0),(.Z,0),(.O,0)],(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,[(.O,0),(.Z,0),(.O,0)],(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,[(.O,1)],(.O,0)::(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mBR,[(.O,1),(.W,0)],(.W,2*a+4)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mCL,[(.O,1),(.W,0)],(.O,2)::(.W,2*a+3)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h11 (by core_step)
  have h13 : MacroAt (n+13) ⟨.mEL,[(.W,0)],(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h12 (by core_step)
  have h14 : MacroAt (n+14) ⟨.mEL,[],(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h13 (by core_step)
  have h15 : MacroAt (n+15) ⟨.mCL,[],(.O,0)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h14 (by core_step)
  have h16 : MacroAt (n+16) ⟨.mAR,[(.O,0)],(.O,0)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h15 (by core_step)
  have h17 : MacroAt (n+17) ⟨.mFL,[(.O,0)],(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h16 (by core_step)
  have h18 : MacroAt (n+18) ⟨.mBR,[(.O,0)],(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h17 (by core_step)
  have h19 : MacroAt (n+19) ⟨.mAR,[(.O,0),(.Z,0),(.O,0)],(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h18 (by core_step)
  have h20 : MacroAt (n+20) ⟨.mAR,[(.O,0),(.W,1),(.Z,0),(.O,0)],(.O,1)::(.W,2*a+3)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h19 (by core_step)
  have h21 : MacroAt (n+21) ⟨.mFL,[(.O,0),(.W,1),(.Z,0),(.O,0)],(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h20 (by core_step)
  have h22 : MacroAt (n+22) ⟨.mBR,[(.O,2),(.W,0),(.Z,0),(.O,0)],(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h21 (by core_step)
  have h23 : MacroAt (n+23) ⟨.mAR,[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.O,0)],(.O,0)::(.W,2*a+3)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h22 (by core_step)
  have h24 : MacroAt (n+24) ⟨.mFL,[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.O,0)],(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h23 (by core_step)
  have h25 : MacroAt (n+25) ⟨.mBR,[(.O,3),(.W,0),(.Z,0),(.O,0)],(.O,0)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h24 (by core_step)
  have h26 : MacroAt (n+26) ⟨.mAR,[(.O,0),(.W,0),(.O,1),(.W,0),(.Z,0),(.O,0)],(.W,2*a+3)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h25 (by core_step)
  have h27 : MacroAt (n+27) ⟨.mAR,[(.O,0),(.W,2*a+4),(.O,1),(.W,0),(.Z,0),(.O,0)],(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h26 (by core_step)
  have h28 : MacroAt (n+28) ⟨.mFL,[(.O,0),(.W,2*a+4),(.O,1),(.W,0),(.Z,0),(.O,0)],(.Z,0)::(.O,0)::(.W,d)::(.O,1)::R⟩ := .next h27 (by core_step)
  have h29 : MacroAt (n+29) ⟨.mBR,[(.O,2),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.O,0)],(.O,0)::(.Z,0)::(.O,0)::(.W,d)::(.O,1)::R⟩ := .next h28 (by core_step)
  exact h29
#print axioms bAgedShortTerminalTurn
section
/-- The terminal W1 changes the left shape, not the available
right budget. A reserve of ten pays the final short sweep and
both tall sweeps after its two exact turns. -/
theorem bAgedShortTerminalThroughTall {n : Nat} (a : Nat) (R : List Nat)
    (AL : 2≤a) (AE : a%2=0) (RL : 2≤R.length) (B : ClockBudget 10 R)
    (H : MacroAt n ⟨.mBR,[(.O,2),(.W,0),(.Z,0),(.W,a),(.Z,0),(.W,0)],oddRelayFeed R⟩) :
    let k := R.length-1
    ∃ c S, clockSweep 10 R=c::S ∧
      MacroAt (n+shortCount k+29+coreCount k+7+coreCount k)
        ⟨.mBR,[(.O,1),(.W,a-1),(.Z,0),(.W,0),(.Z,0),(.O,0)],(.W,c+1)::corePack S⟩ := by
  cases R with
  | nil => exact False.elim B
  | cons r R =>
    obtain ⟨d,P,E,plan⟩ := shortCorePlanOfBudget r R (clockBudgetMono (by decide : 2≤10) _ B)
    have Short := (plan.run a n [(.Z,0),(.W,0)] H).1
    have B8 := clockBudgetSweep 2 8 (r::R) (by decide) B
    have ELen := clockSweep_length 2 (r::R)
    rw [E] at B8 ELen
    cases P with
    | nil =>
      change 1=R.length+1 at ELen
      change 2≤R.length+1 at RL
      omega
    | cons p P =>
      have LP : (p::P).length=R.length := by simpa using ELen
      have HA : 2*((a-2)/2)+3=a+1 := by omega
      have Turn := bAgedShortTerminalTurn ((a-2)/2) d ((.W,p)::corePack P)
        (by simpa only [corePack,HA] using Short)
      have Tin : MacroAt (n+shortCount R.length+29)
          ⟨.mBR,(.O,2)::(.W,(a-1)+2)::[(.O,1),(.W,0),(.Z,0),(.O,0)],oddRelayFeed (d::p::P)⟩ := by
        simpa only [oddRelayFeed,corePack,HA,show a-1+2=a+1 by omega] using Turn
      obtain ⟨e,Q,F,tp⟩ := corePlanOfBudget d (p::P) (clockBudgetMono (by decide : 4≤8) _ B8)
      have Tall := (tp.runWithNoEThree (a-1) (n+shortCount R.length+29)
          [(.O,1),(.W,0),(.Z,0),(.O,0)] Tin).1
      rw [LP] at Tall
      have B4 := clockBudgetSweep 4 4 (d::p::P) (by decide) B8
      have FLen := clockSweep_length 4 (d::p::P)
      rw [F] at B4 FLen
      cases Q with
      | nil => simp at FLen
      | cons q Q =>
        have LQ : (q::Q).length=R.length := by
          change (q::Q).length+1=(p::P).length+1 at FLen
          omega
        have Turn' := bAgedUnwindToTall (a/2) 0 e [(.Z,0),(.O,0)] ((.W,q)::corePack Q) (by
          simpa only [corePack,show 2*(a/2)=a by omega,show a-1+1=a by omega] using Tall)
        have Tin' : MacroAt (n+shortCount R.length+29+coreCount R.length+7)
            ⟨.mBR,(.O,2)::(.W,(a-2)+2)::[(.Z,0),(.W,0),(.Z,0),(.O,0)],oddRelayFeed (e::q::Q)⟩ := by
          simpa only [oddRelayFeed,corePack,show 2*(a/2)=a by omega,show a-2+2=a by omega] using Turn'
        obtain ⟨c,S,G,lp⟩ := corePlanOfBudget e (q::Q) B4
        have Run := (lp.runWithNoEThree (a-2) (n+shortCount R.length+29+coreCount R.length+7)
            [(.Z,0),(.W,0),(.Z,0),(.O,0)] Tin').1
        refine ⟨c,S,?_,?_⟩
        · rw [show (10:Nat)=2+4+4 by decide,←clockSweep_add,←clockSweep_add,E,F,G]
        · simpa only [List.length_cons,Nat.add_sub_cancel,LQ,show a-2+1=a-1 by omega] using Run

#print axioms bAgedShortTerminalThroughTall
end
section
private theorem agedTerminalRightMatches (c : Nat) (R : List Nat)
    (h : ClockBudget 0 (c::R)) :
    redistributeRight (c/2) (R.map (· / 2))=(.W,c)::corePack R := by
  induction R generalizing c with
  | nil =>
    have u : c%2=1 := h
    simp [redistributeRight,corePack]
    omega
  | cons r R ih =>
    obtain ⟨h0,_,ht⟩ := h
    have hc : 2*(c/2)+1=c := by omega
    simpa [redistributeRight,corePack,hc,ih r ht]


private theorem agedTerminalRestoreHalf (j : Nat) (W : List Nat) (h : ClockBudget j W) :
    W.map (fun k => 2*(k/2)+1)=W := by
  induction W generalizing j with
  | nil => rfl
  | cons b W ih =>
    cases W with
    | nil =>
      change b%2=1 at h
      simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
      omega
    | cons c R =>
      obtain ⟨hb,_,ht⟩ := h
      change (2*(b/2)+1)::List.map (fun k => 2*(k/2)+1) (c::R)=b::c::R
      rw [ih (4*j) ht,show 2*(b/2)+1=b by omega]


/-- Shared post-terminal redistribution. All deposited words
move back left in reverse order. The only size guards for the
51-macro restart are on the top three of the reversed vector. -/
theorem bAgedTerminalRedistributeRestart {n : Nat} (u c x y z : Nat)
    (R T : List Nat) (B : ClockBudget 0 (c::R))
    (Rev : (c::R).reverse=(2*x+3)::(2*y+3)::(2*z+1)::T)
    (H : MacroAt n ⟨.mBR,[(.O,1),(.W,2*u+1),(.Z,0),(.W,0),(.Z,0),(.O,0)],
      (.W,c+1)::corePack R⟩) :
    MacroAt (n+(7*(c::R).length+89))
      ⟨.mBR,(.O,2)::(.W,2*x+3)::(.O,0)::(.W,2*y+2)::(.Z,1)::(.W,2*z+1)::
        (.Z,1)::passWidthStack (T++[2*u+1]) [(.W,1),(.O,1)],
        [(.O,0),(.Z,0),(.O,0),(.W,1)]⟩ ∧
    MacroAt (n+(7*(c::R).length+226))
      ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*y+1)::(.O,0)::(.W,2*z)::
        (.Z,1)::passWidthStack (T++[2*u+1]) [(.W,1),(.O,1)],
        [(.O,0),(.Z,0),(.O,0),(.W,2*x+1),(.O,1),(.W,9)]⟩ := by
  have C : c%2=1 := by cases R <;> first | exact B | exact B.1
  have HC : 2*(c/2)+1=c := by omega
  have H0 := (bEndRedistribute u (c/2) (corePack R) (by
    simpa only [show 2*(c/2)+2=c+1 by omega] using H)).1
  have P := agedTerminalRightMatches c R B
  have HH := (bRedistributeAll 1 u ((c::R).map (· /2)) [(.O,1)] (by
    simpa only [List.map_cons,redistributeRight,P,HC] using H0)).1
  have E : (((u::(c::R).map (· /2)).reverse.map (fun k => 2*k+1))) =
      (c::R).reverse++[2*u+1] := by
    rw [List.reverse_cons,List.map_append]
    rw [←List.map_reverse,List.map_map,List.map_reverse]
    change ((c::R).map (fun k => 2*(k/2)+1)).reverse++[2*u+1]=_
    rw [agedTerminalRestoreHalf 0 (c::R) B]
  rw [redistributeLeft_widths,E,Rev] at HH
  let tail := (.Z,1)::passWidthStack (T++[2*u+1]) [(.W,1),(.O,1)]
  have HT : MacroAt (n+(31+7*((c::R).length+1)))
      ⟨.mBR,(.W,2*x+3)::(.Z,1)::(.W,2*y+3)::(.Z,1)::(.W,2*z+1)::tail,[(.O,0)]⟩ := by
    simpa only [tail,List.cons_append,passWidthStack,List.foldr_cons,List.length_map,Nat.add_assoc] using HH
  have H1 := (bRedistributedRestart x y z tail HT).1
  have H2 := (bRestartPeel x y z tail HT).1
  constructor
  · have eq : n+(31+7*((c::R).length+1))+51=n+(7*(c::R).length+89) := by omega
    rw [eq] at H1
    exact H1
  · have eq : n+(31+7*((c::R).length+1))+188=n+(7*(c::R).length+226) := by omega
    rw [eq] at H2
    exact H2

#print axioms bAgedTerminalRedistributeRestart
end

section
/-- The restarted packet's first full ordinary peel uses only
the two original right words. This is the explicit special case
of the older generic normal-arc theorem. -/
theorem bAgedRestartPeelSettles {n : Nat} (p q c : Nat) (xs : List Nat)
    (I : peelInsertBudget p q xs)
    (B : ClockBudget (peelNeed (xs.length+1)) [c,9])
    (H : MacroAt n (peelFrame p q (peelLeft [(.Z,1),(.W,1),(.O,1)] xs) [c,9])) :
    MacroAt (n+(4608*4^xs.length+6*xs.length-110))
      ⟨.mBR,passWidthStack
        ((256*4^xs.length+1)::(c-(64*4^xs.length-2))::sealedDebit (p::q::xs))
        [(.W,1),(.O,1)],[(.O,0)]⟩ := by
  have K := shortFrameSettles p q c xs [9] I B H
  have P : 1≤(4:Nat)^xs.length := Nat.one_le_pow _ _ (by decide)
  have E : 288*4^(1+xs.length+1)-36*4^1+6*xs.length+7+27=
      4608*4^xs.length+6*xs.length-110 := by
    rw [show 1+xs.length+1=xs.length+2 by omega,Nat.pow_add]
    change 288*(4^xs.length*16)-144+6*xs.length+7+27=_
    omega
  have J : 9+4*(64*4^xs.length-2)=256*4^xs.length+1 := by omega
  change MacroAt (n+(288*4^(1+xs.length+1)-36*4^1+6*xs.length+7+27)) _ at K
  rw [E] at K
  simpa only [clockSweep,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,J] using K

#print axioms bAgedRestartPeelSettles
end
section
/-- Pull a terminal reserve back through m short deposits.
Every surviving older word is one position deeper after each step. -/
def dTwoShortWithResidual (b : Nat) : Nat → Nat
  | 0 => b
  | m+1 => 2+4*dTwoShortWithResidual b m

def dTwoShortDepositsWithResidual (b : Nat) : Nat → List Nat → Prop
  | _,[] => True
  | p,q::qs =>
      dTwoShortWithResidual b qs.length+1≤2*p+3 ∧ dTwoShortDepositsWithResidual b q qs

theorem dTwoShortWithResidualClosed (b m : Nat) :
    dTwoShortWithResidual b m=agedShortReserve m+4^m*b := by
  induction m with
  | zero => simp [dTwoShortWithResidual,agedShortReserve]
  | succ m ih =>
    simp only [dTwoShortWithResidual,agedShortReserve,ih,Nat.pow_succ,Nat.mul_add]
    rw [show 4*(4^m*b)=4^m*4*b by ac_rfl]
    omega

/-- Exact, non-iterative budget for a chosen reserve after the
short chain. A final residual check also implies payment along
the chain; no intermediate vector needs to be constructed. -/
theorem dTwoShortResidualIff (b p : Nat) (ps R : List Nat) (N : R≠[]) :
    ClockBudget b (agedShortChainResult p ps R).2.1 ↔
      ClockBudget (dTwoShortWithResidual b ps.length) R ∧
        dTwoShortDepositsWithResidual b p ps := by
  induction ps generalizing p R with
  | nil => simp [agedShortChainResult,dTwoShortWithResidual,dTwoShortDepositsWithResidual]
  | cons q qs ih =>
    let S := agedShortChainOne p R
    have NS : S≠[] := by simp [S,agedShortChainOne]
    have K := ih q S NS
    have NE : clockSweep 2 R≠[] := by
      intro Z
      have l := clockSweep_length 2 R
      rw [Z,List.length_nil] at l
      exact N (List.length_eq_zero_iff.mp l.symm)
    change ClockBudget b (agedShortChainResult q qs S).2.1 ↔ _
    rw [K]
    change (ClockBudget (dTwoShortWithResidual b qs.length) ((2*p+3)::clockSweep 2 R) ∧
        dTwoShortDepositsWithResidual b q qs) ↔ _
    have T := dTwoClockBudgetSweepIff 2 (4*dTwoShortWithResidual b qs.length) R (by decide)
    cases J : clockSweep 2 R with
    | nil => exact False.elim (NE J)
    | cons h U =>
      rw [J] at T
      change (( (2*p+3)%2=1 ∧ dTwoShortWithResidual b qs.length+1≤2*p+3 ∧
          ClockBudget (4*dTwoShortWithResidual b qs.length) (h::U)) ∧ _) ↔ _
      rw [T]
      change _ ↔ ClockBudget (2+4*dTwoShortWithResidual b qs.length) R ∧
          (dTwoShortWithResidual b qs.length+1≤2*p+3 ∧ dTwoShortDepositsWithResidual b q qs)
      constructor
      · rintro ⟨⟨_,A,B⟩,C⟩
        exact ⟨B,A,C⟩
      · rintro ⟨A,B,C⟩
        exact ⟨⟨by omega,B,A⟩,C⟩
#print axioms dTwoShortWithResidualClosed
#print axioms dTwoShortResidualIff
end
section
private theorem dTwoShortResidualDepositsUse (b p : Nat) (ps : List Nat)
    (H : dTwoShortDepositsWithResidual b p ps) : agedShortDeposits p ps := by
  induction ps generalizing p with
  | nil => trivial
  | cons q qs ih =>
    obtain ⟨A,C⟩ := H
    change agedShortReserve qs.length+1≤2*p+3 ∧ agedShortDeposits q qs
    rw [dTwoShortWithResidualClosed] at A
    exact ⟨by omega,ih q C⟩

/-- A single initial and deposited reserve check guarantees every
short move and the complete W1 terminal recovery. This theorem
does not assert which entrance the blank orbit reaches. -/
theorem bAgedShortChainThroughTerminal {n : Nat} (p : Nat) (ps R : List Nat)
    (L : 2≤R.length)
    (B : ClockBudget (dTwoShortWithResidual 10 ps.length) R)
    (D : dTwoShortDepositsWithResidual 10 p ps)
    (H : MacroAt n ⟨.mBR,agedShortChainLeft p ps [(.Z,0),(.W,0)],oddRelayFeed R⟩) :
    let f := agedShortChainResult p ps R
    let k := R.length+ps.length-1
    ∃ c S, clockSweep 10 f.2.1=c::S ∧
      MacroAt (n+f.2.2+shortCount k+29+coreCount k+7+coreCount k)
        ⟨.mBR,[(.O,1),(.W,2*f.1+1),(.Z,0),(.W,0),(.Z,0),(.O,0)],
          (.W,c+1)::corePack S⟩ := by
  let f := agedShortChainResult p ps R
  have N : R≠[] := by intro Z; simp [Z] at L
  have E := (dTwoAgedShortChainClock p ps R N).1
  have L' : 2≤f.2.1.length := by change f.2.1.length=R.length+ps.length at E; omega
  have B' : ClockBudget 10 f.2.1 := (dTwoShortResidualIff 10 p ps R N).2 ⟨B,D⟩
  have P : agedShortChainBudget p ps R := by
    have B0 : ClockBudget (agedShortReserve ps.length) R := by
      apply clockBudgetMono _ _ B
      rw [dTwoShortWithResidualClosed]
      omega
    exact agedShortChainBudgetOfReserve p ps R L B0 (dTwoShortResidualDepositsUse 10 p ps D)
  have Seed := bAgedShortChain p ps R [(.Z,0),(.W,0)] P H
  obtain ⟨c,S,C,At⟩ := bAgedShortTerminalThroughTall (2*f.1+2) f.2.1
    (by omega) (by omega) L' B' (by simpa only [agedShortChainLeft,List.foldr_nil,f] using Seed)
  rw [E] at At
  exact ⟨c,S,C,by simpa only [show 2*f.1+2-1=2*f.1+1 by omega] using At⟩

#print axioms bAgedShortChainThroughTerminal
end
