section
/-- Composing the terminal credit with the first peel retires the
second left head just below the next ordinary budget. The deficit
is independent of the number of high digits and depends only on
the old terminal rail's depth r. -/
theorem dTwoPostPeelSecondWidth (j r w : Nat)
    (E : 3*(w+1)+76250530=4^(j+14)) :
    let P := 4^(j+r+12)
    let bill := 4*(w-1)+(70156090+dTwoShortWithResidual 10 j*4^13)
    let old := 16*4^(j+r+13)+1
    let returned := ((old+bill*4^r)-2)-(64*P-2)
    returned+76250534*4^r=64*P+1 := by
  let P := 4^(j+r+12)
  let bill := 4*(w-1)+(70156090+dTwoShortWithResidual 10 j*4^13)
  have S : bill+76250534=16*4^(j+13) := dTwoFloorVirtualReserveSlack j w E
  have K : 16*4^(j+r+13)=64*P := by
    rw [show j+r+13=j+r+12+1 by omega,Nat.pow_succ]
    change 16*(P*4)=64*P
    omega
  have F := congrArg (·*4^r) S
  rw [Nat.add_mul,Nat.mul_assoc,←Nat.pow_add,
    show j+13+r=j+r+13 by omega,K] at F
  have PP : 1≤P := Nat.pow_pos (by decide)
  change (((16*4^(j+r+13)+1)+bill*4^r)-2)-(64*P-2)+
    76250534*4^r=64*P+1
  rw [K]
  omega

#print axioms dTwoPostPeelSecondWidth
end
section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-- Borrow through arbitrarily many high places of a fixed
base-four deficit. This only uses the deficit being below the
fixed base place. -/
theorem dTwoRepeat3OnDeficit (b d j : Nat) (H : d+2≤4^(b+1)) :
    agedTallDigits (j+b) (4^(j+b+1)-d-1) =
      let p := agedTallDigits b (4^(b+1)-d-1)
      (List.replicate j 3++p.1,p.2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    let P := 4^(j+b+1)
    let w := 4*P-d-1
    have B : d+2≤P := Nat.le_trans H (Nat.pow_le_pow_right (by decide : 0<4) (by omega))
    have D : 3*P+1≤w := by dsimp only [w]; omega
    have E : w-3*P=P-d-1 := by dsimp only [w]; omega
    have Ew : 4^(j+1+b+1)-d-1=w := by
      rw [show j+1+b+1=(j+b+1)+1 by omega,Nat.pow_succ,Nat.mul_comm]
    rw [Ew,show j+1+b=(j+b)+1 by omega]
    change (let k := if 3*P+1≤w then 3 else if 2*P+1≤w then 2 else if P+1≤w then 1 else 0
            let F := agedTallDigits (j+b) (w-k*P)
            (k::F.1,F.2)) = _
    simp only [if_pos D,E,show P-d-1=4^(j+b+1)-d-1 from rfl,ih,
      List.replicate_succ,List.cons_append]

def dTwoPostPeelDef : Nat := 76250534*4^353-2

def dTwoPostPeelFloor : List Nat :=
    [2,3,1,3,1,0,2,0,0,2,1,1,2,2]++List.replicate 352 0

/-- The measured second failed tall core has a 14-digit fixed band
and a block of 352 zeros under the high repeated threes. -/
theorem dTwoPostPeelDigits (j : Nat) :
    agedTallDigits (j+366) (4^(j+367)-dTwoPostPeelDef-1) =
      (List.replicate j 3++dTwoPostPeelFloor,1) := by
  have K : dTwoPostPeelDef+2≤4^(366+1) := by decide +kernel
  have H := dTwoRepeat3OnDeficit 366 dTwoPostPeelDef j K
  have B : agedTallDigits 366 (4^(366+1)-dTwoPostPeelDef-1) =
      (dTwoPostPeelFloor,1) := by decide +kernel
  change agedTallDigits (j+366) (4^(j+366+1)-dTwoPostPeelDef-1)=_
  rw [H,B]

theorem dTwoPostPeelDescentAffine (r j : Nat) :
    agedDescentTime r (agedTallDigits (j+366) (4^(j+367)-dTwoPostPeelDef-1)).1+
      11*j+72*4^(r+366) =
        72*4^(r+366+j)+agedDescentTime r dTwoPostPeelFloor := by
  rw [dTwoPostPeelDigits]
  have K : dTwoPostPeelFloor.length=366 := by decide +kernel
  simpa only [K] using dTwoShallowRepeatedTime r j dTwoPostPeelFloor

theorem dTwoPostPeelZeroDescentLeft {j a b : Nat} {T U : List (TokL × Nat)}
    (H : AgedLeftPath a T (List.replicate j 0) b U) :
    ∃ (ws : List Nat), ws.length=j ∧
      U=ws.foldr (fun q U => (.O,1)::(.W,q+2)::U) T := by
  induction j generalizing a b T U with
  | zero =>
    cases H
    exact ⟨[],rfl,rfl⟩
  | succ j ih =>
    rw [List.replicate_succ] at H
    cases H with
    | cons a b k T H =>
      obtain ⟨ws,L,E⟩ := ih H
      refine ⟨ws++[a],by simp [L],?_⟩
      rw [List.foldr_append,E]
      rfl

#print axioms dTwoRepeat3OnDeficit
#print axioms dTwoPostPeelDigits
#print axioms dTwoPostPeelDescentAffine
#print axioms dTwoPostPeelZeroDescentLeft
end
section
set_option exponentiation.threshold 4096
/-- Once the second marked tall guard is reached, the entire
352-zero descent and W2 bypass are certified. The right side
of the reentry is just one inherited word. -/
theorem bH452PostPeelCutToReentry {n : Nat} (j a : Nat) (A R : List Nat)
    (T : List (TokL × Nat)) (L : A.length=j+366) (LR : R.length=2)
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
      oddRelayFeed (A++(4^(j+367)-dTwoPostPeelDef-1)::R)⟩) :
    let w := 4^(j+367)-dTwoPostPeelDef-1
    let time := agedDescentTime 2 (List.replicate j 3++dTwoPostPeelFloor)
    ∃ (b p q : Nat) (U : List (TokL × Nat)),
      17≤p ∧ q%2=1 ∧ clockSweep (4*(w-1)) R=[p,q] ∧
      MacroAt (n+time+14)
        ⟨.mBR,(.O,2)::(.W,p)::(.O,1)::(.W,1)::(.O,1)::(.W,b+2)::U,oddRelayFeed [q]⟩ := by
  let w := 4^(j+367)-dTwoPostPeelDef-1
  have K : dTwoPostPeelDef+2≤(4:Nat)^(j+367) := Nat.le_trans
    (by decide +kernel : dTwoPostPeelDef+2≤4^367)
    (Nat.pow_le_pow_right (by decide : 0<4) (by omega))
  have J : dTwoPostPeelDef%2=0 := by decide +kernel
  have P : (4:Nat)^(j+367)%2=0 := by
    rw [Nat.pow_add,Nat.mul_mod,show (4:Nat)^367%2=0 by decide +kernel]
    simp
  have OW : w%2=1 := by dsimp only [w]; omega
  have N : R≠[] := by intro Z; simp [Z] at LR
  have DG : agedTallDigits A.length w=(List.replicate j 3++dTwoPostPeelFloor,1) := by
    rw [L]
    exact dTwoPostPeelDigits j
  obtain ⟨b,S,U,LS,NS,B,Pz,Qz,Path,Data,At⟩ :=
    bTallAgedDescent a w A R T N OW V H
  have SW := (dTwoAgedLeafTailSweep A a w R T OW).1
  rw [Data,DG] at SW
  have M : S.length=2 := LS.trans LR
  rw [DG,LR] at At
  cases S with
  | nil => simp at M
  | cons p S =>
    cases S with
    | nil => simp at M
    | cons q S =>
      have Z : S=[] := by simpa using M
      subst S
      have P1 : p%2=1 ∧ 17≤p := ⟨B.2.2.1,B.2.2.2.1⟩
      have P2 : q%2=1 := B.2.2.2.2
      have Ep : 2*((p-3)/2)+3=p := by omega
      have Eq : 2*(q/2)+1=q := by omega
      refine ⟨b,p,q,U,P1.2,P2,SW.symm,?_⟩
      have C := bTallTwoWordReentry b ((p-3)/2) (q/2) U [] (by
        simpa only [Ep,Eq,oddRelayFeed,corePack] using At)
      simpa only [Ep,Eq,oddRelayFeed,corePack] using C

#print axioms bH452PostPeelCutToReentry
end
section
/-- One repeat of the post-peel O2 corridor: short core, split,
tall core, and rotation. The new rail is exactly the consumed
left head, and the inherited right packet pays one sweep of six. -/
theorem bH452PostPeelO2Pair {n : Nat} (a b p : Nat) (R : List Nat)
    (T : List (TokL × Nat)) (N : R≠[]) (B : ClockBudget 6 (p::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,2*b+5)::T,
      oddRelayFeed (p::R)⟩) :
    MacroAt (n+shortCount R.length+7+coreCount R.length+18)
      ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*b+3)::T,
        oddRelayFeed ((2*a+3)::clockSweep 6 (p::R))⟩ := by
  let L := (.O,1)::(.W,2*b+5)::T
  let E := clockSweep 2 (p::R)
  have PE : p%2=1 ∧ 7≤p := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h U => exact ⟨B.1,B.2.1⟩
  have E2 : E=(p-2)::clockSweep 8 R := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h U => rfl
  have E6 : clockSweep 6 (p::R)=(p-6)::clockSweep 24 R := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h U => rfl
  have A1 := bBuriedFloorShortCore (2*a+3) p R L (clockBudgetMono (by decide : 2≤6) _ B) H
  change MacroAt (n+shortCount R.length) ⟨.mBR,(.O,1)::(.W,2*a+4)::L,dTwoBuriedCoreOutput E⟩ at A1
  rw [E2] at A1
  have HT : ClockBudget 4 ((p-2)::clockSweep 8 R) := by
    have C := clockBudgetSweep 2 4 (p::R) (by decide) B
    change ClockBudget 4 E at C
    rwa [E2] at C
  have U1 : MacroAt (n+shortCount R.length+7)
      ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::(.W,2*b+5)::T,
        oddRelayFeed ((p-2)::clockSweep 8 R)⟩ := by
    cases J : clockSweep 8 R with
    | nil =>
      have LEN := clockSweep_length 8 R
      rw [J] at LEN
      exact (N (List.length_eq_zero_iff.mp LEN.symm)).elim
    | cons e U =>
      have P1 : 2*((p-3)/2)+1=p-2 := by omega
      have P2 : 2*((p-3)/2)+2=p-2+1 := by omega
      have C := bBuriedFloorLink7 a (b+1) ((p-3)/2) T ((.W,e)::corePack U) (by
        simpa [L,J,P1,P2,dTwoBuriedCoreOutput,corePack,Nat.mul_add,Nat.add_assoc] using A1)
      simpa [J,P1,oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc] using C
  have A2 := bBuriedFloorTallCore (2*a+2) (p-2) (clockSweep 8 R)
      ((.Z,0)::(.W,2*b+5)::T) HT U1
  have E' : clockSweep 4 ((p-2)::clockSweep 8 R)=clockSweep 6 (p::R) := by
    rw [←E2,clockSweep_add]
  rw [E',E6,clockSweep_length] at A2
  rw [E6]
  cases J : clockSweep 24 R with
  | nil =>
    have LEN := clockSweep_length 24 R
    rw [J] at LEN
    exact (N (List.length_eq_zero_iff.mp LEN.symm)).elim
  | cons e U =>
    have P1 : 2*((p-7)/2)+1=p-6 := by omega
    have P2 : 2*((p-7)/2)+2=p-6+1 := by omega
    have C := bBuriedFloorLink6 a (b+1) ((p-7)/2) T ((.W,e)::corePack U) (by
      simpa [J,P1,P2,dTwoBuriedCoreOutput,corePack,Nat.mul_add,Nat.add_assoc] using A2)
    simpa [J,P1,oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc] using C

#print axioms bH452PostPeelO2Pair
end
section
def postPeelO2Left (a : Nat) (as : List Nat) (T : List (TokL × Nat)) :=
  (.O,2)::(.W,0)::(.Z,0)::(.W,2*a+3)::
    as.foldr (fun q U => (.O,1)::(.W,2*q+5)::U) T

def postPeelO2Budget : Nat → List Nat → List Nat → Prop
  | _,[],_ => True
  | p,q::qs,R => ClockBudget 6 R ∧
      postPeelO2Budget q qs ((2*p+3)::clockSweep 6 R)

def postPeelO2Result : Nat → List Nat → List Nat → List Nat × Nat
  | _,[],R => (R,0)
  | p,q::qs,R =>
    let f := postPeelO2Result q qs ((2*p+3)::clockSweep 6 R)
    (f.1,shortCount (R.length-1)+7+coreCount (R.length-1)+18+f.2)

/-- A run of O2 words from the zero corridor pays one six-unit
sweep per pair and introduces exactly one rail at each step. -/
theorem bH452PostPeelO2Repeat {n : Nat} (p : Nat) (ps R : List Nat)
    (T : List (TokL × Nat)) (LR : 2≤R.length) (B : postPeelO2Budget p ps R)
    (H : MacroAt n ⟨.mBR,postPeelO2Left p ps T,oddRelayFeed R⟩) :
    let f := postPeelO2Result p ps R
    MacroAt (n+f.2) ⟨.mBR,postPeelO2Left ((p::ps).getLast?.getD 0) [] T,oddRelayFeed f.1⟩ := by
  induction ps generalizing n p R with
  | nil => simpa [postPeelO2Result] using H
  | cons q qs ih =>
    cases R with
    | nil => simp at LR
    | cons h R =>
      obtain ⟨V,Z⟩ := B
      have N : R≠[] := by intro W; simp [W] at LR
      let S := (2*p+3)::clockSweep 6 (h::R)
      have LS : 2≤S.length := by simp [S]
      have C := bH452PostPeelO2Pair p q h R
        (qs.foldr (fun s U => (.O,1)::(.W,2*s+5)::U) T) N V H
      have P : MacroAt (n+shortCount R.length+7+coreCount R.length+18)
          ⟨.mBR,postPeelO2Left q qs T,oddRelayFeed S⟩ := C
      have G := ih q S LS Z P
      simpa only [postPeelO2Result,S,List.length_cons,Nat.add_sub_cancel,
        List.getLast?_cons_cons,Nat.add_assoc] using G

def postPeelO2Reserve : Nat → Nat
  | 0 => 0
  | k+1 => 6+4*postPeelO2Reserve k

theorem postPeelO2ReserveClosed (j : Nat) : postPeelO2Reserve j+2=2*4^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [postPeelO2Reserve,Nat.pow_succ]; omega

def postPeelO2Deposits : Nat → List Nat → Prop
  | _,[] => True
  | p,q::qs => postPeelO2Reserve qs.length+1≤2*p+3 ∧ postPeelO2Deposits q qs

theorem dTwoPostPeelO2BudgetOfReserve (p : Nat) (ps R : List Nat)
    (LR : 2≤R.length) (B : ClockBudget (postPeelO2Reserve ps.length) R)
    (D : postPeelO2Deposits p ps) : postPeelO2Budget p ps R := by
  induction ps generalizing p R with
  | nil => trivial
  | cons q qs ih =>
    have B0 : ClockBudget (6+4*postPeelO2Reserve qs.length) R := B
    obtain ⟨HD,HQ⟩ := D
    have Bnext := clockBudgetSweep 6 (4*postPeelO2Reserve qs.length) R (by decide) B0
    have N : (clockSweep 6 R).length=R.length := clockSweep_length _ _
    have BW : ClockBudget (postPeelO2Reserve qs.length) ((2*p+3)::clockSweep 6 R) := by
      cases J : clockSweep 6 R with
      | nil =>
        rw [J,List.length_nil] at N
        omega
      | cons c S =>
        rw [J] at Bnext
        exact ⟨by omega,HD,Bnext⟩
    have LN : 2≤((2*p+3)::clockSweep 6 R).length := by simp only [List.length_cons,clockSweep_length]; omega
    exact ⟨clockBudgetMono (by omega) _ B0,ih q ((2*p+3)::clockSweep 6 R) LN BW HQ⟩

#print axioms bH452PostPeelO2Repeat
#print axioms postPeelO2ReserveClosed
#print axioms dTwoPostPeelO2BudgetOfReserve
end
