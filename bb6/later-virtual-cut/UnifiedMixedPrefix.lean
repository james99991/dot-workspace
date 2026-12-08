import ShallowD2Core
namespace BB6.H452
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem leafClockSweepZero (V : List Nat) : clockSweep 0 V=V := by
  induction V with
  | nil => rfl
  | cons c V ih => cases V <;> simp [clockSweep,ih]
section
end
section
end
section
end
section
end
section
end
section
end
section
end
private theorem leafPrefixLength (j : Nat) (A : List Nat) :
    (sweepOlderPrefix j A).length=A.length := by
  induction A generalizing j with
  | nil => rfl
  | cons a A ih => simp only [sweepOlderPrefix,List.length_cons,ih]
section
end
private def laterBuriedFloor : List Nat := [0,3,3,1,0,1,2,0,0,0,3,0,2]
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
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

end
section
theorem bH452PostPeelFirstShortWordTurn {n : Nat} (a b c : Nat) (T : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+11)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*c+3)::T, (.W,2*b+10)::[]⟩) :
    MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,2*c+5)::T, (.O,0)::(.Z,0)::(.O,0)::(.W,2*a+11)::(.O,1)::(.W,2*b+9)::[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+11)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*c+3)::T, (.O,2)::(.W,2*b+9)::[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+11)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*c+3)::T, (.W,0)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,1)::(.O,1)::(.W,2*c+3)::T, (.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,1)::(.O,1)::(.W,2*c+3)::T, (.O,0)::(.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,0)::(.O,1)::(.W,2*c+3)::T, (.O,0)::(.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,2*c+3)::T, (.Z,0)::(.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,4)::(.W,2*c+3)::T, (.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,2)::(.W,2*c+3)::T, (.O,0)::(.Z,0)::(.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,2)::(.W,2*c+3)::T, (.Z,1)::(.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,5)::(.W,2*c+3)::T, (.O,0)::(.Z,1)::(.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,3)::(.W,2*c+3)::T, (.W,2*a+12)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,3)::(.W,2*c+3)::T, (.O,2)::(.W,2*a+11)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,3)::(.W,2*c+3)::T, (.W,0)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H12 (by core_step)
  have H14 : MacroAt (n+14) ⟨.mEL,(.O,3)::(.W,2*c+3)::T, (.W,1)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H13 (by core_step)
  have H15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.W,2*c+4)::T, (.W,1)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H14 (by core_step)
  have H16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,2*c+6)::T, (.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H15 (by core_step)
  have H17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,2*c+6)::T, (.Z,0)::(.O,0)::(.W,2*a+11)::(.O,1)::(.W,2*b+9)::[]⟩ := .next H16 (by core_step)
  exact .next H17 (by core_step)
theorem bH452PostPeelRelaySeven {n : Nat} (p w b : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*p+2)::(.O,1)::(.W,w)::T,(.W,2*b+2)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*p+2)::(.Z,0)::(.W,w)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*p+2)::(.O,1)::(.W,w)::T,(.O,2)::(.W,2*b+1)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*p+2)::(.O,1)::(.W,w)::T,(.W,0)::(.O,1)::(.W,2*b+1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,w)::T,(.W,2*p+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,w)::T,(.W,2*p+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*p+3)::(.Z,0)::(.W,w)::T,(.O,1)::(.W,2*b+1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*p+3)::(.Z,0)::(.W,w)::T,(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := .next h5 (by core_step)
  exact .next h6 (by core_step)


/-- The two short-word opening turns bridge from the singleton right
stream to the three-rail homogeneous repeat. -/
theorem bH452PostPeelBootstrap {n : Nat} (a b c d : Nat) (T : List (TokL × Nat))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+13)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+3)::
      (.O,1)::(.W,2*d+5)::T,oddRelayFeed [2*b+1]⟩) :
    MacroAt (n+694) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*d+3)::T,
      oddRelayFeed [2*c+3,2*a+3,2*b+41]⟩ := by
  let L := (.O,1)::(.W,2*d+5)::T
  let V := (.O,1)::(.W,2*c+3)::L
  have B1 : ClockBudget 4 [2*b+1] := by change (2*b+1)%2=1; omega
  have B2 : ClockBudget 4 [2*b+5] := by change (2*b+5)%2=1; omega
  have B3 : ClockBudget 4 [2*a+11,2*b+9] := by
    exact ⟨by omega,by omega,by change (2*b+9)%2=1; omega⟩
  have B4 : ClockBudget 4 [2*a+7,2*b+25] := by
    exact ⟨by omega,by omega,by change (2*b+25)%2=1; omega⟩
  have C0 := bBuriedFloorTallCore (2*a+11) (2*b+1) [] ((.O,1)::(.W,1)::V) B1 H
  have R0 := bH452PostPeelRelaySeven (a+5) 1 (b+2) V [] (by
    simpa [coreCount,clockSweep,dTwoBuriedCoreOutput,corePack,Nat.mul_add,Nat.add_assoc] using C0)
  have C1 := bBuriedFloorTallCore (2*a+10) (2*b+5) [] ((.Z,0)::(.W,1)::V) B2 (by
    simpa [oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc] using R0)
  have R1 := bH452PostPeelFirstShortWordTurn a b c L (by
    simpa [V,coreCount,clockSweep,dTwoBuriedCoreOutput,corePack,Nat.mul_add,Nat.add_assoc] using C1)
  have C2 := bBuriedFloorTallCore (2*c+3) (2*a+11) [2*b+9] L B3 R1
  have E1 : 2*a+11-4=2*a+7 := by omega
  have R2 := bH452PostPeelRelaySeven (c+1) (2*d+5) (a+3) T [(.O,1),(.W,2*b+25)] (by
    simpa [L,coreCount,clockSweep,dTwoBuriedCoreOutput,corePack,E1,Nat.mul_add,Nat.add_assoc] using C2)
  have C3 := bBuriedFloorTallCore (2*c+2) (2*a+7) [2*b+25] ((.Z,0)::(.W,2*d+5)::T) B4 (by
    simpa [oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc] using R2)
  have E2 : 2*a+7-4=2*a+3 := by omega
  have R3 := bBuriedFloorLink6 c (d+1) (a+1) T [(.W,2*b+41)] (by
    simpa [coreCount,clockSweep,dTwoBuriedCoreOutput,corePack,E2,Nat.mul_add,Nat.add_assoc] using C3)
  simpa [oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc] using R3

end

section
set_option exponentiation.threshold 4096
/-- Right clock slots written in the reverse order in which the
zero descent reads them. -/
def dTwoPostPeelDescGeo (k : Nat) : List Nat → Prop
  | [] => True
  | w::R => w%2=1 ∧ k*4^R.length+1≤w ∧ dTwoPostPeelDescGeo k R

theorem dTwoPostPeelReverseDeposit (k : Nat) (R : List Nat)
    (H : dTwoFloorDepositBudget k R.reverse) : dTwoPostPeelDescGeo k R := by
  induction R with
  | nil => trivial
  | cons w R ih =>
    rw [List.reverse_cons] at H
    obtain ⟨A,B⟩ := (dTwoFloorDepositAppend k R.reverse [w]).1 H
    have Z : _ ∧ _ ∧ True := B
    change w%2=1 ∧ k*4^R.reverse.length+1≤w ∧ True at Z
    rw [List.length_reverse] at Z
    exact ⟨Z.1,Z.2.1,ih A⟩

def dTwoPostPeelSlots (W : List Nat) : List Nat := W.map (fun w => (w-5)/2)

@[simp] theorem dTwoPostPeelSlots_length (W : List Nat) :
    (dTwoPostPeelSlots W).length=W.length := by simp [dTwoPostPeelSlots]

theorem dTwoPostPeelDepositsFromDepth (v w : Nat) (U : List Nat)
    (B : dTwoPostPeelDescGeo 4 (v::U)) :
    postPeelO2Deposits ((v-5)/2) (dTwoPostPeelSlots (U++[w])) := by
  induction U generalizing v with
  | nil =>
    change postPeelO2Reserve 0+1≤2*((v-5)/2)+3 ∧ True
    exact ⟨by simp [postPeelO2Reserve],trivial⟩
  | cons u U ih =>
    obtain ⟨E,V,B0⟩ := B
    change postPeelO2Reserve (dTwoPostPeelSlots (U++[w])).length +1≤2*((v-5)/2)+3 ∧
      postPeelO2Deposits ((u-5)/2) (dTwoPostPeelSlots (U++[w]))
    refine ⟨?_,ih u B0⟩
    rw [dTwoPostPeelSlots_length,List.length_append,show [w].length=1 from rfl]
    have K := postPeelO2ReserveClosed (U.length+1)
    rw [Nat.pow_succ] at K
    have P : 1≤(4:Nat)^U.length := Nat.one_le_pow _ _ (by decide)
    simp only [List.length_cons,Nat.pow_succ] at V
    omega

/-- All 351 repeat guards for the measured zero band follow from
the one positional reserve at its beginning. No individual core
is tested or assumed here. -/
theorem dTwoPostPeelBudgetFromBand (u v p q w : Nat) (U : List Nat)
    (B : dTwoPostPeelDescGeo 4 (u::v::U))
    (P0 : p%2=1) (PQ : 4*4^((u::v::U).length+1)+1≤p) (Q : q%2=1) :
    let S := dTwoPostPeelSlots (U++[w])
    postPeelO2Budget ((v-5)/2) S [u,p-10,q+40] := by
  let S := dTwoPostPeelSlots (U++[w])
  have L : S.length=U.length+1 := by simp [S]
  have F : ClockBudget (postPeelO2Reserve S.length) [u,p-10,q+40] := by
    obtain ⟨Odd,N,B⟩ := B
    have K := postPeelO2ReserveClosed S.length
    rw [L,Nat.pow_succ] at K
    have K' : postPeelO2Reserve S.length+2=8*4^U.length := by rw [L]; omega
    simp only [List.length_cons,Nat.pow_succ] at PQ N
    have V : 1≤(4:Nat)^U.length := Nat.one_le_pow _ _ (by decide)
    exact ⟨Odd,by omega,by omega,by omega,by change (q+40)%2=1; omega⟩
  exact dTwoPostPeelO2BudgetOfReserve ((v-5)/2) S [u,p-10,q+40] (by simp) F
    (dTwoPostPeelDepositsFromDepth v w U B.2.2)

theorem dTwoPostPeelRepeatClock (p : Nat) (ps R : List Nat) (H : 2≤R.length) :
    let f := postPeelO2Result p ps R
    f.1.length=R.length+ps.length ∧
    f.2+7*ps.length+9*4^R.length=9*4^(R.length+ps.length) := by
  induction ps generalizing p R with
  | nil => simp [postPeelO2Result]
  | cons q qs ih =>
    let S := (2*p+3)::clockSweep 6 R
    have L : S.length=R.length+1 := by simp [S,Nat.add_comm]
    have HS : 2≤S.length := by omega
    obtain ⟨T,F⟩ := ih q S HS
    let r := R.length-1
    have E : r+1=R.length := by dsimp [r]; omega
    have EC : shortCount r+7+coreCount r+18+7=27*4^R.length := by
      have A := shortCount_formula r
      have B := coreCount_formula r
      rw [←E,Nat.pow_succ]
      omega
    have P : 9*4^S.length=36*4^R.length := by rw [L,Nat.pow_succ]; omega
    have P1 : S.length+qs.length=R.length+(q::qs).length := by simp only [L,List.length_cons]; omega
    rw [P,P1] at F
    rw [P1] at T
    change (postPeelO2Result q qs S).1.length=R.length+(q::qs).length ∧
      shortCount r+7+coreCount r+18+(postPeelO2Result q qs S).2+
      7*(q::qs).length+9*4^R.length=9*4^(R.length+(q::qs).length)
    simp only [List.length_cons] at F ⊢
    exact ⟨T,by omega⟩

end

section
set_option exponentiation.threshold 4096

def dTwoPostPeelRawFold (W : List Nat) (T : List (TokL × Nat)) :=
  W.foldr (fun w L => (.O,1)::(.W,w)::L) T

def dTwoPostPeelRawFrame (W : List Nat) (T : List (TokL × Nat)) :=
  match W with | [] => T | w::R => (.O,2)::(.W,w)::dTwoPostPeelRawFold R T

theorem bH452PostPeelZeroPuts {n : Nat} (w : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (W : 2≤w) (B : ∀ c∈A, c%2=1 ∧ 5≤c)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,w)::T,oddRelayFeed (A++1::R)⟩) :
    MacroAt (n+7*A.length) ⟨.mBR,dTwoPostPeelRawFrame (A.reverse++[w]) T,oddRelayFeed (1::R)⟩ := by
  induction A generalizing n w T with
  | nil => exact H
  | cons a A ih =>
    obtain ⟨O,M⟩ := B a (by simp)
    have Ea : 2*((a-5)/2)+5=a := by omega
    have Ew : w-2+2=w := by omega
    let V : List (TokR × Nat) := match A++1::R with | [] => [] | c::cs => (.W,c)::corePack cs
    have J : oddRelayFeed (a::(A++1::R))=(.O,0)::(.Z,0)::(.O,0)::(.W,a)::(.O,1)::V := by
      cases A <;> rfl
    have P := (coreEnter (w-2) ((a-5)/2) T V (by
      rw [Ew,Ea,←J]; exact H)).1
    rw [Ea,Ew] at P
    have K := ih (n:=n+7) a ((.O,1)::(.W,w)::T) (by omega)
      (by intro c C; exact B c (by simp [C])) P
    have EK : n+7+7*A.length=n+7*(a::A).length := by simp only [List.length_cons]; omega
    rw [EK] at K
    have EF : dTwoPostPeelRawFrame ((a::A).reverse++[w]) T=
        dTwoPostPeelRawFrame (A.reverse++[a]) ((.O,1)::(.W,w)::T) := by
      rw [List.reverse_cons]
      cases S : A.reverse with
      | nil => rfl
      | cons c S =>
        simp [dTwoPostPeelRawFrame,dTwoPostPeelRawFold,List.foldr_append,List.append_assoc]
    simpa only [EF] using K

private theorem dTwoPostPeelSlotsFold (U : List Nat) (T : List (TokL × Nat))
    (O : ∀ w∈U, w%2=1 ∧ 5≤w) :
    dTwoPostPeelRawFold U T =
      (dTwoPostPeelSlots U).foldr (fun c S => (.O,1)::(.W,2*c+5)::S) T := by
  induction U with
  | nil => rfl
  | cons w U ih =>
    obtain ⟨P,Q⟩ := O w (by simp)
    have E : 2*((w-5)/2)+5=w := by omega
    change (.O,1)::(.W,w)::dTwoPostPeelRawFold U T =
     (.O,1)::(.W,2*((w-5)/2)+5)::(dTwoPostPeelSlots U).foldr (fun c S => (.O,1)::(.W,2*c+5)::S) T
    rw [E,ih (by intro a H; exact O a (by simp [H]))]

private theorem dTwoPostPeelGeoSlots (U : List Nat) (B : dTwoPostPeelDescGeo 4 U) :
    ∀ w∈U, w%2=1 ∧ 5≤w := by
  induction U with
  | nil => simp
  | cons c U ih =>
    obtain ⟨P,Q,B⟩ := B
    intro w M
    rcases List.mem_cons.mp M with rfl | M
    · have X : 1≤(4:Nat)^U.length := Nat.one_le_pow _ _ (by decide)
      exact ⟨P,by omega⟩
    · exact ih B w M

/-- At the zero band, one positional budget suffices for the entire
zero descent, the singleton reentry, and the complete homogeneous
transfer of all but one of the resulting left words. -/
theorem bH452PostPeelZeroBand {n : Nat} (u v p q w : Nat) (A U : List Nat)
    (T : List (TokL × Nat)) (Z : A.reverse=u::v::U) (WO : w%2=1) (W : 5≤w)
    (B : ClockBudget 4 (A++(4*4^A.length+1)::[p,q]))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,w)::T,oddRelayFeed (A++[1,p,q])⟩) :
    let S := dTwoPostPeelSlots (U++[w])
    let f := postPeelO2Result ((v-5)/2) S [u,p-10,q+40]
    MacroAt (n+7*A.length+708+f.2)
      ⟨.mBR,postPeelO2Left ((((v-5)/2)::S).getLast?.getD 0) [] T,oddRelayFeed f.1⟩ := by
  obtain ⟨B0,BR⟩ := (dTwoFloorBudgetPrefix 4 A ((4*4^A.length+1)::[p,q]) (by simp)).1 B
  have BZ := dTwoPostPeelReverseDeposit 4 A.reverse (by simpa only [List.reverse_reverse] using B0)
  rw [Z] at BZ
  obtain ⟨Po,Ps,Qo⟩ := BR.2.2
  change q%2=1 at Qo
  have PA : 4*4^(A.length+1)+1≤p := by
    rw [Nat.pow_succ]; omega
  have LU : A.length=(u::v::U).length := by rw [←List.length_reverse (as:=A),Z]
  have P17 : 17≤p := by
    have K : 4≤(4:Nat)^(A.length+1) :=
      Nat.pow_le_pow_right (by decide : 0<4) (by omega : 1≤A.length+1)
    omega
  have HH : ∀ c∈A, c%2=1 ∧ 5≤c := by
    intro c HC
    apply dTwoPostPeelGeoSlots (u::v::U) BZ c
    rw [←Z,List.mem_reverse]
    exact HC
  have D := bH452PostPeelZeroPuts w A [p,q] T (by omega) HH H
  rw [Z] at D
  have Q1 : 2*(q/2)+1=q := by omega
  have P1 : 2*((p-3)/2)+3=p := by omega
  have Pu : u%2=1 ∧ 5≤u := dTwoPostPeelGeoSlots _ BZ _ (by simp)
  have Pv : v%2=1 ∧ 5≤v := dTwoPostPeelGeoSlots _ BZ _ (by simp)
  let L := dTwoPostPeelRawFold (U++[w]) T
  have U1 : u-2+2=u := by omega
  have U2 : 2*((u-3)/2)+3=u := by omega
  have V2 : 2*((v-5)/2)+5=v := by omega
  have P2 : 2*((p-13)/2)+13=p := by omega
  have P10 : 2*((p-13)/2)+3=p-10 := by omega
  have R := bTallTwoWordReentry (u-2) ((p-3)/2) (q/2) ((.O,1)::(.W,v)::L) [] (by
    simpa [U1,P1,Q1,L,dTwoPostPeelRawFrame,dTwoPostPeelRawFold,oddRelayFeed,corePack] using D)
  have C := bH452PostPeelBootstrap ((p-13)/2) (q/2) ((u-3)/2) ((v-5)/2) L (by
    simpa only [P1,P2,Q1,U1,U2,V2,oddRelayFeed,corePack] using R)
  have HF : ∀ x∈U++[w], x%2=1 ∧ 5≤x := by
    intro x M
    rcases List.mem_append.mp M with M | M
    · exact dTwoPostPeelGeoSlots U BZ.2.2.2.2 x M
    · simp only [List.mem_singleton] at M; rw [M]; exact ⟨WO,W⟩
  have F := dTwoPostPeelSlotsFold _ T HF
  change L=(dTwoPostPeelSlots (U++[w])).foldr (fun c S => (.O,1)::(.W,2*c+5)::S) T at F
  have Q40 : 2*(q/2)+41=q+40 := by omega
  rw [F,U2,P10,Q40] at C
  have BB := dTwoPostPeelBudgetFromBand u v p q w U BZ Po (LU ▸ PA) Qo
  have X := bH452PostPeelO2Repeat ((v-5)/2) (dTwoPostPeelSlots (U++[w])) [u,p-10,q+40] T
    (by simp) BB C
  simpa only [show (14:Nat)+694=708 by decide,Nat.add_assoc] using X

end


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


private theorem p6SweepZero (V : List Nat) : clockSweep 0 V=V := by
  induction V with
  | nil => rfl
  | cons c V ih => cases V <;> simp [clockSweep,ih]

section
private theorem postPeelNextDigitBound (m w : Nat) :
    agedNextDigit m w≤3 ∧ (w%2=1 → agedNextDigit m w*4^m+1≤w) := by
  unfold agedNextDigit
  by_cases H3 : 3*4^m+1≤w
  · simp only [if_pos H3]; exact ⟨Nat.le_refl _,fun _ => H3⟩
  · by_cases H2 : 2*4^m+1≤w
    · simp only [if_neg H3,if_pos H2]; exact ⟨by decide,fun _ => H2⟩
    · by_cases H1 : 4^m+1≤w
      · simp only [if_neg H3,if_neg H2,if_pos H1,Nat.one_mul]; exact ⟨by decide,fun _ => H1⟩
      · simp only [if_neg H3,if_neg H2,if_neg H1,Nat.zero_mul,Nat.zero_add]
        exact ⟨by decide,by omega⟩


private theorem postPeelTallDescendList {n : Nat} (a b k : Nat) (R : List Nat) (T : List (TokL × Nat))
    (K : k≤3) (B : ClockBudget (4*k) R)
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed ((2*b+5)::R)⟩) :
    MacroAt (n+(k*coreCount (R.length-1)+tallChildOffset k))
      ⟨.mBR,(.O,2)::(.W,2*b+3-k+2)::tallChildSuffix a T k,oddRelayFeed (clockSweep (4*k) R)⟩ := by
  cases R with
  | nil => exact B.elim
  | cons c R =>
    simpa only [List.length_cons,Nat.add_sub_cancel] using bTallDescendByDigit a b c k R T K B h


private theorem postPeelSweepOlderLength (j : Nat) (A : List Nat) :
    (sweepOlderPrefix j A).length=A.length := by
  induction A generalizing j with
  | nil => rfl
  | cons a A ih => simp only [sweepOlderPrefix,List.length_cons,ih]

private theorem postPeelClockSweepMiddle (j b c : Nat) (A R : List Nat) :
    clockSweep j (A++b::c::R)=sweepOlderPrefix j A++
      (b-j*4^A.length)::clockSweep (4*(j*4^A.length)) (c::R) := by
  induction A generalizing j with
  | nil => simp only [sweepOlderPrefix,List.nil_append,List.length_nil,Nat.pow_zero,Nat.mul_one,clockSweep]
  | cons a A ih =>
    have E : clockSweep j ((a::A)++b::c::R)=(a-j)::clockSweep (4*j) (A++b::c::R) := by
      cases A <;> rfl
    rw [E,ih]
    simp only [sweepOlderPrefix,List.length_cons,Nat.pow_succ,List.cons_append]
    rw [show j*(4^A.length*4)=(4*j)*4^A.length by ac_rfl]

end
section
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- A partial marked descent can leave a strict increase in the
available reserve. Subtract the completed siblings, not the
unpaid child: after leaving the first rail the reserve is
four times its previous value minus four times the digit. -/
theorem bH452MarkedPrefixReserveExact {n : Nat}
    (l a w slope : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (L : l≤A.length) (NR : R≠[]) (Ow : w%2=1)
    (J : 4≤slope) (Je : slope%2=0)
    (BV : ClockBudget slope (A++(slope*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (A++w::R)⟩) :
    let ds := (agedTallDigits A.length w).1
    let j := (ds.take l).foldl (fun j k => 4*(j-k)) slope
    ∃ t b w' A' R' T', n≤t ∧ A'.length+l=A.length ∧ R'.length=R.length ∧
      w'%2=1 ∧ slope≤j ∧ j%2=0 ∧
      b%2=(ds.take l).foldl (fun _ k => (3-k)%2) (a%2) ∧
      (b+2=a+2 ∧ l=0 ∨ slope-2≤b+2 ∧ 0<l) ∧
      ClockBudget j (A'++(j*4^A'.length+1)::R') ∧
      w'≤w ∧ R'=clockSweep (4*(w-w')) R ∧
      agedTallDigits A'.length w'=(ds.drop l,(agedTallDigits A.length w).2) ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,b+2)::T',oddRelayFeed (A'++w'::R')⟩ := by
  induction l generalizing n a w slope A R T with
  | zero =>
    exact ⟨n,a,w,A,R,T,by omega,by omega,rfl,Ow,Nat.le_refl slope,Je,rfl,by exact Or.inl ⟨rfl,rfl⟩,BV,by omega,by simpa only [Nat.sub_self,Nat.mul_zero,p6SweepZero],rfl,H⟩
  | succ l ih =>
    cases A with
    | nil => simp at L
    | cons c A =>
      cases R with
      | nil => exact (NR rfl).elim
      | cons r R =>
        let P := 4^A.length
        let k := agedNextDigit (A.length+1) w
        let j := 4*(slope-k)
        let v := slope*4^(A.length+1)+1
        let d := (4*k)*P
        let w' := w-d
        let S := clockSweep (4*d) (r::R)
        let A' := sweepOlderPrefix (4*k) A
        have B0 : ClockBudget slope (c::(A++v::r::R)) := BV
        have Cpar : c%2=1 := by cases A <;> exact B0.1
        have Csize : slope+1≤c := by cases A <;> exact B0.2.1
        have Cbud : ClockBudget (4*slope) (A++v::r::R) := by cases A <;> exact B0.2.2
        let b := (c-5)/2
        have Cc : c=2*b+5 := by dsimp [b]; omega
        obtain ⟨K0,W0⟩ := postPeelNextDigitBound (A.length+1) w
        have K : k≤3 := K0
        have EP : 4^(A.length+1)=4*P := by rw [Nat.pow_succ,Nat.mul_comm]
        have ED : k*4^(A.length+1)=d := by rw [EP]; dsimp [d]; ac_rfl
        have W : d+1≤w := by have G := W0 Ow; rwa [ED] at G
        have Bk : ClockBudget (4*k) (A++w::r::R) :=
          clockBudgetReplaceMiddle (4*k) v w A (r::R) (by simp)
            (clockBudgetMono (by omega) _ Cbud) Ow W
        have HO : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed ((2*b+5)::(A++w::r::R))⟩ := by
          simpa only [List.cons_append,←Cc] using H
        have HC := postPeelTallDescendList a b k (A++w::r::R) T K Bk HO
        have Lr : (A++w::r::R).length-1=A.length+(r::R).length := by simp [Nat.add_comm,Nat.add_left_comm]
        rw [Lr,postPeelClockSweepMiddle] at HC
        let n' := n+(k*coreCount (A.length+(r::R).length)+tallChildOffset k)
        change MacroAt n'
            ⟨.mBR,(.O,2)::(.W,2*b+3-k+2)::tallChildSuffix a T k,oddRelayFeed (A'++w'::S)⟩ at HC
        have EJ : 4*k+j=4*slope := by dsimp [j]; omega
        have BS := clockBudgetSweep (4*k) j (A++v::r::R) (by omega)
          (by rwa [EJ])
        rw [postPeelClockSweepMiddle] at BS
        change ClockBudget j (A'++(v-d)::S) at BS
        have LS : S.length=(r::R).length := clockSweep_length _ _
        have LA : A'.length=A.length := postPeelSweepOlderLength _ _
        have NS : S≠[] := by intro HS; rw [HS,List.length_nil,List.length_cons] at LS; omega
        have JE : j%2=0 := by dsimp [j]; omega
        have JS : slope≤j := by dsimp [j]; omega
        have BJ : ClockBudget j (A'++(j*4^A'.length+1)::S) := by
          have EQ : v-d=j*4^A'.length+1 := by
            dsimp only [v,d]
            rw [EP,LA,show slope*(4*P)=(4*slope)*P by ac_rfl,←EJ,Nat.add_mul]
            change (4*k*P+j*P)+1-4*k*P=j*P+1
            omega
          rwa [EQ] at BS
        have Onew : w'%2=1 := by
          have D0 : d%2=0 := by dsimp [d]; rw [Nat.mul_assoc]; omega
          dsimp only [w']
          omega
        have LA' : l≤A'.length := by rw [LA]; simp only [List.length_cons] at L; omega
        obtain ⟨t,f,wf,F,Q,U,T0,LF,LQ,Of,JF,EF,PF,HF,BF,NW,RS,DF,Rf⟩ :=
          ih (n:=n') (a:=2*b+3-k) (w:=w') (slope:=j) (A:=A') (R:=S)
            (T:=tallChildSuffix a T k) LA' NS Onew (by omega) JE BJ HC
        have E : agedTallDigits (c::A).length w=
            (k::(agedTallDigits A.length w').1,(agedTallDigits A.length w').2) := by
          change agedTallDigits (A.length+1) w=_
          have G : agedTallDigits (A.length+1) w =
            ((agedNextDigit (A.length+1) w)::(agedTallDigits A.length (w-k*4^(A.length+1))).1,
              (agedTallDigits A.length (w-k*4^(A.length+1))).2) := rfl
          rw [G,ED]
        have Ppar : (2*b+3-k)%2=(3-k)%2 := by omega
        dsimp only at JF EF PF BF DF ⊢
        rw [E]
        simp only [List.take_succ_cons,List.drop_succ_cons,List.foldl_cons]
        rw [Ppar,LA] at PF
        rw [LA] at JF EF BF DF
        refine ⟨t,f,wf,F,Q,U,?_,?_,LQ.trans LS,Of,Nat.le_trans JS JF,EF,PF,?_,BF,?_,?_,DF,Rf⟩
        · dsimp [n'] at T0
          omega
        · rw [LA] at LF
          simp only [List.length_cons]
          omega
        · exact Or.inr ⟨by rcases HF with ⟨G,_⟩|⟨G,_⟩ <;> omega,by omega⟩

        · dsimp [w'] at NW
          omega
        · rw [RS,show S=clockSweep (4*d) (r::R) from rfl,clockSweep_add]
          have Wsum : 4*d+4*(w'-wf)=4*(w-wf) := by
            dsimp [w'] at NW ⊢
            omega
          rw [Wsum]
end
section
/-- The deposited prefix has one rail per pair. The old packet
remains at the back and pays the exact cumulative sweep. -/
theorem h452PostPeelRepeatOldTail (a : Nat) (W R : List Nat) (N : R≠[]) :
    ∃ P, P.length=W.length ∧
      (postPeelO2Result a W R).1=P++clockSweep (postPeelO2Reserve W.length) R := by
  induction W generalizing a R with
  | nil => exact ⟨[],rfl,by simp [postPeelO2Result,postPeelO2Reserve,leafClockSweepZero]⟩
  | cons b W ih =>
    let S := clockSweep 6 R
    let V := (2*a+3)::S
    obtain ⟨P,L,E⟩ := ih b V (by simp [V])
    let k := postPeelO2Reserve W.length
    have NS : S≠[] := by
      intro J
      have K := clockSweep_length 6 R
      change S.length=_ at K
      rw [J] at K
      exact N (List.length_eq_zero_iff.mp K.symm)
    have Q : clockSweep k V=(2*a+3-k)::clockSweep (postPeelO2Reserve (b::W).length) R := by
      change clockSweep k ((2*a+3)::S)=_
      cases E' : S with
      | nil => exact (NS E').elim
      | cons h U =>
        have F : clockSweep k ((2*a+3)::h::U)=(2*a+3-k)::clockSweep (4*k) (h::U) := rfl
        rw [F,←E',show S=clockSweep 6 R from rfl,clockSweep_add]
        rfl
    refine ⟨P++[2*a+3-k],by simp [L],?_⟩
    change (postPeelO2Result b W V).1=(P++[2*a+3-k])++_
    rw [E,Q,List.append_assoc]
    rfl
end
section
set_option exponentiation.threshold 4096 in
/-- In the narrow second-cut geometry the old penultimate rail is
exactly one above four times the cut scale. Descent pays away the scale
term and leaves a fixed width, independently of high repeated threes. -/
theorem h452NormalizeBootstrapMiddleOfDeficit (j q : Nat) :
    let D : Nat := 4^(j+367)
    let C : Nat := 76250534*4^353
    let w := D-(C-2)-1
    clockSweep (4*(w-1)) [4*D+1,q] =
      [1220008544*4^352+1,q+16*(D-C)] := by
  let D : Nat := 4^(j+367)
  let C : Nat := 76250534*4^353
  have K : C≤D := Nat.le_trans (by decide : C≤4^367)
    (Nat.pow_le_pow_right (by decide : 0<4) (by omega))
  have J : 2≤C := by decide
  have V : D-(C-2)-1-1=D-C := by omega
  have M : 4*C=1220008544*4^352 := by decide
  change clockSweep (4*(D-(C-2)-1-1)) [4*D+1,q] =
      [1220008544*4^352+1,q+16*(D-C)]
  rw [V,←M]
  simp only [clockSweep,List.cons.injEq,and_true]
  constructor <;> omega
end
section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def postPeelAfterTwo : List Nat :=
    [3,1,3,1,0,2,0,0,2,1,1,2,2]++List.replicate 352 0

private theorem postPeelFirstTwo (j : Nat) :
    let D := List.replicate j 3++dTwoPostPeelFloor
    (D.take (j+1)).foldl (fun j k => 4*(j-k)) 4=8 ∧
    D.drop (j+1)=postPeelAfterTwo := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    simpa only [List.replicate_succ,List.cons_append,List.take_succ_cons,List.drop_succ_cons,
      List.foldl_cons,show 4*(4-3)=4 by decide] using ih

private theorem postPeelAfterTwoFacts (p : Nat) :
    (postPeelAfterTwo.take 13).foldl (fun _ k => (3-k)%2) p=1 ∧
    postPeelAfterTwo.drop 13=List.replicate 352 0 := by
  constructor
  · rfl
  · decide +kernel

theorem dTwoPostPeelOnlyZeroDigits (l w : Nat)
    (H : agedTallDigits l w=(List.replicate l 0,1)) : w=1 := by
  induction l generalizing w with
  | zero => exact (congrArg Prod.snd H)
  | succ l ih =>
    let k := agedNextDigit (l+1) w
    have H' : (k::(agedTallDigits l (w-k*4^(l+1))).1,
      (agedTallDigits l (w-k*4^(l+1))).2)=(0::List.replicate l 0,1) := H
    have E := congrArg Prod.fst H'
    simp only [List.cons.injEq] at E
    have F := congrArg Prod.snd H'
    have G : agedTallDigits l (w-k*4^(l+1))=(List.replicate l 0,1) :=
      Prod.ext E.2 F
    have V := ih _ G
    simpa only [E.1,Nat.zero_mul,Nat.sub_zero] using V

/-- Under the second marked tall-cut guards, all 352 zero digits
and the 351-pair return corridor really execute. The earlier
fixed 2 digit doubles the minimum reserve; the old width is
large enough at the final left slot without imposing a stronger
premise on the donor. -/
theorem bH452PostPeelCutThroughZeroBandControl {n : Nat}
    (j a : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (L : A.length=j+366) (q₀ : Nat) (ER : R=[4*4^(j+367)+1,q₀])
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
      oddRelayFeed (A++(4^(j+367)-dTwoPostPeelDef-1)::R)⟩) :
    ∃ (t z q : Nat) (P : List Nat) (U : List (TokL × Nat)), n≤t ∧ P.length=352 ∧
      MacroAt t ⟨.mBR,postPeelO2Left z [] U,oddRelayFeed (P++[1220008542*4^352-1,q])⟩ := by
  have LR : R.length=2 := by rw [ER]; rfl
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
  obtain ⟨t,b,x,X,Y,U,Nt,LX,LY,Ox,C0,C1,Bpar,C2,BX,WX,SX,DX,HX⟩ :=
    bH452MarkedPrefixReserveExact (j+1) a w 4 A R T (by omega) N OW (by decide) (by decide) V H
  have FT := postPeelFirstTwo j
  rw [DG] at DX BX
  simp only [FT.1,FT.2] at DX BX
  have NY : Y≠[] := by intro Z; simp [Z,LR] at LY
  obtain ⟨t',c,y,Z,Q,W,Nt',LZ,LQ,Oy,D0,D1,Cpar,D2,BZ,WZ,SZtail,DZ,HZ⟩ :=
    bH452MarkedPrefixReserveExact 13 b x 8 X Y U (by omega) NY Ox (by decide) (by decide) BX HX
  have SZ : Z.length=352 := by omega
  have SQ : Q.length=2 := LQ.trans (LY.trans LR)
  have D6 : 6≤c+2 := by rcases D2 with ⟨_,Z⟩|⟨E,_⟩ <;> omega
  have CQ : c%2=1 := by
    rw [DX] at Cpar
    exact Cpar.trans (postPeelAfterTwoFacts (b%2)).1
  rw [DX] at DZ
  simp only [(postPeelAfterTwoFacts 0).2] at DZ
  have Zy : y=1 := by rw [←SZ] at DZ; exact dTwoPostPeelOnlyZeroDigits Z.length y DZ
  have EQ : Q=clockSweep (4*(w-1)) R := by
    rw [SZtail,SX,clockSweep_add,Zy]
    have E : 4*(w-x)+4*(x-1)=4*(w-1) := by omega
    rw [E]
  have PQ : Q=[1220008544*4^352+1,q₀+16*(4^(j+367)-76250534*4^353)] := by
    rw [EQ,ER]
    exact h452NormalizeBootstrapMiddleOfDeficit j q₀
  let slope := (postPeelAfterTwo.take 13).foldl (fun j k => 4*(j-k)) 8
  have Bslow : 4≤slope := by decide +kernel
  rw [DX] at BZ
  change ClockBudget slope (Z++(slope*4^Z.length+1)::Q) at BZ
  have B4 : ClockBudget 4 (Z++(4*4^Z.length+1)::Q) :=
    clockBudgetReplaceMiddle 4 (slope*4^Z.length+1) (4*4^Z.length+1) Z Q
      (by intro Z; simp [Z] at SQ) (clockBudgetMono Bslow _ BZ) (by omega) (by omega)
  have Lrev := List.length_reverse (as:=Z)
  cases E : Z.reverse with
  | nil => simp [E,SZ] at Lrev
  | cons u S =>
    cases E' : S with
    | nil => simp [E,E',SZ] at Lrev
    | cons v S =>
      rw [E'] at E
      cases Q with
      | nil => simp at SQ
      | cons p Q =>
        cases Q with
        | nil => simp at SQ
        | cons q Q =>
          have QQ : Q=[] := by simpa using SQ
          subst Q
          rw [Zy] at HZ
          let K := dTwoPostPeelSlots (S++[c+2])
          let f := postPeelO2Result ((v-5)/2) K [u,p-10,q+40]
          have BF := bH452PostPeelZeroBand u v p q (c+2) Z S W E (by omega) (by omega) B4 HZ
          have KL : K.length=351 := by
            simp only [K,dTwoPostPeelSlots_length,List.length_append,List.length_cons,List.length_nil]
            rw [E,List.length_cons,List.length_cons,SZ] at Lrev
            omega
          have Pv : p=1220008544*4^352+1 := by
            exact (List.cons.inj PQ).1
          obtain ⟨V,LV,EV⟩ := h452PostPeelRepeatOldTail ((v-5)/2) K [u,p-10,q+40] (by simp)
          have EC : postPeelO2Reserve K.length+2=2*4^351 := by
            rw [KL]
            exact postPeelO2ReserveClosed 351
          let k := postPeelO2Reserve K.length
          have EP : (p-10)-4*k=1220008542*4^352-1 := by
            have F : 4^352=4*4^351 := by decide +kernel
            change k+2=2*4^351 at EC
            rw [Pv,F]
            have H : 1≤(4:Nat)^351 := Nat.one_le_pow _ _ (by decide)
            omega
          change f.1=V++clockSweep k [u,p-10,q+40] at EV
          have EE : f.1=(V++[u-k])++[1220008542*4^352-1,q+40+16*k] := by
            rw [EV,←EP,List.append_assoc]
            simp only [clockSweep,List.singleton_append]
            rw [show 4*(4*k)=16*k by omega]
          change MacroAt (t'+7*Z.length+708+f.2)
            ⟨.mBR,postPeelO2Left ((((v-5)/2)::K).getLast?.getD 0) [] W,oddRelayFeed f.1⟩ at BF
          rw [EE] at BF
          exact ⟨_,_,_,_,W,by omega,by simp [LV,KL],BF⟩

end

section
set_option exponentiation.threshold 4096

def postPeelO2SpareDeposits (r : Nat) : Nat → List Nat → Prop
  | _,[] => True
  | p,q::qs =>
    postPeelO2Reserve qs.length+r*4^qs.length+1≤2*p+3 ∧
      postPeelO2SpareDeposits r q qs

/-- Preserve a residual reserve across every homogeneous pair.
Each old rail pays its exact six-unit bill, which when pulled back
to the final stack depth grows geometrically. -/
theorem dTwoPostPeelO2BudgetAndSpare (r p : Nat) (ps R : List Nat)
    (LR : 2≤R.length)
    (B : ClockBudget (postPeelO2Reserve ps.length+r*4^ps.length) R)
    (D : postPeelO2SpareDeposits r p ps) :
    postPeelO2Budget p ps R ∧ ClockBudget r (postPeelO2Result p ps R).1 := by
  induction ps generalizing p R with
  | nil => exact ⟨trivial,by simpa [postPeelO2Result,postPeelO2Reserve] using B⟩
  | cons q qs ih =>
    let k := postPeelO2Reserve qs.length+r*4^qs.length
    have D0 : postPeelO2Reserve (q::qs).length+r*4^(q::qs).length=6+4*k := by
      simp only [k,List.length_cons,postPeelO2Reserve,Nat.pow_succ,Nat.mul_add]
      rw [show r*(4^qs.length*4)=4*(r*4^qs.length) by ac_rfl]
      omega
    obtain ⟨HD,HQ⟩ := D
    rw [D0] at B
    have C := clockBudgetSweep 6 (4*k) R (by decide) B
    let V := (2*p+3)::clockSweep 6 R
    have BV : ClockBudget k V := by
      cases Z : clockSweep 6 R with
      | nil =>
        have L := clockSweep_length 6 R
        rw [Z] at L
        simp at L
        omega
      | cons h T =>
        rw [Z] at C
        dsimp only [V]; rw [Z]
        exact ⟨by omega,HD,C⟩
    have LV : 2≤V.length := by simp only [V,List.length_cons,clockSweep_length]; omega
    obtain ⟨A,S⟩ := ih q V LV BV HQ
    exact ⟨⟨clockBudgetMono (by omega) _ B,A⟩,S⟩

theorem dTwoPostPeelSpareDepositsFromDepth (r v w : Nat) (U : List Nat)
    (B : dTwoPostPeelDescGeo (r+2) (v::U)) :
    postPeelO2SpareDeposits r ((v-5)/2) (dTwoPostPeelSlots (U++[w])) := by
  induction U generalizing v with
  | nil =>
    obtain ⟨E,V,B0⟩ := B
    change postPeelO2Reserve 0+r*4^0+1≤2*((v-5)/2)+3 ∧ True
    simp only [postPeelO2Reserve,Nat.pow_zero,Nat.mul_one,Nat.zero_add]
    simp only [List.length_nil,Nat.pow_zero,Nat.mul_one] at V
    refine ⟨?_,trivial⟩
    by_cases H : 5≤v
    · have E' : 2*((v-5)/2)+3=v-2 := by omega
      rw [E']
      omega
    · omega
  | cons u U ih =>
    obtain ⟨E,V,B0⟩ := B
    let k := (dTwoPostPeelSlots (U++[w])).length
    change postPeelO2Reserve k+r*4^k+1≤2*((v-5)/2)+3 ∧
      postPeelO2SpareDeposits r ((u-5)/2) (dTwoPostPeelSlots (U++[w]))
    refine ⟨?_,ih u B0⟩
    have L : k=U.length+1 := by simp [k]
    change (r+2)*4^(U.length+1)+1≤v at V
    rw [←L] at V
    have G := postPeelO2ReserveClosed k
    rw [Nat.add_mul] at V
    have Z : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
    omega

/-- The extra reserve at the start of the zero band survives all
351 transfer pairs, minus precisely two. -/
theorem dTwoPostPeelBandSpare (r u v p q w : Nat) (U : List Nat)
    (B : dTwoPostPeelDescGeo (r+2) (u::v::U))
    (P0 : p%2=1) (PQ : (r+2)*4^((u::v::U).length+1)+1≤p) (Q : q%2=1) :
    let S := dTwoPostPeelSlots (U++[w])
    ClockBudget r (postPeelO2Result ((v-5)/2) S [u,p-10,q+40]).1 := by
  let S := dTwoPostPeelSlots (U++[w])
  have L : S.length=U.length+1 := by simp [S]
  let k := postPeelO2Reserve S.length+r*4^S.length
  have K : k+2=(r+2)*4^S.length := by
    have E := postPeelO2ReserveClosed S.length
    dsimp [k]
    rw [Nat.add_mul]
    omega
  have F : ClockBudget k [u,p-10,q+40] := by
    obtain ⟨Odd,N,B⟩ := B
    change (r+2)*4^(U.length+1)+1≤u at N
    rw [←L] at N
    have J : (u::v::U).length+1=S.length+2 := by simp only [List.length_cons,L]
    rw [J,Nat.pow_add,show (4:Nat)^2=16 by decide,←Nat.mul_assoc,←K] at PQ
    exact ⟨Odd,by omega,by omega,by omega,by change (q+40)%2=1; omega⟩
  exact (dTwoPostPeelO2BudgetAndSpare r ((v-5)/2) S [u,p-10,q+40] (by simp) F
    (dTwoPostPeelSpareDepositsFromDepth r v w U B.2.2)).2

/-- The bill on the old suffix through the sixteen measured mixed
cores, before accounting for newly inserted words. -/
theorem dTwoPostPeelMixedBill :
    ([(2,0),(4,0),(4,1),(2,3),(2,4),(4,4),(4,5),(2,6),
       (4,6),(2,7),(4,7),(4,8),(2,9),(2,10),(2,12),(4,13)] : List (Nat×Nat)).foldl
      (fun a (q,k) => a+q*4^k) 0 = 305002134 := by decide +kernel

end

section
set_option exponentiation.threshold 4096
theorem bH452PostPeelZeroBandWithSpare {n : Nat}
    (r u v p q w : Nat) (A U : List Nat)
    (T : List (TokL × Nat)) (Z : A.reverse=u::v::U) (WO : w%2=1) (W : 5≤w)
    (RS : 4≤r+2)
    (B : ClockBudget (r+2) (A++((r+2)*4^A.length+1)::[p,q]))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,w)::T,oddRelayFeed (A++[1,p,q])⟩) :
    let S := dTwoPostPeelSlots (U++[w])
    let f := postPeelO2Result ((v-5)/2) S [u,p-10,q+40]
    ClockBudget r f.1 ∧ MacroAt (n+7*A.length+708+f.2)
      ⟨.mBR,postPeelO2Left ((((v-5)/2)::S).getLast?.getD 0) [] T,oddRelayFeed f.1⟩ := by
  obtain ⟨B0,BR⟩ := (dTwoFloorBudgetPrefix (r+2) A (((r+2)*4^A.length+1)::[p,q]) (by simp)).1 B
  have BZ := dTwoPostPeelReverseDeposit (r+2) A.reverse (by simpa only [List.reverse_reverse] using B0)
  rw [Z] at BZ
  obtain ⟨Po,Ps,Qo⟩ := BR.2.2
  change q%2=1 at Qo
  have LU : A.length=(u::v::U).length := by rw [←List.length_reverse (as:=A),Z]
  have PA : (r+2)*4^((u::v::U).length+1)+1≤p := by
    rw [←LU,Nat.pow_succ]
    have E : (r+2)*(4^A.length*4)=4*((r+2)*4^A.length) := by ac_rfl
    rwa [E]
  have B4 := clockBudgetReplaceMiddle 4 ((r+2)*4^A.length+1) (4*4^A.length+1)
    A [p,q] (by simp) (clockBudgetMono RS _ B) (by omega) (by omega)
  exact ⟨dTwoPostPeelBandSpare r u v p q w U BZ Po PA Qo,
    bH452PostPeelZeroBand u v p q w A U T Z WO W B4 H⟩

end
section
/-- Each child records the actual donated head and the minimum
reserve at its position. The tape left behind is exact. -/
inductive H452LeftLedger : Nat → Nat → List (TokL × Nat) → List Nat →
    Nat → List (TokL × Nat) → Prop
  | nil (s a : Nat) (T : List (TokL × Nat)) : H452LeftLedger s a T [] a T
  | cons {s a k : Nat} {T : List (TokL × Nat)} {ks f U} (b : Nat)
      (B : s+1≤2*b+5)
      (R : H452LeftLedger (4*(s-k)) (2*b+3-k) (tallChildSuffix a T k) ks f U) :
      H452LeftLedger s a T (k::ks) f U
end
section
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
theorem bH452MarkedPrefixReserveDetailExact {n : Nat}
    (l a w slope : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (L : l≤A.length) (NR : R≠[]) (Ow : w%2=1)
    (J : 4≤slope) (Je : slope%2=0)
    (BV : ClockBudget slope (A++(slope*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (A++w::R)⟩) :
    let ds := (agedTallDigits A.length w).1
    let j := (ds.take l).foldl (fun j k => 4*(j-k)) slope
    ∃ t b w' A' R' T', n≤t ∧ A'.length+l=A.length ∧ R'.length=R.length ∧
      w'%2=1 ∧ slope≤j ∧ j%2=0 ∧
      b%2=(ds.take l).foldl (fun _ k => (3-k)%2) (a%2) ∧
      (b+2=a+2 ∧ l=0 ∨ slope-2≤b+2 ∧ 0<l) ∧
      ClockBudget j (A'++(j*4^A'.length+1)::R') ∧
      w'≤w ∧ R'=clockSweep (4*(w-w')) R ∧
      agedTallDigits A'.length w'=(ds.drop l,(agedTallDigits A.length w).2) ∧
      H452LeftLedger slope a T (ds.take l) b T' ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,b+2)::T',oddRelayFeed (A'++w'::R')⟩ := by
  induction l generalizing n a w slope A R T with
  | zero =>
    exact ⟨n,a,w,A,R,T,by omega,by omega,rfl,Ow,Nat.le_refl slope,Je,rfl,by exact Or.inl ⟨rfl,rfl⟩,BV,by omega,by simp only [Nat.sub_self,Nat.mul_zero,p6SweepZero],rfl,.nil _ _ _,H⟩
  | succ l ih =>
    cases A with
    | nil => simp at L
    | cons c A =>
      cases R with
      | nil => exact (NR rfl).elim
      | cons r R =>
        let P := 4^A.length
        let k := agedNextDigit (A.length+1) w
        let j := 4*(slope-k)
        let v := slope*4^(A.length+1)+1
        let d := (4*k)*P
        let w' := w-d
        let S := clockSweep (4*d) (r::R)
        let A' := sweepOlderPrefix (4*k) A
        have B0 : ClockBudget slope (c::(A++v::r::R)) := BV
        have Cpar : c%2=1 := by cases A <;> exact B0.1
        have Csize : slope+1≤c := by cases A <;> exact B0.2.1
        have Cbud : ClockBudget (4*slope) (A++v::r::R) := by cases A <;> exact B0.2.2
        let b := (c-5)/2
        have Cc : c=2*b+5 := by dsimp [b]; omega
        obtain ⟨K0,W0⟩ := postPeelNextDigitBound (A.length+1) w
        have K : k≤3 := K0
        have EP : 4^(A.length+1)=4*P := by rw [Nat.pow_succ,Nat.mul_comm]
        have ED : k*4^(A.length+1)=d := by rw [EP]; dsimp [d]; ac_rfl
        have W : d+1≤w := by have G := W0 Ow; rwa [ED] at G
        have Bk : ClockBudget (4*k) (A++w::r::R) :=
          clockBudgetReplaceMiddle (4*k) v w A (r::R) (by simp)
            (clockBudgetMono (by omega) _ Cbud) Ow W
        have HO : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed ((2*b+5)::(A++w::r::R))⟩ := by
          simpa only [List.cons_append,←Cc] using H
        have HC := postPeelTallDescendList a b k (A++w::r::R) T K Bk HO
        have Lr : (A++w::r::R).length-1=A.length+(r::R).length := by simp [Nat.add_comm,Nat.add_left_comm]
        rw [Lr,postPeelClockSweepMiddle] at HC
        let n' := n+(k*coreCount (A.length+(r::R).length)+tallChildOffset k)
        change MacroAt n'
            ⟨.mBR,(.O,2)::(.W,2*b+3-k+2)::tallChildSuffix a T k,oddRelayFeed (A'++w'::S)⟩ at HC
        have EJ : 4*k+j=4*slope := by dsimp [j]; omega
        have BS := clockBudgetSweep (4*k) j (A++v::r::R) (by omega)
          (by rwa [EJ])
        rw [postPeelClockSweepMiddle] at BS
        change ClockBudget j (A'++(v-d)::S) at BS
        have LS : S.length=(r::R).length := clockSweep_length _ _
        have LA : A'.length=A.length := postPeelSweepOlderLength _ _
        have NS : S≠[] := by intro HS; rw [HS,List.length_nil,List.length_cons] at LS; omega
        have JE : j%2=0 := by dsimp [j]; omega
        have JS : slope≤j := by dsimp [j]; omega
        have BJ : ClockBudget j (A'++(j*4^A'.length+1)::S) := by
          have EQ : v-d=j*4^A'.length+1 := by
            dsimp only [v,d]
            rw [EP,LA,show slope*(4*P)=(4*slope)*P by ac_rfl,←EJ,Nat.add_mul]
            change (4*k*P+j*P)+1-4*k*P=j*P+1
            omega
          rwa [EQ] at BS
        have Onew : w'%2=1 := by
          have D0 : d%2=0 := by dsimp [d]; rw [Nat.mul_assoc]; omega
          dsimp only [w']
          omega
        have LA' : l≤A'.length := by rw [LA]; simp only [List.length_cons] at L; omega
        obtain ⟨t,f,wf,F,Q,U,T0,LF,LQ,Of,JF,EF,PF,HF,BF,NW,RS,DF,LFd,Rf⟩ :=
          ih (n:=n') (a:=2*b+3-k) (w:=w') (slope:=j) (A:=A') (R:=S)
            (T:=tallChildSuffix a T k) LA' NS Onew (by omega) JE BJ HC
        have E : agedTallDigits (c::A).length w=
            (k::(agedTallDigits A.length w').1,(agedTallDigits A.length w').2) := by
          change agedTallDigits (A.length+1) w=_
          have G : agedTallDigits (A.length+1) w =
            ((agedNextDigit (A.length+1) w)::(agedTallDigits A.length (w-k*4^(A.length+1))).1,
              (agedTallDigits A.length (w-k*4^(A.length+1))).2) := rfl
          rw [G,ED]
        have Ppar : (2*b+3-k)%2=(3-k)%2 := by omega
        dsimp only at JF EF PF BF DF ⊢
        rw [E]
        simp only [List.take_succ_cons,List.drop_succ_cons,List.foldl_cons]
        rw [Ppar,LA] at PF
        rw [LA] at JF EF BF DF LFd
        refine ⟨t,f,wf,F,Q,U,?_,?_,LQ.trans LS,Of,Nat.le_trans JS JF,EF,PF,?_,BF,?_,?_,DF,?_,Rf⟩
        · dsimp [n'] at T0
          omega
        · rw [LA] at LF
          simp only [List.length_cons]
          omega
        · exact Or.inr ⟨by rcases HF with ⟨G,_⟩|⟨G,_⟩ <;> omega,by omega⟩
        · dsimp [w'] at NW
          omega
        · rw [RS,show S=clockSweep (4*d) (r::R) from rfl,clockSweep_add]
          have Wsum : 4*d+4*(w'-wf)=4*(w-wf) := by
            dsimp [w'] at NW ⊢
            omega
          rw [Wsum]
        · exact .cons b (Cc ▸ Csize) LFd

end

end BB6.H452
