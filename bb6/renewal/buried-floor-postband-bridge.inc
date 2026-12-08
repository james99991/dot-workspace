
section
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- An additive two extra units on every high-place rail are
unchanged when a leading third-child descent lowers the slope. -/
def dTwoPostPeelStrictPrefix (k : Nat) : List Nat → Prop
  | [] => True
  | h::R => h%2=1 ∧ k+3≤h ∧ dTwoPostPeelStrictPrefix (4*k) R

private theorem h452PostPeelStrictSpend (k q : Nat) (R : List Nat) (E : k%2=0)
    (B : dTwoPostPeelStrictPrefix (k+q) R) :
    dTwoPostPeelStrictPrefix q (sweepOlderPrefix k R) := by
  induction R generalizing k q with
  | nil => trivial
  | cons c R ih =>
    obtain ⟨O,C,F⟩ := B
    change (c-k)%2=1 ∧ q+3≤c-k ∧ dTwoPostPeelStrictPrefix (4*q) (sweepOlderPrefix (4*k) R)
    exact ⟨by omega,by omega,ih (4*k) (4*q) (by omega) (by simpa only [Nat.mul_add] using F)⟩

private theorem h452PostPeelSweepSplit (k : Nat) (A R : List Nat) :
    sweepOlderPrefix k (A++R)=sweepOlderPrefix k A++sweepOlderPrefix (k*4^A.length) R := by
  induction A generalizing k with
  | nil => simp [sweepOlderPrefix]
  | cons a A ih =>
    simp only [sweepOlderPrefix,List.cons_append,List.length_cons,ih]
    rw [show (4*k)*4^A.length=k*4^(A.length+1) by rw [Nat.pow_succ]; ac_rfl]

/-- The unbounded leading threes deposit exactly a paired-zero
left strip. A strict two-unit margin on those selected rails
guarantees that every nonterminal word in the strip is positive
for the inverse eleven-step pull. -/
theorem bH452PostPeelLeadThreePack {n : Nat}
    (j a : Nat) (P Q R : List Nat) (T : List (TokL × Nat))
    (LP : P.length=j) (LQ : Q.length=366) (NR : R≠[])
    (Ea : a%2=0) (Ha : 2≤a)
    (BP : dTwoPostPeelStrictPrefix 4 P)
    (B : ClockBudget 4 ((P++Q)++(4*4^(j+366)+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
      oddRelayFeed ((P++Q)++(4^(j+367)-dTwoPostPeelDef-1)::R)⟩) :
    ∃ (t b : Nat) (W Q' S : List Nat), n≤t ∧ 2≤b ∧ b%2=0 ∧ W.length=j ∧
      Q'.length=366 ∧ S.length=R.length ∧ S≠[] ∧
      ClockBudget 4 (Q'++(4*4^Q'.length+1)::S) ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,b+2)::h452PostBandPullSlots W T,
        oddRelayFeed (Q'++(4^367-dTwoPostPeelDef-1)::S)⟩ := by
  induction j generalizing n a P Q R T with
  | zero =>
    have E : P=[] := List.length_eq_zero_iff.mp LP
    subst P
    exact ⟨n,a,[],Q,R,by omega,Ha,Ea,rfl,LQ,rfl,NR,by simpa [LQ] using B,H⟩
  | succ j ih =>
    cases P with
    | nil => simp at LP
    | cons c P =>
      cases R with
      | nil => exact (NR rfl).elim
      | cons h R =>
        have LP1 : P.length=j := by simpa only [List.length_cons,Nat.add_right_cancel_iff] using LP
        obtain ⟨O,C,BP1⟩ := BP
        let F := P++Q
        let D := 4^(j+367)
        let w := 4*D-dTwoPostPeelDef-1
        let v := 4*4^(j+1+366)+1
        have FL : F.length=j+366 := by simp [F,LP1,LQ]
        have N4 : 4^(j+1+367)=4*D := by
          dsimp only [D]
          rw [show j+1+367=j+367+1 by omega,Nat.pow_succ,Nat.mul_comm]
        rw [N4] at H
        have B0 : ClockBudget 4 (c::(F++v::(h::R))) := B
        have B16 : ClockBudget 16 (F++v::(h::R)) := by
          cases E : F++v::(h::R) with
          | nil => simp at E
          | cons h S => rw [E] at B0; exact B0.2.2
        have VF : (4:Nat)*4^F.length=D := by
          calc
            (4:Nat)*4^F.length=4^F.length*4 := Nat.mul_comm _ _
            _=4^(F.length+1) := (Nat.pow_succ 4 F.length).symm
            _=D := by rw [FL]
        have K : dTwoPostPeelDef+2≤D := Nat.le_trans
          (by decide +kernel : dTwoPostPeelDef+2≤4^367)
          (Nat.pow_le_pow_right (by decide : 0<4) (by omega))
        have De : D%2=0 := by
          dsimp only [D]
          rw [Nat.pow_add,Nat.mul_mod,show (4:Nat)^367%2=0 by decide +kernel]
          simp
        have Ce : dTwoPostPeelDef%2=0 := by decide +kernel
        have Wo : w%2=1 := by dsimp [w]; omega
        have AC : 12*4^F.length=3*D := by rw [←VF,←Nat.mul_assoc]
        have BW : ClockBudget 12 (F++w::(h::R)) := clockBudgetReplaceMiddle 12 v w F (h::R) NR
           (clockBudgetMono (by decide : 12≤16) _ B16) Wo (by rw [AC]; dsimp [w]; omega)
        have bf : 2*((c-5)/2)+5=c := by omega
        let x := 2*((c-5)/2)+3-3
        let t := n+(3*coreCount ((F++w::(h::R)).length-1)+tallChildOffset 3)
        have Step := postPeelTallDescendList a ((c-5)/2) 3 (F++w::(h::R)) T (by decide) BW (by
          rw [bf]
          exact H)
        rw [show 4*(3:Nat)=12 by decide] at Step
        let V := clockSweep (4*(12*4^F.length)) (h::R)
        let P' := sweepOlderPrefix 12 P
        let Q' := sweepOlderPrefix (12*4^P.length) Q
        rw [postPeelClockSweepMiddle,h452PostPeelSweepSplit] at Step
        have XL : x%2=0 ∧ 2≤x := by dsimp [x]; omega
        have WX : w-12*4^F.length=D-dTwoPostPeelDef-1 := by rw [AC]; dsimp [w]; omega
        have P'L : P'.length=j := (postPeelSweepOlderLength _ _).trans LP1
        have Q'L : Q'.length=366 := (postPeelSweepOlderLength _ _).trans LQ
        have VL : V.length=(h::R).length := clockSweep_length _ _
        have VN : V≠[] := by intro V0; rw [V0] at VL; simp at VL
        rw [WX] at Step
        have Bnew := clockBudgetSweep 12 4 (F++v::h::R) (by decide) B16
        rw [postPeelClockSweepMiddle,h452PostPeelSweepSplit] at Bnew
        have E : v-12*4^F.length=4*4^(j+366)+1 := by
          rw [AC]
          have VV : 4^(j+1+366)=D := by simp [D,show j+1+366=j+367 by omega]
          dsimp only [v]
          rw [VV]
          have M : 4*4^(j+366)=D := by simpa only [FL] using VF
          rw [M]
          omega
        rw [E] at Bnew
        have PF : dTwoPostPeelStrictPrefix 4 P' :=
          h452PostPeelStrictSpend 12 4 P (by decide) BP1
        obtain ⟨u,b,S,Z,C,Hn,Hb,Ob,Ls,Lz,Lc,Nc,Vc,Hc⟩ :=
          ih (n:=t) x P' Q' V (tallChildSuffix a T 3) P'L Q'L VN XL.1 XL.2 PF Bnew Step
        have E1 : 2*(a/2-1)+2=a := by omega
        rw [show tallChildSuffix a T 3=h452PostBandPullSlots [a/2-1] T by
          simp [tallChildSuffix,h452PostBandPullSlots,E1]] at Hc
        have XP : h452PostBandPullSlots (S++[a/2-1]) T=
            h452PostBandPullSlots S (h452PostBandPullSlots [a/2-1] T) := by
          simp [h452PostBandPullSlots,List.foldr_append]
        rw [←XP] at Hc
        refine ⟨u,b,S++[a/2-1],Z,C,?_,Hb,Ob,by simp [Ls],Lz,Lc.trans VL,Nc,Vc,Hc⟩
        dsimp [t] at Hn
        omega

#print axioms bH452PostPeelLeadThreePack
end
section
/-- Right packet of the mixed band, in logical coordinates, with
the physical widths stored separately by the mixed-band checker. -/
def h452MixedRightCoordinates (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 r3 : Nat)
    (R : List Nat) : List Nat :=
    [l35-1,l31-1,l29-1,l27-1,l23-1,l21-1,l19-1,l15-1,l13-1,l11-1,l7-1,l3-1,r3-1]++
      (clockSweep 1220008536 R).map (fun r => (r-3)/2)

theorem bH452PostBandMixedReturnExact {n : Nat}
    (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3 h p q z : Nat)
    (W R U : List Nat)
    (P : ∀ a ∈ [l35,l31,l29,l27,l23,l21,l19,l15,l13,l11,l7,l3,r3], 1≤a)
    (PA : 1≤l41) (PB : 1≤l37)
    (PR : ∀ b ∈ clockSweep 1220008536 R, b%2=1 ∧ 3≤b)
    (E : (h452MixedRightCoordinates l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 r3 R).reverse++
      [l37-1,l41-1]++h::W=p::q::z::U)
    (H : MacroAt n (h452PostBandMixedResult l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3
      ((.Z,0)::(.W,2*h+2)::h452PostBandPullSlots W [(.Z,0),(.W,0),(.Z,0),(.O,0)]) R)) :
    MacroAt (n+18*(W.length+1)+229+7*(R.length+13))
      ⟨.mEL,(.O,1)::(.W,2*q+1)::(.O,0)::(.W,2*z+2)::(.Z,1)::
        h452PostBandTurnStack U [(.W,1),(.O,1)],
        [(.W,1),(.O,1),(.W,2*p+1),(.O,1),(.W,9)]⟩ := by
  let V := h452MixedRightCoordinates l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 r3 R
  have NV : V≠[] := by simp [V,h452MixedRightCoordinates]
  have VL : V.length=R.length+13 := by simp [V,h452MixedRightCoordinates] <;> omega
  have S (x : Nat) (hx : x∈[l35,l31,l29,l27,l23,l21,l19,l15,l13,l11,l7,l3,r3]) :
      2*(x-1)+3=2*x+1 := by have H := P x hx; omega
  have FR : ((clockSweep 1220008536 R).map (fun b => (b-3)/2)).map (fun b => 2*b+3)
    =clockSweep 1220008536 R := by
    rw [List.map_map]
    calc
      _ = (clockSweep 1220008536 R).map id := by
        apply List.map_congr_left
        intro b hb
        have B := PR b hb
        dsimp
        omega
      _ = _ := List.map_id _
  have D : h452PostBandOddSlots V =
    [2*l35+1,2*l31+1,2*l29+1,2*l27+1,2*l23+1,2*l21+1,2*l19+1,2*l15+1,2*l13+1,2*l11+1,
      2*l7+1,2*l3+1,2*r3+1]++clockSweep 1220008536 R := by
    simp only [V,h452MixedRightCoordinates,h452PostBandOddSlots,List.map_append,List.map_cons,List.map_nil,FR]
    have Hl35 := S l35 (by simp)
    have Hl31 := S l31 (by simp)
    have Hl29 := S l29 (by simp)
    have Hl27 := S l27 (by simp)
    have Hl23 := S l23 (by simp)
    have Hl21 := S l21 (by simp)
    have Hl19 := S l19 (by simp)
    have Hl15 := S l15 (by simp)
    have Hl13 := S l13 (by simp)
    have Hl11 := S l11 (by simp)
    have Hl7 := S l7 (by simp)
    have Hl3 := S l3 (by simp)
    have Hr3 := S r3 (by simp)
    simp only [Hl35,Hl31,Hl29,Hl27,Hl23,Hl21,Hl19,Hl15,Hl13,Hl11,Hl7,Hl3,Hr3]
  have C := bH452PostBandReturnExact l41 l37 p q z (h::W) V U PA PB NV E (by
    simpa only [D,corePack,h452PostBandPullSlots,List.foldr_cons,List.cons_append,List.nil_append,
      h452PostBandMixedResult] using H)
  simpa only [List.length_cons,VL] using C
#print axioms bH452PostBandMixedReturnExact
end
