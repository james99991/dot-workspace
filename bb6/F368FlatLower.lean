import F368FlatFamily

namespace BB6.F368.FlatLower
open BB6.F368.TwoSweep
open BB6.F368.ThinGate
open BB6.F368.FusedBoundary
open BB6.F368.FusedFlatRank
open BB6.F368.FlatWord
open BB6.F368.LeftProvenance (preIndex Has11)
open BB6.F368.RightLanguage (Lang firstDepositOne rightBase)
open BB6.F368.WideGate (finitePre finiteRightSweep finiteSuffix)

def Tagged (x : Bool) (L R : Side) : Prop :=
  (x=false ∧ L=zeroSide ∧ R=P zeroSide) ∨ ExitShape (a x L R)

private theorem tagForbidsShort {x : Bool} {L R : Side}
    (h : Tagged x L R) (r4 : R 4=false) : x=false ∧ L=zeroSide ∧ R=P zeroSide := by
  rcases h with z|e
  · exact z
  · cases e with
    | fQP => cases r4
    | fQQ => cases r4
    | bP => cases r4
    | bQP => cases r4

private theorem depLen (x : Bool) (vs : List Bool) :
    (deposition x vs).length=2*vs.length := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih => simp [deposition,ih]; omega

private theorem depZero (x : Bool) (vs : List Bool) (L : Side)
    (i : Nat) (hi : i<vs.length) : pre (deposition x vs) L (2*i)=false := by
  induction vs generalizing x L i with
  | nil => simp at hi
  | cons v vs ih =>
    change pre (deposition v vs++[false,!x]) L (2*i)=false
    rw [preAppend]
    by_cases j : i<vs.length
    · exact ih v _ i j
    · have E : i=vs.length := by simp at hi; omega
      rw [E,←depLen v vs,show (deposition v vs).length=(deposition v vs).length+0 by omega,preIndex]
      rfl

theorem consumedBankBound {x : Bool} {vs : List Bool} {L T U : Side} {j : Nat}
    (h : pre (deposition x vs) L=pre [false,true,false] T) (flat : FlatLeave T U j) :
    vs.length≤j+2 := by
  obtain ⟨w,hw,E⟩ := flatCut flat
  let W := [false,true,false]++w
  have H : pre (deposition x vs) L=pre (W++[true]) U := by simp only [h,E,W,preAppend]
  have HW : W.length=2*(j+2) := by simp [W,hw]; omega
  by_cases C : vs.length≤j+2
  · exact C
  · exfalso
    have B := congrFun H W.length
    rw [preAppend,show W.length=W.length+0 by omega,preIndex] at B
    change pre (deposition x vs) L W.length=true at B
    rw [HW,depZero x vs L (j+2) (by omega)] at B
    contradiction

/-- The selected tagged input of a genuine flat return must scan
at least five right pairs. This only uses the short cases of the
exact flat-word grammar; tails remain universally quantified. -/
theorem flatAtLeastFive {x : Bool} {L R T U D : Side} {vs : List Bool} {j : Nat}
    (tag : Tagged x L R) (pr : Prefix101 R)
    (hr : R=pre (rightWords vs) (push false D))
    (hl : pre (deposition x vs) L=pre [false,true,false] T)
    (flat : FlatLeave T U j) : 5≤vs.length := by
  obtain ⟨Z,hz⟩ := pr
  have R0 : R 0=true := congrFun hz 0
  have R1 : R 1=false := congrFun hz 1
  have R2 : R 2=true := congrFun hz 2
  have E := flatWordExact.mp flat
  have H : pre (deposition x vs) L=pre [false,true,false] (pre (word j) U) := hl.trans (congrArg (pre [false,true,false]) E)
  have size := consumedBankBound hl flat
  cases vs with
  | nil =>
    rw [hr] at R0
    cases R0
  | cons a vs =>
    have A : a=false := (congrFun hr 1).symm.trans R1
    subst a
    cases vs with
    | nil =>
      rw [hr] at R2
      cases R2
    | cons b vs =>
      cases vs with
      | nil =>
        have r4 : R 4=false := congrFun hr 4
        obtain ⟨rfl,rfl,rfl⟩ := tagForbidsShort tag r4
        cases j with
        | zero =>
          have X := congrFun H 4
          cases X
        | succ j =>
          have X := congrFun H 3
          cases X
      | cons c vs =>
        cases vs with
        | nil =>
          cases j with
          | zero =>
            have X := congrFun H 4
            cases X
          | succ j =>
            have X := congrFun H 3
            cases X
        | cons d vs =>
          cases vs with
          | nil =>
            have J : 2≤j := by simp at size; omega
            obtain ⟨q,rfl⟩ : ∃ q,j=q+2 := ⟨j-2,by omega⟩
            have B : (!b)=false := congrFun H 3
            have b1 : b=true := by cases b <;> first | rfl | contradiction
            subst b
            have r3 : R 3=true := congrFun hr 3
            have T : x=true ∧ L 0=false := by
              rcases tag with ⟨_,_,e⟩|e
              · rw [e] at r3
                cases r3
              · rcases (exitTag e).2 with z|⟨a,b,_⟩
                · change R 3=false at z
                  rw [r3] at z
                  cases z
                · exact ⟨a,b⟩
            obtain ⟨rfl,lz⟩ := T
            cases q with
            | zero =>
              have X := congrFun H 8
              change L 0=true at X
              rw [lz] at X
              cases X
            | succ q =>
              have X := congrFun H 7
              cases X
          | cons e vs => simp

theorem flatConnectorLower {x : Bool} {L R T U D : Side} {vs : List Bool} {j : Nat}
    (tag : Tagged x L R) (pr : Prefix101 R)
    (hr : R=pre (rightWords vs) (push false D))
    (hl : pre (deposition x vs) L=pre [false,true,false] T)
    (flat : FlatLeave T U j) : 3≤j := by
  have H := flatAtLeastFive tag pr hr hl flat
  have K := consumedBankBound hl flat
  omega

theorem flatHeadZeroLower {L R T U D : Side} {vs : List Bool} {j : Nat}
    (tag : Tagged false L R) (pr : Prefix101 R)
    (hr : R=pre (rightWords vs) (push false D))
    (hl : pre (deposition false vs) L=pre [false,true,false] T)
    (flat : FlatLeave T U j) : 4≤j := by
  have K := flatAtLeastFive tag pr hr hl flat
  have Z := consumedBankBound hl flat
  by_cases J : 4≤j
  · exact J
  have j3 : j=3 := by omega
  have l5 : vs.length=5 := by omega
  subst j
  have E := flatWordExact.mp flat
  have H := congrFun (hl.trans (congrArg (pre [false,true,false]) E)) 9
  change pre (deposition false vs) L 9=false at H
  cases vs with
  | nil => simp at l5
  | cons v vs =>
    have len : (deposition v vs).length=8 := by rw [depLen]; simp at l5; omega
    change pre (deposition v vs++[false,true]) L 9=false at H
    rw [preAppend,show 9=(deposition v vs).length+1 by omega,preIndex] at H
    cases H

/-- The selected next fused episode stops, returns rich, or has
four or more newly certified 01 pairs after its leading P, even
before accounting for the inherited right suffix. This removes
all the short flat counterexamples at once. -/
theorem fusedFlatLengthTagged (x : Bool) (L R : Side) (tag : Tagged x L R)
    (fl : FiniteSide L) (fr : FiniteSide R) (pr : Prefix101 R) (hr : Lang R) :
    (∃ n J K, 0<n ∧ zrun n (a x L R)=some (d1 J K)) ∨
    (∃ n c, 0<n ∧ zrun n (a x L R)=some c ∧ ExitShape c ∧
      Lang c.r ∧ FiniteSide c.l ∧ FiniteSide c.r ∧
      (Has11 c.r ∨ ∃ k T, 4≤k ∧ (x=false → 5≤k) ∧ c.r=P (alternating k T))) := by
  obtain ⟨j,fj⟩ := fr
  obtain ⟨n,LL,RR,hs⟩ := finiteRightSweep j x L R fj
  obtain ⟨T,e⟩ := firstDepositOne hs hr pr
  obtain ⟨vs,W,rv,hb,_⟩ := rightSweepBankSpec hs
  have B : R 0=true := by obtain ⟨S,rfl⟩ := pr; rfl
  obtain ⟨lf,_,_⟩ := rightSweepProperties hs fl (Or.inr B)
  have tf : FiniteSide T := by
    have j := finiteSuffix lf
    rw [e] at j
    exact j
  have reach : zrun (n+3) (a x L R)=some (d0 T (P RR)) := by
    rw [zrunAdd,rightSweepSound hs,Option.bind_some,e]
    exact left010 _ _
  obtain ⟨w,rfl⟩ := finitePre tf
  rcases zerosResolve (w.foldl readBit (.start .p)) with yes|no
  · have good : Accepts (.start .p) (pre w zeroSide) := acceptPref (bs:=w) ⟨9,yes⟩
    obtain ⟨k,J,K,hh⟩ := thinHitSound ((scannerExact _ _).mp good) RR
    exact Or.inl ⟨n+3+k,J,K,by omega,by rw [zrunAdd,reach,Option.bind_some]; exact hh⟩
  · have hh : feed (w.length+9) (.start .p) (pre w zeroSide)=.exit :=
      (feedPrefix w (.start .p) zeroSide 9).trans no
    obtain ⟨k,c,hk,j,l,u,rank⟩ := thinExitRanked (exitImpliesLeave _ _ _ hh) (R:=RR)
      (Or.inl (rightBase hs hr))
    have Z : zrun (n+3+k) (a x L R)=some c := by rw [zrunAdd,reach,Option.bind_some]; exact j
    obtain ⟨flc,frc⟩ := finiteRuns fl ⟨_,fj⟩ Z
    refine Or.inr ⟨n+3+k,c,by omega,Z,l,u,flc,frc,?_⟩
    rcases rank with a|⟨_,_,j,f,E⟩
    · exact Or.inl a
    · have h := flatConnectorLower tag pr rv (hb.symm.trans e) f
      refine Or.inr ⟨j+1,RR,by omega,?_,E⟩
      intro hz
      subst x
      have h := flatHeadZeroLower tag pr rv (hb.symm.trans e) f
      omega

/-- The shortest rich right can genuinely halt with left prefix 11.
The old left suffix remains symbolic. Its exclusion from the blank
run additionally needs the parent constraint, not this theorem. -/
theorem shortRichPrepared (L : Side) :
    ∃ J K, zrun 56 (a false (pre [true,true] L) (P (Q (P zeroSide))))=some (d1 J K) := by
  exact ⟨_,_,rfl⟩

#print axioms shortRichPrepared
#print axioms flatAtLeastFive
#print axioms flatConnectorLower
#print axioms flatHeadZeroLower
#print axioms fusedFlatLengthTagged
end BB6.F368.FlatLower
