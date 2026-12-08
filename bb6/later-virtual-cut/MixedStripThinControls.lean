import MixedD2StripMarkLink
import StripThroughThin
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452StripRightLength (a b p : Nat) (W : List Nat) :
    (h452NormalizeStripResult a b W [2*p+1,9]).2.2.1.length=W.length+2 := by
  rw [h452StripRightIsO2]
  have F := (dTwoPostPeelRepeatClock a ((b::W).take W.length) [2*p+1,9] (by simp)).1
  simpa only [List.length_take,List.length_cons,List.length_nil,
    Nat.min_eq_left (show W.length≤W.length+1 by omega),Nat.add_comm] using F

theorem h452StripFinalControls (a b x y : Nat) (W R : List Nat) :
    (h452NormalizeStripResult a b (W++[x,y]) R).1=x ∧
    (h452NormalizeStripResult a b (W++[x,y]) R).2.1=y := by
  induction W generalizing a b R with
  | nil => simp [h452NormalizeStripResult]
  | cons c W ih =>
    let S := (2*a+3)::clockSweep 6 R
    have H := ih b c S
    cases E : h452NormalizeStripResult b c (W++[x,y]) S with
    | mk x' T =>
      rcases T with ⟨y',V,t⟩
      rw [E] at H
      simpa only [List.cons_append,h452NormalizeStripResult,
        show (2*a+3)::clockSweep 6 R=S by rfl,E] using H

theorem h452StripTerminalGuard (a b p : Nat) (W : List Nat)
    (L : W.length=366)
    (H0 : 2≤W[364]'(by omega)) (H1 : 2≤W[365]'(by omega)) :
    2≤(h452NormalizeStripResult a b W [2*p+1,9]).1 ∧
    2≤(h452NormalizeStripResult a b W [2*p+1,9]).2.1 := by
  let V := W.take 364
  have K : V.length=364 := by simp [V,L]
  have W0 : W=V++[W[364]'(by omega),W[365]'(by omega)] := by
    have D := List.take_append_drop 364 W
    cases E : W.drop 364 with
    | nil =>
      have Y := congrArg List.length E
      simp [L] at Y
    | cons h R =>
      cases E' : R with
      | nil =>
        have Y := congrArg List.length E
        simp [E',L] at Y
      | cons h' R =>
        have Y := congrArg List.length E
        simp only [List.length_drop,L,List.length_cons,E'] at Y
        have F : R=[] := by apply List.length_eq_zero_iff.mp; omega
        have G : h=W[364]'(by omega) := by
          have Y := congrArg (fun U : List Nat => U[0]?) E
          simpa only [List.getElem?_drop,Nat.add_zero,
            List.getElem?_eq_getElem (by omega : 364<W.length),List.getElem?_cons_zero,
            Option.some.injEq] using Y.symm
        have G' : h'=W[365]'(by omega) := by
          have Y := congrArg (fun U : List Nat => U[1]?) E
          simpa only [List.getElem?_drop,show 364+1=365 by decide,
            List.getElem?_eq_getElem (by omega : 365<W.length),List.getElem?_cons_succ,List.getElem?_cons_zero,
            Option.some.injEq,E'] using Y.symm
        simpa only [V,E,E',F,G,G'] using D.symm
  have P := h452StripFinalControls a b (W[364]'(by omega)) (W[365]'(by omega)) V [2*p+1,9]
  rw [←W0] at P
  rw [P.1,P.2]
  exact ⟨H0,H1⟩

private theorem eqOfReadAt {R : List Nat} {i j : Nat} (E : i=j) (I : i<R.length) (J : j<R.length) :
    R[i]'I=R[j]'J := by subst j; rfl

private theorem h452ReadConsPos (b : Nat) (W : List Nat) (i : Nat)
    (I : i<(b::W).length) (P : 0<i) :
    (b::W)[i]'I=W[i-1]'(by simp only [List.length_cons] at I; omega) := by
  cases i with
  | zero => omega
  | succ i => rfl

theorem h452StripRightFirstFour (a b p : Nat) (W : List Nat) (L : W.length=366)
    (D : ∀ i (I : i<W.length), 360≤i → i≤363 → 500≤W[i])
    (Pay : ClockBudget 2 (h452NormalizeStripResult a b W [2*p+1,9]).2.2.1) :
    ∃ (q r s u : Nat) (R : List Nat),
      (h452NormalizeStripResult a b W [2*p+1,9]).2.2.1=
        (2*q+9)::(2*r+15)::(2*s+39)::(2*u+135)::R ∧ R.length=364 := by
  let X := (h452NormalizeStripResult a b W [2*p+1,9]).2.2.1
  have LX : X.length=368 := by rw [h452StripRightLength,L]
  have Low (k : Nat) (I : k<4) : 135≤X[k]'(by omega) := by
    let i := 364-k
    have IC : i+1<W.length := by dsimp [i]; omega
    obtain ⟨Y,E,J,At⟩ := h452StripRailAt a b p W i IC
    have K : W.length-2-i=k := by dsimp [i]; omega
    have P := postPeelO2ReserveClosed k
    have E' : Y=X := E
    subst Y
    change X[W.length-2-i]'J=2*(b::W)[i]'(by simp only [List.length_cons]; omega)+3-
      postPeelO2Reserve (W.length-2-i) at At
    have V := h452ReadConsPos b W i (by simp only [List.length_cons]; omega) (by dsimp [i]; omega)
    have B := D (i-1) (by omega) (by dsimp [i]; omega) (by dsimp [i]; omega)
    rw [eqOfReadAt K _ (by omega),K,V] at At
    have N : (4:Nat)^k≤4^3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have Odd (k : Nat) (I : k<X.length) : X[k]%2=1 :=
    h452BudgetAllOdd 2 X Pay _ (List.getElem_mem I)
  cases E0 : X with
  | nil => simp [E0] at LX
  | cons q Q =>
    cases E1 : Q with
    | nil => simp [E0,E1] at LX
    | cons r R =>
      cases E2 : R with
      | nil => simp [E0,E1,E2] at LX
      | cons s S =>
        cases E3 : S with
        | nil => simp [E0,E1,E2,E3] at LX
        | cons u U =>
          have Ql := Low 0 (by decide)
          have Rl := Low 1 (by decide)
          have Sl := Low 2 (by decide)
          have Ul := Low 3 (by decide)
          have Qo := Odd 0 (by omega)
          have Ro := Odd 1 (by omega)
          have So := Odd 2 (by omega)
          have Uo := Odd 3 (by omega)
          simp only [E0,E1,E2,E3,List.getElem_cons_succ,List.getElem_cons_zero]
            at Ql Rl Sl Ul Qo Ro So Uo
          have QU : q=2*((q-9)/2)+9 := by omega
          have RU : r=2*((r-15)/2)+15 := by omega
          have SU : s=2*((s-39)/2)+39 := by omega
          have UU : u=2*((u-135)/2)+135 := by omega
          refine ⟨(q-9)/2,(r-15)/2,(s-39)/2,(u-135)/2,U,?_,?_⟩
          · change X=_
            rw [E0,E1,E2,E3,←QU,←RU,←SU,←UU]
          · simp only [E0,E1,E2,E3,List.length_cons] at LX
            omega

#print axioms h452StripTerminalGuard
#print axioms h452StripRightFirstFour
end BB6.H452
