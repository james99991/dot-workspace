import ThinD2Protected
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem eqOfReadAt {R : List Nat} {i j : Nat} (E : i=j) (I : i<R.length) (J : j<R.length) :
    R[i]'I=R[j]'J := by subst j; rfl

private theorem h452LeadCons (b : Nat) (W : List Nat) (i : Nat)
    (I : i<(b::W).length) (P : 0<i) :
    (b::W)[i]'I=W[i-1]'(by simp only [List.length_cons] at I; omega) := by
  cases i with
  | zero => omega
  | succ i => rfl

theorem h452StripLeadRightAffine (a b p : Nat) (U V : List Nat)
    (LU : 366≤U.length) (LV : V.length=368)
    (E : (h452NormalizeStripResult a b ((U.take 366).map (fun v => v-1)) [2*p+1,9]).2.2.1=V)
    (k : Nat) (I : k<16) (P : 1≤U[363-k]'(by omega)) :
    V[k]'(by omega)=2*U[363-k]'(by omega)+3-2*4^k := by
  let W := (U.take 366).map (fun v => v-1)
  have LW : W.length=366 := by simp [W,Nat.min_eq_left LU]
  let i := 364-k
  have B : i+1<W.length := by dsimp [i]; omega
  obtain ⟨R0,RE,J,H⟩ := h452StripRailAt a b p W i B
  have ER : R0=V := RE.trans E
  have HV : V[W.length-2-i]'(by omega)=2*(b::W)[i]'(by simp only [List.length_cons]; omega)+3-
      postPeelO2Reserve (W.length-2-i) := by
    simpa only [ER] using H
  have J0 : W.length-2-i=k := by dsimp [i]; omega
  have J1 := h452LeadCons b W i (by simp only [List.length_cons]; omega) (by dsimp [i]; omega)
  simp only [J0,J1] at HV
  have J2 : i-1=363-k := by dsimp [i]; omega
  simp only [J2,W,List.getElem_map,List.getElem_take] at HV
  have Q := postPeelO2ReserveClosed k
  omega

theorem h452ThinLeadRightPayment
    (a b p q r s u : Nat) (U R : List Nat)
    (LU : 366≤U.length) (LR : R.length=364)
    (E : (h452NormalizeStripResult a b ((U.take 366).map (fun v => v-1)) [2*p+1,9]).2.2.1=
      (2*q+9)::(2*r+15)::(2*s+39)::(2*u+135)::R)
    (Leads : ∀ (i : Nat) (I : i<U.length), 348≤i → i≤363 → 4294967296≤U[i]) :
    2147483645≤q ∧ 2147483645≤r ∧
    ∀ (i : Nat) (I : i<((2*s+7)::(2*u+7)::clockSweep 512 R).length),
      i<14 → 4294967295≤((2*s+7)::(2*u+7)::clockSweep 512 R)[i]'I := by
  let V := (2*q+9)::(2*r+15)::(2*s+39)::(2*u+135)::R
  have LV : V.length=368 := by simp [V,LR]
  have Eq (k : Nat) (I : k<16) : V[k]'(by omega)≥8589934595-2*4^k := by
    have H := Leads (363-k) (by omega) (by omega) (by omega)
    rw [h452StripLeadRightAffine a b p U V LU LV E k I (by omega)]
    omega
  have Q := Eq 0 (by decide)
  have C := Eq 1 (by decide)
  change 8589934595-2≤2*q+9 at Q
  change 8589934595-8≤2*r+15 at C
  refine ⟨by omega,by omega,?_⟩
  intro i I M
  cases i with
  | zero =>
    have H := Eq 2 (by decide)
    change 8589934595-32≤2*s+39 at H
    change 4294967295≤2*s+7
    omega
  | succ i =>
    cases i with
    | zero =>
      have H := Eq 3 (by decide)
      change 8589934595-128≤2*u+135 at H
      change 4294967295≤2*u+7
      omega
    | succ i =>
      have H := Eq (i+4) (by omega)
      change 8589934595-2*4^(i+4)≤R[i]'(by omega) at H
      simp only [List.getElem_cons_succ]
      rw [h452ClockSweepNonlastAt 512 R i (by omega)]
      have A : (2:Nat)*4^(i+4)=512*4^i := by
        rw [Nat.pow_add,Nat.mul_comm (4^i),←Nat.mul_assoc]
      have N : (4:Nat)^i≤4^11 := Nat.pow_le_pow_right (by decide) (by omega)
      have K : (512:Nat)*4^11=2147483648 := by decide
      rw [A] at H
      omega

theorem h452StripTerminalGuardAt (a b p k : Nat) (W : List Nat)
    (L : W.length=366)
    (H0 : k≤W[364]'(by omega)) (H1 : k≤W[365]'(by omega)) :
    k≤(h452NormalizeStripResult a b W [2*p+1,9]).1 ∧
    k≤(h452NormalizeStripResult a b W [2*p+1,9]).2.1 := by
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

#print axioms h452StripTerminalGuardAt
#print axioms h452StripLeadRightAffine
#print axioms h452ThinLeadRightPayment
end BB6.H452
