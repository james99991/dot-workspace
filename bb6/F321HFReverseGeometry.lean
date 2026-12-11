import F321HFReverseLedger

set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace BB6.F321

theorem hfReverseSplit {as bs : List HFBlock} {s t : Nat × Nat}
    (R : HFReverseRun (as++bs) t s) :
    ∃ mid, HFReverseRun as t mid ∧ HFReverseRun bs mid s := by
  induction as generalizing t with
  | nil => exact ⟨t,.nil _,R⟩
  | cons a as ih =>
    cases R with
    | cons E rest =>
      obtain ⟨mid,L,N⟩ := ih rest
      exact ⟨mid,.cons E L,N⟩

theorem appendHFReverseRun {as bs : List HFBlock} {s u t : Nat × Nat}
    (a : HFReverseRun as t u) (b : HFReverseRun bs u s) :
    HFReverseRun (as++bs) t s := by
  induction a with
  | nil => exact b
  | cons E R ih => exact .cons E (ih b)

theorem hfReverseSingle {b : HFBlock} {s t : Nat × Nat}
    (R : HFReverseRun [b] t s) : HFBlockReal b s t := by
  cases R with
  | cons E rest => cases rest; exact E

theorem hfReverseSumLe {w : List HFBlock} {s t : Nat × Nat}
    (R : HFReverseRun w t s) : hfSum s≤hfSum t := by
  have E := (hfReverseFoldSound R).1
  omega

private theorem localFarMassEquation {m S D E T sigma : Nat}
    (mass : S+sigma=T)
    (fEq : 4^m*D+6*m*4^m=E+(4^m-1)*(S+6*m)) :
    4^m*(D+sigma)+6*m=E+(4^m-1)*T+sigma := by
  let f := 4^m
  have fm : f-1+1=f := Nat.sub_add_cancel (Nat.pow_pos (by decide))
  change f*D+6*m*f=E+(f-1)*(S+6*m) at fEq
  change f*(D+sigma)+6*m=E+(f-1)*T+sigma
  grind

/-- A leading Far block yields a lower bound on its starting second
counter given the total intervening mass increment. Later blocks
may be arbitrary guarded High/Far words. -/
theorem hfLeadingFarLower {m : Nat} {tail : List HFBlock} {s t : Nat × Nat}
    (R : HFReverseRun (tail++[.far m]) t s) :
    (4^m-1)*hfSum t ≤
      4^m*(hfD s+(hfReverseFold (tail++[.far m])).sigma) := by
  let sigma := (hfReverseFold (tail++[.far m])).sigma
  have Mass : hfSum s+sigma=hfSum t := (hfReverseFoldSound R).1
  obtain ⟨u,T,F⟩ := hfReverseSplit R
  obtain ⟨SM,D⟩ := hfFarBlockEdges (hfReverseSingle F)
  have U := hfReverseSumLe T
  have mCost : 6*m≤sigma := by omega
  rw [←SM] at D
  have E := localFarMassEquation Mass D
  change (4^m-1)*hfSum t≤4^m*(hfD s+sigma)
  omega

/-- Coarsen the lower ratio f−1 over f to q−1 over q for q≤f. -/
theorem hfLowerFraction {f q D T : Nat}
    (fp : 1≤f) (qp : 1≤q) (qf : q≤f)
    (lower : (f-1)*T≤f*D) :
    (q-1)*T≤q*D := by
  have M := Nat.mul_le_mul_left q lower
  have N := Nat.mul_le_mul_right T qf
  have R : f*((q-1)*T)≤q*((f-1)*T) := by
    have qE := Nat.sub_add_cancel qp
    have fE := Nat.sub_add_cancel fp
    have factor (a : Nat) (aE : a-1+1=a) : (a-1)*T+T=a*T := by
      calc
        _ = (a-1)*T+1*T := by rw [Nat.one_mul]
        _ = _ := by rw [←Nat.add_mul,aE]
    have A : f*((q-1)*T)+f*T=f*(q*T) := by rw [←Nat.mul_add,factor q qE]
    have B : q*((f-1)*T)+q*T=q*(f*T) := by rw [←Nat.mul_add,factor f fE]
    have C : f*(q*T)=q*(f*T) := by ac_rfl
    omega
  have Q : q*(f*D)=f*(q*D) := by ac_rfl
  rw [Q] at M
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans R M) fp

/-- If the first Far block is followed by a High block of length k,
the exact upper fraction depends on k and not on the rest of the run. -/
theorem hfLeadingFarGapUpper {m k : Nat} {tail : List HFBlock} {s t : Nat × Nat}
    (R : HFReverseRun (tail++[.high k,.far m]) t s) :
    4^m*2^k*hfD s ≤ ((4^m-1)*2^k+1)*hfSum t := by
  obtain ⟨u,Rt,E⟩ := hfReverseSplit R
  have E' : HFReverseRun ([.high k]++[.far m]) u s := E
  obtain ⟨v,H,F⟩ := hfReverseSplit E'
  obtain ⟨_,D⟩ := hfHighBlockEdges (hfReverseSingle H)
  obtain ⟨_,Q⟩ := hfFarBlockEdges (hfReverseSingle F)
  have A := hfReverseSumLe Rt
  have B := hfReverseSumLe H
  have U : hfD u≤hfSum t := by unfold hfD hfSum at *; omega
  have V : hfSum v≤hfSum t := Nat.le_trans B A
  have X := congrArg (fun x : Nat => 2^k*x) Q
  change 2^k*(4^m*hfD s+6*m*4^m)=2^k*(hfD v+(4^m-1)*hfSum v) at X
  rw [Nat.mul_add,Nat.mul_add,←D] at X
  have L := Nat.mul_le_mul_left ((4^m-1)*2^k) V
  have J : ((4^m-1)*2^k+1)*hfSum t=(4^m-1)*2^k*hfSum t+hfSum t := by
    rw [Nat.add_mul,Nat.one_mul]
  have C : 2^k*((4^m-1)*hfSum v)=(4^m-1)*2^k*hfSum v := by ac_rfl
  have S : 2^k*(4^m*hfD s)=4^m*2^k*hfD s := by ac_rfl
  rw [C,S] at X
  rw [J]
  omega

/-- If a nonempty second Far group follows a first group of size m
and a High gap k, the lower ratio gains a term 3/(4·4^m·2^k). -/
theorem hfLeadingTwoGroupsLower {m n k : Nat} {tail : List HFBlock} {s t : Nat × Nat}
    (np : 1≤n)
    (R : HFReverseRun (tail++[.far n,.high k,.far m]) t s) :
    4*4^m*2^k*(hfD s+(hfReverseFold (tail++[.far n,.high k,.far m])).sigma) ≥
      (4*(4^m-1)*2^k+3)*hfSum t := by
  obtain ⟨u,Rt,E⟩ := hfReverseSplit R
  have E' : HFReverseRun ([.far n]++[.high k,.far m]) u s := E
  obtain ⟨v,F2,R2⟩ := hfReverseSplit E'
  have R3 : HFReverseRun ([.high k]++[.far m]) v s := R2
  obtain ⟨z,H,F1⟩ := hfReverseSplit R3
  have RV := appendHFReverseRun Rt F2
  let sigma := (hfReverseFold (tail++[.far n,.high k,.far m])).sigma
  let tau := (hfReverseFold (tail++[.far n])).sigma
  let f : Nat := 4^m
  let q : Nat := 2^k
  have M : hfSum s+sigma=hfSum t := (hfReverseFoldSound R).1
  have N : hfSum v+tau=hfSum t := (hfReverseFoldSound RV).1
  have L0 := hfLeadingFarLower RV
  have power : 4≤4^n := Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) np
  have L : 3*hfSum t≤4*(hfD v+tau) :=
    hfLowerFraction (Nat.pow_pos (by decide)) (by decide) power L0
  obtain ⟨SM,F⟩ := hfFarBlockEdges (hfReverseSingle F1)
  obtain ⟨HM,H2⟩ := hfHighBlockEdges (hfReverseSingle H)
  rw [←SM] at F
  have K : f*(hfD s+sigma)+6*m=hfD z+(f-1)*hfSum t+sigma :=
    localFarMassEquation M F
  have Q : tau+6*m≤sigma := by omega
  have QP : tau≤q*(sigma-6*m) := by
    have A := Nat.mul_le_mul_right (sigma-6*m) (show 1≤q from Nat.pow_pos (by decide))
    rw [Nat.one_mul] at A
    omega
  have B := congrArg (fun x : Nat => (4*q)*x) K
  change (4*q)*(f*(hfD s+sigma)+6*m)=(4*q)*(hfD z+(f-1)*hfSum t+sigma) at B
  have C : (4*q)*hfD z=4*hfD v := by rw [Nat.mul_assoc,←H2]
  have E0 : 6*m≤sigma := by omega
  have E1 : sigma-6*m+6*m=sigma := Nat.sub_add_cancel E0
  change (4*(f-1)*q+3)*hfSum t≤4*f*q*(hfD s+sigma)
  have L1 : 4*f*q*(hfD s+sigma)+(4*q)*(6*m)=(4*q)*(f*(hfD s+sigma)+6*m) := by
    rw [Nat.mul_add (4*q) (f*(hfD s+sigma)) (6*m)]
    ac_rfl
  have R0 : (4*q)*sigma=(4*q)*(sigma-6*m)+(4*q)*(6*m) := by
    calc
      _ = (4*q)*((sigma-6*m)+6*m) := congrArg (fun x : Nat => (4*q)*x) E1.symm
      _ = _ := Nat.mul_add _ _ _
  have R1 : (4*hfD v+4*(f-1)*q*hfSum t+4*(q*(sigma-6*m)))+(4*q)*(6*m)=
      (4*q)*(hfD z+(f-1)*hfSum t+sigma) := by
    rw [Nat.mul_add (4*q) (hfD z+(f-1)*hfSum t) sigma,
      Nat.mul_add (4*q) (hfD z),C,R0]
    ac_rfl
  have Eq : 4*f*q*(hfD s+sigma)=4*hfD v+4*(f-1)*q*hfSum t+4*(q*(sigma-6*m)) :=
    Nat.add_right_cancel (L1.trans (B.trans R1.symm))
  have U := Nat.mul_le_mul_left 4 QP
  rw [Nat.add_mul]
  rw [Nat.mul_add] at L
  clear R Rt E E' F2 R2 H F1 RV R3 M N L0 power SM F HM H2 K B C L1 R1 R0
  omega

theorem hfLeadingSingleFarTwoGapLower {m k : Nat} {tail : List HFBlock} {s t : Nat × Nat}
    (mp : 1≤m)
    (R : HFReverseRun (tail++[.far m,.high k,.far 1]) t s) :
    16*2^k*(hfD s+(hfReverseFold (tail++[.far m,.high k,.far 1])).sigma) ≥
      (12*2^k+3)*hfSum t := by
  have E := hfLeadingTwoGroupsLower (m:=1) (n:=m) (k:=k) mp R
  simpa only [Nat.pow_one,show (4:Nat)*4=16 by decide,show (4:Nat)-1=3 by decide,
    show (4:Nat)*3=12 by decide] using E

#print axioms hfLeadingFarLower
#print axioms hfLeadingFarGapUpper
#print axioms hfLeadingSingleFarTwoGapLower
end BB6.F321
