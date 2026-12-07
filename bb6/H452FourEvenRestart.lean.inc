/-- Exact ordinary restart with an arbitrary finite vector of half
widths, not necessarily a single geometric block. -/
theorem bRestartClosedExact {n : Nat} (a p q : Nat) (xs : List Nat)
    (I : peelInsertBudget p q xs)
    (B : ClockBudget (peelNeed (xs.length+1)) [2*a+1,9])
    (h : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
        peelLeft ((.Z,1)::passBase) xs,[(.O,0)]⟩) :
    MacroAt (n+(4608*arcPow xs+6*xs.length+78))
      ⟨.mBR,passWidthStack
        ((clockSweep (64*arcPow xs-2) [2*a+1,9]).reverse ++ sealedDebit (p::q::xs))
        passBase,[(.O,0)]⟩ := by
  obtain ⟨h0,_⟩ := bRestartPeel a p (q+1) (peelLeft ((.Z,1)::passBase) xs)
    (by simpa [Nat.mul_add,Nat.add_assoc] using h)
  have h1 := shortFrameSettles p q (2*a+1) xs [9] I B
    (by simpa [peelFrame,passBase,corePack,Nat.mul_add,Nat.add_assoc] using h0)
  have K : n+188+(288*4^(1+xs.length+1)-36*4^1+6*xs.length+7+27)
      = n+(4608*arcPow xs+6*xs.length+78) := by
    rw [show 1+xs.length+1=xs.length+2 by omega,Nat.pow_add,arcPow]
    change n+188+(288*(4^xs.length*16)-144+6*xs.length+7+27)=_
    have e : 288*(4^xs.length*16)=4608*4^xs.length := by
      rw [Nat.mul_comm (4^xs.length),←Nat.mul_assoc]
    rw [e]
    have hP : 1≤4^xs.length := Nat.one_le_pow _ _ (by decide)
    omega
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero] at h1
  rwa [K] at h1

theorem peelLeft_widthsArgs (S : List Nat) (T : List (TokL × Nat)) :
    peelLeft ((.Z,1)::T) S=(.Z,1)::passWidthStack (S.map (fun v => 2*v+3)) T := by
  induction S with
  | nil => rfl
  | cons s S ih => simp [peelLeft,passWidthStack,ih]

theorem sealedDebit_cons2 (p q : Nat) {R : List Nat} (h : R ≠ []) :
    sealedDebit (p::q::R)=(2*p+3-16*4^R.length)::(2*q+3-16*4^(R.length-1))::sealedDebit R := by
  rw [sealedDebit_cons_of_nonempty p (by simp)]
  change (2*p+3-16*4^R.length)::sealedDebit (q::R)=_
  rw [sealedDebit_cons_of_nonempty q h]

#print axioms bRestartClosedExact
theorem geoWidths_append (a : Nat) (A B : List Nat) :
    geoWidths a (A++B)=geoWidths (a*4^B.length) A++geoWidths a B := by
  induction A with
  | nil => rfl
  | cons x A IH =>
    simp [geoWidths,IH,Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

/-- Every reversed geometric word sees its exact depth-weighted
debit before the remaining nonempty suffix is processed. -/
theorem clockSweep_reverseGeo (a j : Nat) (S T : List Nat)
    (hj : j≤a) (ht : T≠[]) :
    clockSweep j ((geoWidths a S).reverse++T)=
      (geoWidths (a-j) S).reverse++clockSweep (j*4^S.length) T := by
  induction S generalizing T with
  | nil => simp [geoWidths]
  | cons x S IH =>
    have hp : (a-j)*4^S.length=a*4^S.length-j*4^S.length := Nat.sub_mul ..
    have lo := Nat.mul_le_mul_right (4^S.length) hj
    simp only [geoWidths,List.reverse_cons,List.append_assoc,List.length_cons]
    rw [IH _ (by simp)]
    have L : (a*4^S.length+2*x+1)-(j*4^S.length)=(a-j)*4^S.length+2*x+1 := by rw [hp]; omega
    have H : clockSweep (j*4^S.length) ((a*4^S.length+2*x+1)::T)=
        ((a-j)*4^S.length+2*x+1)::clockSweep (j*4^(S.length+1)) T := by
      cases T with
      | nil => contradiction
      | cons t T =>
        simp only [clockSweep,L,Nat.pow_succ]
        rw [show 4*(j*4^S.length)=j*(4^S.length*4) by
          rw [←Nat.mul_assoc,Nat.mul_comm 4 j,Nat.mul_assoc,Nat.mul_comm 4 (4^S.length)]]
    simpa only [List.cons_append,List.nil_append] using congrArg ((geoWidths (a-j) S).reverse++·) H

theorem clockBudget_reverseGeo (a j : Nat) (S T : List Nat)
    (he : a%2=0) (hj : j≤a) (ht : T≠[])
    (B : ClockBudget (j*4^S.length) T) :
    ClockBudget j ((geoWidths a S).reverse++T) := by
  induction S generalizing T with
  | nil => simpa [geoWidths] using B
  | cons x S IH =>
    simp only [geoWidths,List.reverse_cons,List.append_assoc,List.length_cons] at B ⊢
    apply IH _ (by simp)
    cases T with
    | nil => contradiction
    | cons t T =>
      change (a*4^S.length+2*x+1)%2=1 ∧ j*4^S.length < a*4^S.length+2*x+1 ∧
        ClockBudget (4*(j*4^S.length)) (t::T)
      refine ⟨by simp [Nat.add_mod,Nat.mul_mod,he],?_,?_⟩
      · have L := Nat.mul_le_mul_right (4^S.length) hj
        omega
      · rwa [show 4*(j*4^S.length)=j*4^(S.length+1) by
          rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm 4 j,Nat.mul_assoc,Nat.mul_comm 4 (4^S.length)]]

#print axioms clockSweep_reverseGeo
#print axioms clockBudget_reverseGeo
