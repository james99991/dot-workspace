import ShallowD2Core
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000
theorem dTwoMarkedLiteral0 (u0 : Nat) (T : List (TokL × Nat)) (Q : List (TokR × Nat)) :
    stepMacro ⟨.mFL,(.O,0)::(.W,2*u0+3)::T,(.Z,0)::Q⟩ = some ⟨.mBR,(.O,2)::(.W,2*u0+2)::T,(.O,0)::(.Z,0)::Q⟩ := by core_step
#print axioms dTwoMarkedLiteral0
theorem dTwoMarkedLiteral1 (u0 u1 : Nat) (T : List (TokL × Nat)) (Q : List (TokR × Nat)) :
    stepMacro ⟨.mEL,(.O,0)::(.W,2*u0+4)::T,(.W,2*u1+3)::Q⟩ = some ⟨.mEL,T,(.W,2*u0+4)::(.Z,0)::(.W,2*u1+3)::Q⟩ := by core_step
#print axioms dTwoMarkedLiteral1
theorem dTwoMarkedLiteral2 (u0 : Nat) (T : List (TokL × Nat)) (Q : List (TokR × Nat)) :
    stepMacro ⟨.mAR,(.O,0)::(.W,0)::T,(.W,2*u0+4)::(.Z,0)::Q⟩ = some ⟨.mBR,(.W,2*u0+5)::T,(.O,0)::(.Z,0)::Q⟩  := by
  have P : ((2*u0+4)%2==0)=true := by simp [Nat.add_mod,Nat.mul_mod]
  have E : 2*((2*u0+4)/2)=(2*u0+3)+1 := by omega
  simp [stepMacro,P,E,pushOL,pushWL,pushZ1L,pushOR,Nat.add_assoc] <;> omega
#print axioms dTwoMarkedLiteral2
theorem dTwoMarkedLiteral3 (u0 : Nat) (T : List (TokL × Nat)) (Q : List (TokR × Nat)) :
    stepMacro ⟨.mCL,(.W,2*u0+3)::T,Q⟩ = some ⟨.mAR,(.O,2)::(.W,2*u0+2)::T,Q⟩ := by core_step
#print axioms dTwoMarkedLiteral3
theorem dTwoMarkedLiteral4 (u0 : Nat) (T : List (TokL × Nat)) (Q : List (TokR × Nat)) :
    stepMacro ⟨.mFL,(.O,2)::(.W,2*u0+4)::T,(.Z,0)::Q⟩ = some ⟨.mBR,(.O,2)::(.W,2*u0+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::Q⟩ := by core_step
#print axioms dTwoMarkedLiteral4
theorem dTwoMarkedLiteral5 (u0 : Nat) (T : List (TokL × Nat)) (Q : List (TokR × Nat)) :
    stepMacro ⟨.mEL,(.W,2*u0+4)::T,(.W,0)::Q⟩ = some ⟨.mEL,T,(.W,2*u0+5)::Q⟩ := by core_step
#print axioms dTwoMarkedLiteral5
theorem dTwoMarkedLiteral6 (u0 : Nat) (T : List (TokL × Nat)) (Q : List (TokR × Nat)) :
    stepMacro ⟨.mAR,(.O,0)::(.Z,0)::T,(.W,2*u0+3)::Q⟩ = some ⟨.mAR,(.O,0)::(.W,2*u0+3)::(.Z,0)::T,Q⟩  := by
  have P : ((2*u0+3)%2==0)=false := by simp [Nat.add_mod,Nat.mul_mod]
  have E : 2*((2*u0+3)/2)+1=(2*u0+2)+1 := by omega
  simp [stepMacro,P,E,pushOL,pushWL,pushZ1L]
#print axioms dTwoMarkedLiteral6
theorem dTwoMarkedLiteral7 (u0 : Nat) (T : List (TokL × Nat)) (Q : List (TokR × Nat)) :
    stepMacro ⟨.mEL,(.W,2*u0+3)::T,(.W,0)::Q⟩ = some ⟨.mEL,T,(.W,2*u0+4)::Q⟩ := by core_step
#print axioms dTwoMarkedLiteral7
theorem dTwoMarkedLiteral8 (u0 : Nat) (T : List (TokL × Nat)) (Q : List (TokR × Nat)) :
    stepMacro ⟨.mBR,T,(.W,2*u0+4)::Q⟩ = some ⟨.mCL,T,(.O,2)::(.W,2*u0+3)::Q⟩ := by core_step
#print axioms dTwoMarkedLiteral8
theorem dTwoMarkedLiteral9 (u0 u1 : Nat) (T : List (TokL × Nat)) (Q : List (TokR × Nat)) :
    stepMacro ⟨.mBR,(.W,2*u0+3)::T,(.O,2)::(.W,2*u1+3)::Q⟩ = some ⟨.mFL,(.O,0)::(.Z,2)::(.W,2*u0+3)::T,(.Z,0)::(.O,0)::(.W,2*u1+2)::Q⟩ := by core_step
#print axioms dTwoMarkedLiteral9
theorem dTwoMarkedLiteral10 (u0 : Nat) (T : List (TokL × Nat)) (Q : List (TokR × Nat)) :
    stepMacro ⟨.mAR,(.O,0)::(.W,0)::T,(.W,2*u0+4)::(.O,1)::Q⟩ = some ⟨.mBR,(.W,2*u0+5)::T,(.O,2)::Q⟩  := by
  have P : ((2*u0+4)%2==0)=true := by simp [Nat.add_mod,Nat.mul_mod]
  have E : 2*((2*u0+4)/2)=(2*u0+3)+1 := by omega
  simp [stepMacro,P,E,pushOL,pushWL,pushZ1L,pushOR,Nat.add_assoc] <;> omega
#print axioms dTwoMarkedLiteral10
theorem dTwoMarkedLiteral11 (u0 : Nat) (T : List (TokL × Nat)) (Q : List (TokR × Nat)) :
    stepMacro ⟨.mAR,(.O,0)::(.W,0)::T,(.W,2*u0+3)::Q⟩ = some ⟨.mAR,(.O,0)::(.W,2*u0+4)::T,Q⟩ := by core_step
#print axioms dTwoMarkedLiteral11
theorem dTwoMarkedLiteral12 (u0 : Nat) (T : List (TokL × Nat)) (Q : List (TokR × Nat)) :
    stepMacro ⟨.mFL,(.O,0)::(.W,2*u0+4)::T,(.Z,0)::Q⟩ = some ⟨.mBR,(.O,2)::(.W,2*u0+3)::T,(.O,0)::(.Z,0)::Q⟩ := by core_step
#print axioms dTwoMarkedLiteral12
theorem dTwoMarkedLiteral13 (u0 : Nat) (T : List (TokL × Nat)) (Q : List (TokR × Nat)) :
    stepMacro ⟨.mCL,(.W,2*u0+4)::T,Q⟩ = some ⟨.mAR,(.O,2)::(.W,2*u0+3)::T,Q⟩ := by core_step
#print axioms dTwoMarkedLiteral13
theorem dTwoMarkedLiteral14 (u0 : Nat) (T : List (TokL × Nat)) (Q : List (TokR × Nat)) :
    stepMacro ⟨.mFL,(.O,2)::(.W,2*u0+3)::T,(.Z,0)::Q⟩ = some ⟨.mBR,(.O,2)::(.W,2*u0+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::Q⟩ := by core_step
#print axioms dTwoMarkedLiteral14
theorem dTwoMarkedLiteral15 (u0 : Nat) (T : List (TokL × Nat)) (Q : List (TokR × Nat)) :
    stepMacro ⟨.mBR,(.O,1)::(.W,2*u0+4)::T,(.O,0)::(.Z,1)::Q⟩ = some ⟨.mBR,(.O,1)::(.W,2*u0+5)::T,Q⟩ := by core_step
#print axioms dTwoMarkedLiteral15
section
/-- At each ordinary non-head depth the measured late-buried
schedule uses twelve short and fifteen tall debits. -/
def dTwoMarkedInteriorBill : Nat → Nat
  | 0 => 0
  | n+1 => dTwoMarkedInteriorBill n + 84*4^(n+1)

theorem dTwoMarkedInteriorBillClosed (n : Nat) :
    dTwoMarkedInteriorBill n+112=112*4^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dTwoMarkedInteriorBill,Nat.pow_succ]
    omega

/-- The deepest active rail sees seventeen additional tall
debits. Adding the small net head/connector bill (112) closes
the entire measured histogram to 45 units at the cut scale. -/
theorem dTwoMarkedHistogramBill (n : Nat) :
    dTwoMarkedInteriorBill n+152*4^(n+1)+112=45*4^(n+2) := by
  have E := dTwoMarkedInteriorBillClosed n
  rw [Nat.pow_succ 4 (n+1),Nat.pow_succ 4 n]
  omega

/-- An order-independent reserve envelope for this histogram:
up to 178 positive small debits and four guard units fit without
checking where the small credits occur. This is arithmetic, not
a proof of the schedule or frequency of those debits. -/
theorem dTwoMarkedHistogramEnvelope (j w major minor : Nat)
    (E : 3*w+76250530=136*4^(j+14))
    (M : major≤dTwoMarkedInteriorBill (j+12)+152*4^(j+13))
    (S : minor≤178) : major+minor+4≤w := by
  have B := dTwoMarkedHistogramBill (j+12)
  have K : 76250740≤4^(j+14) := Nat.le_trans
    (by decide +kernel : 76250740≤4^14)
    (Nat.pow_le_pow_right (by decide : 0<4) (by omega))
  rw [show j+12+1=j+13 by omega,show j+12+2=j+14 by omega] at B
  omega

#print axioms dTwoMarkedInteriorBillClosed
#print axioms dTwoMarkedHistogramBill
#print axioms dTwoMarkedHistogramEnvelope
end
section
/-- The later-buried rail is thin for the whole return, not for
the first D2-to-D4 arc. It fits that arc's ordinary sixteen-unit
geometric template and can be represented as exact nonnegative
slack without a shadow execution for this first arc. -/
theorem dTwoLaterMarkFirstArcSlack (j m : Nat) (O : m%2=0)
    (H : 3*m+76250530=136*4^(j+14)) :
    ∃ x : Nat, m-1=16*4^(j+14)+2*x+1 ∧ m-1-16*4^(j+14)=2*x+1 := by
  obtain ⟨B,_,_⟩ := dTwoLaterBuriedCutInterval j m H
  refine ⟨(m-16*4^(j+14)-2)/2,by omega,by omega⟩

/-- Prefix map with an explicit number of words following the
prefix, used to identify one changed rail in a geometric packet. -/
def dTwoGeoPrefix (a n : Nat) : List Nat → List Nat
  | [] => []
  | b::R => (a*4^(R.length+n)+2*b+1)::dTwoGeoPrefix a n R

theorem dTwoGeoWidthMark (a b : Nat) (P Q : List Nat) :
    geoWidths a (P++b::Q) =
      dTwoGeoPrefix a (Q.length+1) P ++
        (a*4^Q.length+2*b+1)::geoWidths a Q := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    simp only [List.cons_append,geoWidths,dTwoGeoPrefix,ih,List.length_append,List.length_cons]

#print axioms dTwoLaterMarkFirstArcSlack
#print axioms dTwoGeoWidthMark
end
section
private theorem dTwoLaterPeelChargeTurn (k j : Nat) :
    peelCharge (6+4*j) k=6+4*peelCharge j k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [peelCharge,ih]

theorem dTwoLaterDebitPrefixAppend (j : Nat) (A B : List Nat) :
    debitPrefix j (A++B)=debitPrefix j A++debitPrefix (peelCharge j A.length) B := by
  induction A generalizing j with
  | nil => simp [debitPrefix,peelCharge]
  | cons a A ih =>
    simp [debitPrefix,ih,peelCharge,dTwoLaterPeelChargeTurn]

/-- A peel pays exactly the widths of its eventual deposits.
Checking all deposits at the final reserve is equivalent to
checking the older prefix plan. -/
theorem dTwoLaterPeelInsertIff (j p q : Nat) (U : List Nat) :
    p7PeelInsert j p q U ↔
      ∀ w∈debitPrefix j (peelDonors p q U).reverse, 1≤w := by
  induction U generalizing p q with
  | nil => simp [p7PeelInsert,peelDonors,debitPrefix]
  | cons a U ih =>
    simp only [p7PeelInsert,ih,peelDonors,List.reverse_cons,dTwoLaterDebitPrefixAppend,
      List.length_reverse,peelDonors_length,debitPrefix,List.mem_append,List.mem_singleton]
    constructor
    · rintro ⟨A,B⟩ w (H|rfl)
      · exact B w H
      · omega
    · intro H
      exact ⟨by have E := H _ (Or.inr rfl); omega,fun w W => H _ (Or.inl W)⟩

/-- If only one final deposited width was lowered, only that
width must be shown positive for the truncated peel to work. -/
theorem dTwoLaterPeelReplaceOne (j p q p' q' v w : Nat) (U U' P Q : List Nat)
    (I : p7PeelInsert j p q U)
    (V : debitPrefix j (peelDonors p q U).reverse=P++v::Q)
    (E : debitPrefix j (peelDonors p' q' U').reverse=P++w::Q)
    (W : 1≤w) : p7PeelInsert j p' q' U' := by
  have B := (dTwoLaterPeelInsertIff j p q U).1 I
  rw [V] at B
  apply (dTwoLaterPeelInsertIff j p' q' U').2
  rw [E]
  intro a M
  simp only [List.mem_append,List.mem_cons] at M
  rcases M with M | rfl | M
  · exact B _ (by simp [M])
  · exact W
  · exact B _ (by simp [M])

/-- The restarted packet consists of already debited deposits, so
a later sweep simply adds its charge to their debit. -/
theorem dTwoLaterSweepDebitPrefix (k j : Nat) (A R : List Nat) (N : R≠[]) :
    clockSweep k (debitPrefix j A++R)=
      debitPrefix (j+k) A ++ clockSweep (k*4^A.length) R := by
  induction A generalizing k j with
  | nil => simp [debitPrefix]
  | cons a A ih =>
    have H : debitPrefix (6+4*j) A++R≠[] := by simp [N]
    have X : clockSweep k ((a-j)::(debitPrefix (6+4*j) A++R)) =
      (a-j-k)::clockSweep (4*k) (debitPrefix (6+4*j) A++R) := by
      cases E : debitPrefix (6+4*j) A++R with
      | nil => exact (H E).elim
      | cons h U => rfl
    simp only [debitPrefix,List.cons_append,List.length_cons]
    rw [X,ih,Nat.sub_sub,show 6+4*j+4*k=6+4*(j+k) by omega]
    rw [show (4*k)*4^A.length=k*4^(A.length+1) by rw [Nat.pow_succ]; ac_rfl]

/-- Mechanical split of the verified cut feed at a marked deposit. -/
theorem dTwoLaterRestartFeedMark (a p q v : Nat) (U P Q : List Nat)
    (E : (peelDonors p q U).reverse=P++v::Q) :
    clockSweep 14 (fourthRestartRight a p q U) =
      debitPrefix 14 P ++ (v-peelCharge 14 P.length)::
        (debitPrefix (6+4*peelCharge 14 P.length) Q ++
          clockSweep (16*4^U.length-2) [2*a+1,9]) := by
  unfold fourthRestartRight
  have N : clockSweep (peelCharge 0 U.length) [2*a+1,9]≠[] := by
    intro Z
    have H := clockSweep_length (peelCharge 0 U.length) [2*a+1,9]
    rw [Z] at H
    simp at H
  rw [dTwoLaterSweepDebitPrefix 14 0 _ _ N,clockSweep_add,List.length_reverse,peelDonors_length]
  have F : peelCharge 0 U.length+14*4^U.length=16*4^U.length-2 := by
    rw [peelCharge_formula]
    have K : 1≤4^U.length := Nat.pow_pos (by decide)
    omega
  rw [F,E,dTwoLaterDebitPrefixAppend]
  simp only [debitPrefix,Nat.zero_add,List.append_assoc,List.cons_append]

#print axioms dTwoLaterPeelInsertIff
#print axioms dTwoLaterPeelReplaceOne
#print axioms dTwoLaterSweepDebitPrefix
#print axioms dTwoLaterRestartFeedMark
end
section
private theorem dTwoLaterDebitPrefixLength (j : Nat) (A : List Nat) :
    (debitPrefix j A).length=A.length := by
  induction A generalizing j with
  | nil => rfl
  | cons a A ih => simp only [debitPrefix,List.length_cons,ih]

private theorem dTwoLaterChargeEven (lo n : Nat) (E : lo%2=0) :
    peelCharge lo n%2=0 := by
  induction n with
  | zero => exact E
  | succ n ih =>
    rw [peelCharge]
    omega

private theorem dTwoLaterChargeSpread (hi lo n : Nat) (E : lo≤hi) :
    peelCharge hi n=peelCharge lo n+(hi-lo)*4^n := by
  induction n with
  | zero => simp [peelCharge]; omega
  | succ n ih =>
    rw [peelCharge,peelCharge,ih,Nat.pow_succ]
    rw [show (hi-lo)*(4^n*4)=4*((hi-lo)*4^n) by ac_rfl]
    omega

/-- Saving hi-lo at the seal leaves a geometric rebate on each
unchanged deposited rail. The marked exception can be handled
separately by the one-rail replacement theorem. -/
theorem dTwoLaterPeelRebate (hi lo p q : Nat) (U : List Nat)
    (E : lo≤hi) (O : lo%2=0) (I : p7PeelInsert hi p q U) :
    dTwoFloorDepositBudget (hi-lo) (debitPrefix lo (peelDonors p q U).reverse) := by
  induction U generalizing p q with
  | nil => trivial
  | cons a U ih =>
    obtain ⟨B,C⟩ := I
    have H := ih q a C
    let P := (peelDonors q a U).reverse
    have L : P.length=U.length := by simp [P]
    have X : (debitPrefix lo P).length=U.length := (dTwoLaterDebitPrefixLength _ _).trans L
    simp only [peelDonors,List.reverse_cons]
    change dTwoFloorDepositBudget (hi-lo) (debitPrefix lo (P++[2*p+1]))
    rw [dTwoLaterDebitPrefixAppend,L]
    apply (dTwoFloorDepositAppend _ _ _).2
    refine ⟨H,?_⟩
    change (2*p+1-peelCharge lo U.length)%2=1 ∧
      (hi-lo)*4^(debitPrefix lo P).length+1≤2*p+1-peelCharge lo U.length ∧ True
    rw [X]
    have W := dTwoLaterChargeSpread hi lo U.length E
    have P := dTwoLaterChargeEven lo U.length O
    exact ⟨by omega,by omega,trivial⟩

/-- The factor on the marked restart deposit is independent of
the remaining peel words. Its stored width at the first tall
guard is exactly the residue of the verified cut family. -/
theorem dTwoLaterResetMarkedWidth (j m : Nat)
    (H : 3*m+76250530=136*4^(j+14)) :
    let donated := m-44*4^(j+14)-3
    let cut := donated-peelCharge 14 (j+12)
    1≤cut ∧ cut=m-45*4^(j+14)-1 := by
  obtain ⟨A,_,_⟩ := dTwoLaterBuriedCutInterval j m H
  have P : 1≤(4:Nat)^(j+12) := Nat.pow_pos (by decide)
  have V : (4:Nat)^(j+14)=16*4^(j+12) := by
    rw [show j+14=j+12+2 by omega,Nat.pow_add,show (4:Nat)^2=16 by decide,Nat.mul_comm]
  -- Keep the cutoff shift and the two stored-width conversions explicit.
  change 1≤(m-44*4^(j+14)-3)-peelCharge 14 (j+12) ∧
    (m-44*4^(j+14)-3)-peelCharge 14 (j+12)=m-45*4^(j+14)-1
  rw [peelCharge_formula,V]
  omega

#print axioms dTwoLaterPeelRebate
#print axioms dTwoLaterResetMarkedWidth
end
section
theorem dTwoFloorDepositBudgetMono {a b : Nat} (H : a≤b) (A : List Nat)
    (B : dTwoFloorDepositBudget b A) : dTwoFloorDepositBudget a A := by
  induction A generalizing a b with
  | nil => trivial
  | cons h A ih =>
    obtain ⟨O,C,B⟩ := B
    exact ⟨O,by omega,ih (by omega) B⟩

/-- Starting at the real reset-seven tape, the one marked rail
can be lowered without requiring it to pay the whole virtual
seal. Only the truncated peel and short core are executed before
the actual buried recovery. The preceding D2-to-reset transport
is a separate obligation. -/
theorem bH452LaterBuriedResetSevenThroughRestart {n : Nat}
    (j m a p q pv qv f u v : Nat) (U Uv P Q : List Nat)
    (W : 3*m+76250530=136*4^(j+14)) (LU : U.length=j+365) (LP : P.length=j+12)
    (Real : (peelDonors p q U).reverse=P++(m-44*4^(j+14)-3)::Q)
    (Virtual : (peelDonors pv qv Uv).reverse=P++v::Q)
    (Iv : p7PeelInsert 62 pv qv Uv)
    (Bv : ClockBudget (peelCharge 62 U.length) [2*a+1,9])
    (End : peelEnd p q U=(f,u+1)) (F : 7≤f)
    (H : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
         peelLeft [(.Z,1),(.W,1),(.O,1)] U,[(.O,0)]⟩) :
    ∃ (t x y z u' : Nat) (S : List Nat), n≤t ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*y+1)::(.O,0)::(.W,2*z)::
        (.Z,1)::passWidthStack (S++[2*u'+1]) [(.W,1),(.O,1)],
        [(.O,0),(.Z,0),(.O,0),(.W,2*x+1),(.O,1),(.W,9)]⟩ := by
  let old := 16*4^U.length-2
  let head := (2*f+1)-2
  let X := debitPrefix 14 P
  let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
  let w := (m-44*4^(j+14)-3)-peelCharge 14 P.length
  let rail := v-peelCharge 14 P.length
  let A := head::X
  let R := Y++clockSweep old [2*a+1,9]
  have LX : X.length=P.length := dTwoLaterDebitPrefixLength _ _
  have LY : Y.length=Q.length := dTwoLaterDebitPrefixLength _ _
  have LQ : Q.length=352 := by
    have H := congrArg List.length Real
    simp only [List.length_reverse,peelDonors_length,List.length_append,List.length_cons] at H
    omega
  have LA : A.length=j+13 := by simp only [A,List.length_cons,LX,LP]
  have LR : R.length=354 := by simp only [R,List.length_append,LY,LQ,clockSweep_length,List.length_cons,List.length_nil]
  have W' : 1≤w ∧ w=m-45*4^(j+14)-1 := by
    dsimp only [w]
    rw [LP]
    exact dTwoLaterResetMarkedWidth j m W
  have Residue : 3*(w+1)+76250530=4^(j+14) := by
    rw [W'.2]
    exact (dTwoLaterBuriedCutInterval j m W).2.2
  have VR : debitPrefix 14 (peelDonors pv qv Uv).reverse=X++rail::Y := by
    rw [Virtual,dTwoLaterDebitPrefixAppend]
    rfl
  have RR : debitPrefix 14 (peelDonors p q U).reverse=X++w::Y := by
    rw [Real,dTwoLaterDebitPrefixAppend]
    rfl
  have VB : dTwoFloorDepositBudget 48 (X++rail::Y) := by
    have V0 := dTwoLaterPeelRebate 62 14 pv qv Uv (by decide) (by decide) Iv
    rw [VR] at V0
    exact V0
  have VI : p7PeelInsert 14 pv qv Uv :=
    (dTwoLaterPeelInsertIff 14 pv qv Uv).2 (by
      rw [VR]
      intro h M
      have P := dTwoFloorDepositBudgetAll 48 _ VB (by decide) h M
      omega)
  have IA := dTwoLaterPeelReplaceOne 14 pv qv p q rail w Uv U X Y VI VR RR W'.1
  have B14 : ClockBudget (peelCharge 14 U.length) [2*a+1,9] := by
    apply clockBudgetMono _ _ Bv
    rw [peelCharge_formula,peelCharge_formula]
    omega
  have B48 : ClockBudget (48*4^U.length) (clockSweep old [2*a+1,9]) := by
    apply clockBudgetSweep old (48*4^U.length) _
    · dsimp only [old]
      have K : 1≤4^U.length := Nat.pow_pos (by decide)
      omega
    · have E : old+48*4^U.length=peelCharge 62 U.length := by
        dsimp only [old]
        rw [peelCharge_formula]
        have K : 1≤4^U.length := Nat.pow_pos (by decide)
        omega
      rwa [E]
  have VX := (dTwoFloorDepositAppend 48 X _).1 VB
  have BA : dTwoFloorDepositBudget 12 A := by
    change head%2=1 ∧ 13≤head ∧ dTwoFloorDepositBudget (4*12) X
    exact ⟨by dsimp only [head]; omega,by dsimp only [head]; omega,VX.1⟩
  let z := 16*4^X.length+1
  have VG : dTwoFloorDepositBudget 16 (X++z::Y) := by
    apply (dTwoFloorDepositAppend 16 X _).2
    refine ⟨dTwoFloorDepositBudgetMono (by decide : 16≤48) _ VX.1,?_⟩
    change z%2=1 ∧ 16*4^X.length+1≤z ∧ dTwoFloorDepositBudget (4*(16*4^X.length)) Y
    have W : dTwoFloorDepositBudget (4*(48*4^X.length)) Y := VX.2.2.2
    exact ⟨by dsimp only [z]; omega,Nat.le_refl _,dTwoFloorDepositBudgetMono (by omega) _ W⟩
  have VN : clockSweep old [2*a+1,9]≠[] := by
    intro N
    have W := clockSweep_length old [2*a+1,9]
    simp [N] at W
  have VG' : ClockBudget 16 ((X++z::Y)++clockSweep old [2*a+1,9]) := by
    apply (dTwoFloorBudgetPrefix 16 _ _ VN).2
    have LK : (X++z::Y).length=U.length := by
      simp only [List.length_append,List.length_cons,LX,LY,LQ,LP,LU]
    exact ⟨VG,clockBudgetMono (by rw [LK]; omega) _ B48⟩
  have Vactual : ClockBudget 4 (A++(4*4^A.length+1)::R) := by
    have E : 4*4^A.length+1=z := by
      dsimp only [A,z]
      rw [List.length_cons,Nat.pow_succ]
      omega
    rw [E]
    change ClockBudget 4 (head::(X++z::R))
    have VT : ClockBudget 16 (X++z::R) := by
      simpa only [R,List.append_assoc,List.cons_append] using VG'
    have D : X++z::R≠[] := by simp
    cases C : X++z::R with
    | nil => exact (D C).elim
    | cons h T =>
      rw [C] at VT
      exact ⟨by dsimp only [head]; omega,by dsimp only [head]; omega,VT⟩
  have Cut := bFourthRestartToFirstTall a p q f u U IA B14 End (by omega) H
  rw [dTwoLaterRestartFeedMark a p q _ U P Q Real] at Cut
  change MacroAt (n+(1152*arcPow U+40-U.length))
    ⟨.mBR,(.O,2)::(.W,2*u+4)::[(.Z,0),(.W,0)],oddRelayFeed (A++w::R)⟩ at Cut
  obtain ⟨t,x,y,z,u',S,Pos,At⟩ :=
    bH452LaterBuriedCutThroughRestart j u w A R LA (by omega) Residue Vactual BA Cut
  exact ⟨t,x,y,z,u',S,by omega,At⟩

#print axioms dTwoFloorDepositBudgetMono
#print axioms bH452LaterBuriedResetSevenThroughRestart
end
section
/-- Use the exact reserve on either side of the mark; the older
right tail need not meet the stronger ordinary return guard. -/
theorem bH452LaterBuriedResetSevenThroughRestartDirect {n : Nat}
    (j m a p q f u : Nat) (U P Q : List Nat)
    (W : 3*m+76250530=136*4^(j+14)) (LU : U.length=j+365) (LP : P.length=j+12)
    (Real : (peelDonors p q U).reverse=P++(m-44*4^(j+14)-3)::Q)
    (BP : dTwoFloorDepositBudget 48 (debitPrefix 14 P))
    (BQ : dTwoFloorDepositBudget (64*4^P.length)
      (debitPrefix (6+4*peelCharge 14 P.length) Q))
    (Bv : ClockBudget (peelCharge 30 U.length) [2*a+1,9])
    (End : peelEnd p q U=(f,u+1)) (F : 7≤f)
    (H : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
         peelLeft [(.Z,1),(.W,1),(.O,1)] U,[(.O,0)]⟩) :
    ∃ (t x y z u' : Nat) (S : List Nat), n≤t ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*y+1)::(.O,0)::(.W,2*z)::
        (.Z,1)::passWidthStack (S++[2*u'+1]) [(.W,1),(.O,1)],
        [(.O,0),(.Z,0),(.O,0),(.W,2*x+1),(.O,1),(.W,9)]⟩ := by
  let old := 16*4^U.length-2
  let head := (2*f+1)-2
  let X := debitPrefix 14 P
  let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
  let w := (m-44*4^(j+14)-3)-peelCharge 14 P.length
  let A := head::X
  let R := Y++clockSweep old [2*a+1,9]
  have LX : X.length=P.length := dTwoLaterDebitPrefixLength _ _
  have LY : Y.length=Q.length := dTwoLaterDebitPrefixLength _ _
  have LQ : Q.length=352 := by
    have H := congrArg List.length Real
    simp only [List.length_reverse,peelDonors_length,List.length_append,List.length_cons] at H
    omega
  have LA : A.length=j+13 := by simp only [A,List.length_cons,LX,LP]
  have LR : R.length=354 := by simp only [R,List.length_append,LY,LQ,clockSweep_length,List.length_cons,List.length_nil]
  have W' : 1≤w ∧ w=m-45*4^(j+14)-1 := by
    dsimp only [w]
    rw [LP]
    exact dTwoLaterResetMarkedWidth j m W
  have Residue : 3*(w+1)+76250530=4^(j+14) := by
    rw [W'.2]
    exact (dTwoLaterBuriedCutInterval j m W).2.2
  have RR : debitPrefix 14 (peelDonors p q U).reverse=X++w::Y := by
    rw [Real,dTwoLaterDebitPrefixAppend]
    rfl
  have IA : p7PeelInsert 14 p q U := by
    apply (dTwoLaterPeelInsertIff 14 p q U).2
    rw [RR]
    intro b M
    simp only [List.mem_append,List.mem_cons] at M
    rcases M with M | rfl | M
    · exact Nat.le_trans (by decide : 1≤3) (dTwoFloorDepositBudgetAll 48 _ BP (by decide) b M).2
    · exact W'.1
    · have P0 : 1≤(4:Nat)^P.length := Nat.one_le_pow _ _ (by decide)
      exact Nat.le_trans (by decide : 1≤3) (dTwoFloorDepositBudgetAll _ _ BQ (by omega) b M).2
  have B14 : ClockBudget (peelCharge 14 U.length) [2*a+1,9] := by
    apply clockBudgetMono _ _ Bv
    rw [peelCharge_formula,peelCharge_formula]
    omega
  have B16 : ClockBudget (16*4^U.length) (clockSweep old [2*a+1,9]) := by
    apply clockBudgetSweep old (16*4^U.length) _
    · dsimp only [old]
      have K : 1≤4^U.length := Nat.pow_pos (by decide)
      omega
    · have E : old+16*4^U.length=peelCharge 30 U.length := by
        dsimp only [old]
        rw [peelCharge_formula]
        have K : 1≤4^U.length := Nat.pow_pos (by decide)
        omega
      rwa [E]
  have BA : dTwoFloorDepositBudget 12 A := by
    change head%2=1 ∧ 13≤head ∧ dTwoFloorDepositBudget (4*12) X
    exact ⟨by dsimp only [head]; omega,by dsimp only [head]; omega,BP⟩
  let z := 16*4^X.length+1
  have VG : dTwoFloorDepositBudget 16 (X++z::Y) := by
    apply (dTwoFloorDepositAppend 16 X _).2
    refine ⟨dTwoFloorDepositBudgetMono (by decide : 16≤48) _ BP,?_⟩
    change z%2=1 ∧ 16*4^X.length+1≤z ∧ dTwoFloorDepositBudget (4*(16*4^X.length)) Y
    have W : dTwoFloorDepositBudget (4*(16*4^X.length)) Y := by
      rw [LX, ←Nat.mul_assoc]
      exact BQ
    exact ⟨by dsimp only [z]; omega,Nat.le_refl _,W⟩
  have VN : clockSweep old [2*a+1,9]≠[] := by
    intro N
    have W := clockSweep_length old [2*a+1,9]
    simp [N] at W
  have VG' : ClockBudget 16 ((X++z::Y)++clockSweep old [2*a+1,9]) := by
    apply (dTwoFloorBudgetPrefix 16 _ _ VN).2
    have LK : (X++z::Y).length=U.length := by
      simp only [List.length_append,List.length_cons,LX,LY,LQ,LP,LU]
    exact ⟨VG,clockBudgetMono (by rw [LK]; omega) _ B16⟩
  have Vactual : ClockBudget 4 (A++(4*4^A.length+1)::R) := by
    have E : 4*4^A.length+1=z := by
      dsimp only [A,z]
      rw [List.length_cons,Nat.pow_succ]
      omega
    rw [E]
    change ClockBudget 4 (head::(X++z::R))
    have VT : ClockBudget 16 (X++z::R) := by
      simpa only [R,List.append_assoc,List.cons_append] using VG'
    have D : X++z::R≠[] := by simp
    cases C : X++z::R with
    | nil => exact (D C).elim
    | cons h T =>
      rw [C] at VT
      exact ⟨by dsimp only [head]; omega,by dsimp only [head]; omega,VT⟩
  have Cut := bFourthRestartToFirstTall a p q f u U IA B14 End (by omega) H
  rw [dTwoLaterRestartFeedMark a p q _ U P Q Real] at Cut
  change MacroAt (n+(1152*arcPow U+40-U.length))
    ⟨.mBR,(.O,2)::(.W,2*u+4)::[(.Z,0),(.W,0)],oddRelayFeed (A++w::R)⟩ at Cut
  obtain ⟨t,x,y,z,u',S,Pos,At⟩ :=
    bH452LaterBuriedCutThroughRestart j u w A R LA (by omega) Residue Vactual BA Cut
  exact ⟨t,x,y,z,u',S,by omega,At⟩

#print axioms bH452LaterBuriedResetSevenThroughRestartDirect
end
section
set_option maxHeartbeats 3000000
theorem bH452LaterBuriedResetSevenToFirstCut {n : Nat}
    (j m a p q f u : Nat) (U P Q : List Nat)
    (W : 3*m+76250530=136*4^(j+14)) (LU : U.length=j+365) (LP : P.length=j+12)
    (Real : (peelDonors p q U).reverse=P++(m-44*4^(j+14)-3)::Q)
    (BP : dTwoFloorDepositBudget 48 (debitPrefix 14 P))
    (BQ : dTwoFloorDepositBudget (64*4^P.length)
      (debitPrefix (6+4*peelCharge 14 P.length) Q))
    (Bv : ClockBudget (peelCharge 30 U.length) [2*a+1,9])
    (End : peelEnd p q U=(f,u+1)) (F : 7≤f)
    (H : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
         peelLeft [(.Z,1),(.W,1),(.O,1)] U,[(.O,0)]⟩) :
    let X := debitPrefix 14 P
    let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
    let w := (m-44*4^(j+14)-3)-peelCharge 14 P.length
    let A := ((2*f+1)-2)::X
    let R := Y++clockSweep (16*4^U.length-2) [2*a+1,9]
    A.length=j+13 ∧ R.length=354 ∧ 3*(w+1)+76250530=4^(j+14) ∧
    ClockBudget 4 (A++(4*4^A.length+1)::R) ∧
    dTwoFloorDepositBudget 12 A ∧
    MacroAt (n+(1152*arcPow U+40-U.length))
      ⟨.mBR,(.O,2)::(.W,2*u+4)::[(.Z,0),(.W,0)],oddRelayFeed (A++w::R)⟩ := by
  let old := 16*4^U.length-2
  let head := (2*f+1)-2
  let X := debitPrefix 14 P
  let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
  let w := (m-44*4^(j+14)-3)-peelCharge 14 P.length
  let A := head::X
  let R := Y++clockSweep old [2*a+1,9]
  have LX : X.length=P.length := dTwoLaterDebitPrefixLength _ _
  have LY : Y.length=Q.length := dTwoLaterDebitPrefixLength _ _
  have LQ : Q.length=352 := by
    have H := congrArg List.length Real
    simp only [List.length_reverse,peelDonors_length,List.length_append,List.length_cons] at H
    omega
  have LA : A.length=j+13 := by simp only [A,List.length_cons,LX,LP]
  have LR : R.length=354 := by simp only [R,List.length_append,LY,LQ,clockSweep_length,List.length_cons,List.length_nil]
  have W' : 1≤w ∧ w=m-45*4^(j+14)-1 := by
    dsimp only [w]
    rw [LP]
    exact dTwoLaterResetMarkedWidth j m W
  have Residue : 3*(w+1)+76250530=4^(j+14) := by
    rw [W'.2]
    exact (dTwoLaterBuriedCutInterval j m W).2.2
  have RR : debitPrefix 14 (peelDonors p q U).reverse=X++w::Y := by
    rw [Real,dTwoLaterDebitPrefixAppend]
    rfl
  have IA : p7PeelInsert 14 p q U := by
    apply (dTwoLaterPeelInsertIff 14 p q U).2
    rw [RR]
    intro b M
    simp only [List.mem_append,List.mem_cons] at M
    rcases M with M | rfl | M
    · exact Nat.le_trans (by decide : 1≤3) (dTwoFloorDepositBudgetAll 48 _ BP (by decide) b M).2
    · exact W'.1
    · have P0 : 1≤(4:Nat)^P.length := Nat.one_le_pow _ _ (by decide)
      exact Nat.le_trans (by decide : 1≤3) (dTwoFloorDepositBudgetAll _ _ BQ (by omega) b M).2
  have B14 : ClockBudget (peelCharge 14 U.length) [2*a+1,9] := by
    apply clockBudgetMono _ _ Bv
    rw [peelCharge_formula,peelCharge_formula]
    omega
  have B16 : ClockBudget (16*4^U.length) (clockSweep old [2*a+1,9]) := by
    apply clockBudgetSweep old (16*4^U.length) _
    · dsimp only [old]
      have K : 1≤4^U.length := Nat.pow_pos (by decide)
      omega
    · have E : old+16*4^U.length=peelCharge 30 U.length := by
        dsimp only [old]
        rw [peelCharge_formula]
        have K : 1≤4^U.length := Nat.pow_pos (by decide)
        omega
      rwa [E]
  have BA : dTwoFloorDepositBudget 12 A := by
    change head%2=1 ∧ 13≤head ∧ dTwoFloorDepositBudget (4*12) X
    exact ⟨by dsimp only [head]; omega,by dsimp only [head]; omega,BP⟩
  let z := 16*4^X.length+1
  have VG : dTwoFloorDepositBudget 16 (X++z::Y) := by
    apply (dTwoFloorDepositAppend 16 X _).2
    refine ⟨dTwoFloorDepositBudgetMono (by decide : 16≤48) _ BP,?_⟩
    change z%2=1 ∧ 16*4^X.length+1≤z ∧ dTwoFloorDepositBudget (4*(16*4^X.length)) Y
    have W : dTwoFloorDepositBudget (4*(16*4^X.length)) Y := by
      rw [LX, ←Nat.mul_assoc]
      exact BQ
    exact ⟨by dsimp only [z]; omega,Nat.le_refl _,W⟩
  have VN : clockSweep old [2*a+1,9]≠[] := by
    intro N
    have W := clockSweep_length old [2*a+1,9]
    simp [N] at W
  have VG' : ClockBudget 16 ((X++z::Y)++clockSweep old [2*a+1,9]) := by
    apply (dTwoFloorBudgetPrefix 16 _ _ VN).2
    have LK : (X++z::Y).length=U.length := by
      simp only [List.length_append,List.length_cons,LX,LY,LQ,LP,LU]
    exact ⟨VG,clockBudgetMono (by rw [LK]; omega) _ B16⟩
  have Vactual : ClockBudget 4 (A++(4*4^A.length+1)::R) := by
    have E : 4*4^A.length+1=z := by
      dsimp only [A,z]
      rw [List.length_cons,Nat.pow_succ]
      omega
    rw [E]
    change ClockBudget 4 (head::(X++z::R))
    have VT : ClockBudget 16 (X++z::R) := by
      simpa only [R,List.append_assoc,List.cons_append] using VG'
    have D : X++z::R≠[] := by simp
    cases C : X++z::R with
    | nil => exact (D C).elim
    | cons h T =>
      rw [C] at VT
      exact ⟨by dsimp only [head]; omega,by dsimp only [head]; omega,VT⟩
  have Cut := bFourthRestartToFirstTall a p q f u U IA B14 End (by omega) H
  rw [dTwoLaterRestartFeedMark a p q _ U P Q Real] at Cut
  change MacroAt (n+(1152*arcPow U+40-U.length))
    ⟨.mBR,(.O,2)::(.W,2*u+4)::[(.Z,0),(.W,0)],oddRelayFeed (A++w::R)⟩ at Cut
  exact ⟨LA,LR,Residue,Vactual,BA,Cut⟩

#print axioms bH452LaterBuriedResetSevenToFirstCut

end
section
theorem h452DebitPrefixLast (j : Nat) (A : List Nat) :
    (debitPrefix j A).getLast?=A.getLast?.map (fun h => h-peelCharge j (A.length-1)) := by
  induction A generalizing j with
  | nil => rfl
  | cons h A ih =>
    cases A with
    | nil => simp [debitPrefix,peelCharge_formula]
    | cons c A =>
      have N : debitPrefix (6+4*j) (c::A)≠[] := by simp [debitPrefix]
      change ((h-j)::debitPrefix (6+4*j) (c::A)).getLast?=_
      rw [List.getLast?_cons_of_ne_nil N,ih,List.getLast?_cons_cons]
      simp only [List.length_cons,Nat.add_sub_cancel,peelCharge_formula,Nat.pow_succ]
      have E : (6+4*j+2)*4^A.length=(j+2)*(4^A.length*4) := by
        rw [show 6+4*j+2=(j+2)*4 by omega]
        ac_rfl
      rw [E]

/-- The third-from-last old first-cut rail comes from the
second reset-seven width and pays the preceding ordinary insert. -/
theorem h452FirstCutThirdInherited (p q : Nat) (U : List Nat) (L : 10≤U.length)
    (P : 2*p+3=240*4^U.length-881249) :
    (debitPrefix 14 (peelDonors p q U).reverse).getLast?=some (236*4^U.length-881249) := by
  cases U with
  | nil => simp at L
  | cons u U =>
    rw [h452DebitPrefixLast,List.length_reverse,peelDonors_length,←List.head?_reverse,List.reverse_reverse]
    simp only [peelDonors,List.head?_cons,Option.map_some,List.length_cons,Nat.add_sub_cancel,peelCharge_formula,Option.some.injEq]
    change 2*p+1-(16*4^U.length-2)=236*4^(U.length+1)-881249
    simp only [List.length_cons, Nat.pow_succ] at P ⊢
    have PC : 1≤(4:Nat)^U.length := Nat.one_le_pow _ _ (by decide)
    have Q : 4^9≤(4:Nat)^U.length := Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by simp at L; omega)
    omega

/-- The last two old first-cut rails come from the first reset-seven
width and the fixed terminal word W10. -/
theorem h452FirstCutLastInherited (a m : Nat)
    (A : 2*a+3=64*4^m+2783241) :
    clockSweep (16*4^m-2) [2*a+1,9]=[48*4^m+2783241,64*4^m+1] := by
  have P : 1≤(4:Nat)^m := Nat.one_le_pow _ _ (by decide)
  simp only [clockSweep,List.cons.injEq,and_true]
  constructor <;> omega

set_option exponentiation.threshold 4096 in
/-- Combining the penultimate old-terminal debit and the first peel
gives the fourth physical width at the entrance to the late cut path. -/
theorem h452FirstPeelFourthWidth (k old debit : Nat) (K : 366≤k)
    (Old : old=236*4^(k-1)-881248)
    (Paid : debit+76250534*4^351=4^k) :
    let w := old-debit-4^k
    w=228*4^(k-1)+76250534*4^351-881248 ∧ 2*4^k≤w := by
  have V : (4:Nat)^k=(4:Nat)^(k-1)*4 := calc
    (4:Nat)^k=4^(k-1+1) := congrArg (fun z : Nat => (4:Nat)^z) (by omega)
    _ = _ := Nat.pow_succ _ _
  have P : 4^365≤(4:Nat)^(k-1) := Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega)
  have PP : 881248≤(4:Nat)^365 := by decide
  dsimp only
  constructor <;> omega
#print axioms h452DebitPrefixLast
#print axioms h452FirstCutThirdInherited
#print axioms h452FirstCutLastInherited
#print axioms h452FirstPeelFourthWidth
end
section
/-- The first three post-peel widths depend only on the two oldest
terminal rails and the total size, even if the remaining rails
have no closed coordinate expression. -/
theorem h452FirstPeelLayoutTakeThree (u x y : Nat) (V : List Nat)
    (NV : V≠[]) (Y : y%2=1) (Y3 : 3≤y) :
    let N := 4^V.length
    (h452FirstPeelLayout u (V++[y,x])).take 3 =
      [256*N+1,(x-2)-(64*N-2),y-16*N] := by
  have NV' : V.reverse≠[] := by simpa using NV
  cases E : V.reverse with
  | nil => exact (NV' E).elim
  | cons z T =>
    have L' := congrArg List.length E
    simp only [List.length_reverse,List.length_cons] at L'
    have LX : ((T.map (fun v => (v-3)/2))++[u-1]).length=V.length := by simpa only
      [List.length_append,List.length_map,List.length_cons,List.length_nil] using L'.symm
    rw [h452FirstPeelLayout]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,List.append_assoc,E]
    rw [sealedDebit,LX,show 2*((y-3)/2)+3=y by omega]
    rfl
#print axioms h452FirstPeelLayoutTakeThree
end
section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
/-- The first three words on the bare-peel tape, including both
controlling widths for the second cut, are determined by the
oldest reset-seven pair, independently of the untracked middle. -/
theorem h452FirstPeelHeadFromResetTail (j u : Nat) (Y cS : List Nat)
    (LY : Y.length=352)
    (Ancestor : cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
      (Y++[48*4^(j+365)+2783241,64*4^(j+365)+1])).drop 2) :
    let N := 4^(j+365)
    let C := 76250534*4^352
    (h452FirstPeelLayout u cS).take 3 =
      [256*N+1,64*N+1-4*C,16*N+C+2783241] := by
  let N := 4^(j+365)
  let C := 76250534*4^352
  let bill := 16*4^(j+13)-76250534
  let V := (cS.take (j+15))++(dTwoFloorDepositSweep bill Y).drop 2
  have P13 : 76250534≤16*4^(j+13) :=
    Nat.le_trans (by decide : 76250534≤16*4^13)
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega)))
  have P : 16*N=16*4^(j+13)*4^352 := by
    dsimp only [N]
    rw [show j+365=(j+13)+352 by omega,Nat.pow_add,←Nat.mul_assoc]
  have E : bill*4^Y.length=16*N-C := by
    rw [LY,P]
    dsimp only [bill,C]
    rw [Nat.sub_mul]
  have CC : C≤16*N := by
    rw [P]
    exact Nat.mul_le_mul_right _ P13
  have P' : clockSweep (bill*4^Y.length) [48*N+2783241,64*N+1]
      =[32*N+C+2783241,128*N+1-4*C] := by
    rw [E]
    simp only [clockSweep,List.cons.injEq,and_true]
    constructor <;> omega
  have Q : ∀ (k : Nat) (A : List Nat), (dTwoFloorDepositSweep k A).length=A.length := by
    intro k A
    induction A generalizing k with
    | nil => rfl
    | cons a A ih => simp [dTwoFloorDepositSweep,ih]
  have AA : cS.drop (j+15)=
      (dTwoFloorDepositSweep bill Y).drop 2++[32*N+C+2783241,128*N+1-4*C] := by
    change cS.drop (j+15)=(clockSweep bill (Y++[48*N+2783241,64*N+1])).drop 2 at Ancestor
    rw [dTwoFloorSweepPrefix _ _ _ (by simp),P',List.drop_append_of_le_length (by rw [Q,LY]; decide)] at Ancestor
    exact Ancestor
  have L : cS.length=j+367 := by
    have H := congrArg List.length AA
    simp only [List.length_drop,List.length_append,List.length_cons,List.length_nil,Q,LY] at H
    omega
  have Form : cS=V++[32*N+C+2783241,128*N+1-4*C] := by
    calc
      _ = cS.take (j+15)++cS.drop (j+15) := (List.take_append_drop _ _).symm
      _ = _ := by rw [AA]; simp only [V,List.append_assoc]
  have VLen : V.length=j+365 := by
    have S := congrArg List.length Form
    simp only [List.length_append,List.length_cons,List.length_nil,L] at S
    omega
  have NV : V≠[] := by intro Z; simp [Z] at VLen
  have CE : C%2=0 := by dsimp only [C]
  have Out := h452FirstPeelLayoutTakeThree u (128*N+1-4*C) (32*N+C+2783241) V NV
    (by omega) (by omega)
  change (h452FirstPeelLayout u cS).take 3 = _
  rw [Form,Out,VLen]
  change [256*N+1,((128*N+1-4*C)-2)-(64*N-2),32*N+C+2783241-16*N]=_
  simp only [List.cons.injEq,and_true]
  have N0 : 1≤N := Nat.one_le_pow _ _ (by decide)
  constructor <;> omega

#print axioms h452FirstPeelHeadFromResetTail
end
section
/-- Removing the predictable restart charge leaves a uniform
geometric deposit budget. The extra two in the input is carried
exactly by the recurrence j ↦ 6+4j. -/
theorem h452DebitPrefixBudgetGeometric (j s : Nat) (A : List Nat)
    (J : j%2=0) (B : dTwoFloorDepositBudget (s+j+2) A) :
    dTwoFloorDepositBudget s (debitPrefix j A) := by
  induction A generalizing j s with
  | nil => trivial
  | cons a A ih =>
    change a%2=1 ∧ s+j+3≤a ∧ dTwoFloorDepositBudget (4*(s+j+2)) A at B
    change (a-j)%2=1 ∧ s+1≤a-j ∧
      dTwoFloorDepositBudget (4*s) (debitPrefix (6+4*j) A)
    refine ⟨by omega,by omega,ih _ _ (by omega) ?_⟩
    rw [show 4*s+(6+4*j)+2=4*(s+j+2) by omega]
    exact B.2.2

/-- At the marked split the raw newer and older packets have
simple sufficient budgets: 128 at the head, and 48 times the
positional multiplier on the other side. -/
theorem h452FirstPeelGuardFromRaw (j : Nat) (P Q : List Nat)
    (LP : P.length=j+12)
    (BP : dTwoFloorDepositBudget 128 P)
    (BQ : dTwoFloorDepositBudget (48*4^(j+13)) Q) :
    dTwoFloorDepositBudget 112 (debitPrefix 14 P) ∧
    dTwoFloorDepositBudget (32*4^(j+13)-76250534)
      (debitPrefix (6+4*peelCharge 14 P.length) Q) := by
  refine ⟨h452DebitPrefixBudgetGeometric 14 112 P (by decide) BP,?_⟩
  let c := 6+4*peelCharge 14 P.length
  have E : c+2=16*4^(j+13) := by
    have N : 1≤(4:Nat)^P.length := Nat.one_le_pow _ _ (by decide)
    dsimp only [c]
    rw [peelCharge_formula,←show P.length+1=j+13 by omega,Nat.pow_succ]
    omega
  have M : c%2=0 := by dsimp only [c]; omega
  have K : 32*4^(j+13)+c+2=48*4^(j+13) := by omega
  have U := h452DebitPrefixBudgetGeometric c (32*4^(j+13)) Q M (by rwa [K])
  exact dTwoFloorDepositBudgetMono (Nat.sub_le ..) _ U
#print axioms h452DebitPrefixBudgetGeometric
#print axioms h452FirstPeelGuardFromRaw
end
section
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
/-- Reduce the sharper first peel's downstream bill to one weighted
prefix bound, leaving the marked-word deficit explicit. -/
theorem h452FirstPeelExactBill32 (j w : Nat)
    (E : 3*(w+1)+76250530=4^(j+14)) :
    4*(w-1)+(70156090+dTwoShortWithResidual 42 j*4^13)+76250534=
      48*4^(j+13) := by
  have P : ∀ i, dTwoShortWithResidual 42 i=dTwoShortWithResidual 10 i+32*4^i := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => rw [dTwoShortWithResidual,dTwoShortWithResidual,ih,Nat.pow_succ]; omega
  have B := dTwoFloorVirtualReserveSlack j w E
  have F : (dTwoShortWithResidual 10 j+32*4^j)*4^13=
      dTwoShortWithResidual 10 j*4^13+32*4^(j+13) := by
    rw [Nat.add_mul,Nat.pow_add,←Nat.mul_assoc]
  rw [P,F]
  calc
    _ = (4*(w-1)+(70156090+dTwoShortWithResidual 10 j*4^13)+76250534)+32*4^(j+13) := by ac_rfl
    _ = 16*4^(j+13)+32*4^(j+13) := by rw [B]
    _ = _ := by rw [←Nat.add_mul]

theorem h452FirstPeelRightTailBudget32 (j bill : Nat) (Y : List Nat)
    (L : Y.length=352) (B : bill≤48*4^(j+13))
    (BY : dTwoFloorDepositBudget bill Y) :
    let N := 4^(j+365)
    let R := Y++[48*N+2783241,64*N+1]
    ClockBudget bill R ∧ 16*4^(R.length+j+12)+1≤R.getLast?.getD 0 := by
  let N := 4^(j+365)
  have D : bill*4^Y.length≤48*N := by
    rw [L,show N=4^(j+365) from rfl,show j+365=j+13+352 by omega,Nat.pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ B
  constructor
  · apply (dTwoFloorBudgetPrefix bill Y [48*N+2783241,64*N+1] (by simp)).2
    exact ⟨BY,by
      change (48*N+2783241)%2=1 ∧ bill*4^Y.length+1≤48*N+2783241 ∧ (64*N+1)%2=1
      omega⟩
  · simp only [List.length_append,L,List.length_cons,List.length_nil]
    have K : 352+2+j+12=j+365+1 := by omega
    rw [K,Nat.pow_succ]
    have H : (Y++[48*N+2783241,64*N+1]).getLast?=some (64*N+1) := by
      simp
    rw [H]
    change 16*(N*4)+1≤64*N+1
    omega

#print axioms h452FirstPeelExactBill32
#print axioms h452FirstPeelRightTailBudget32
end
section
theorem h452FirstPeelRightGuardFromRaw32 (j : Nat) (P Q : List Nat)
    (LP : P.length=j+12)
    (BQ : dTwoFloorDepositBudget (64*4^(j+13)-28) Q) :
    dTwoFloorDepositBudget (48*4^(j+13)-76250534)
      (debitPrefix (6+4*peelCharge 14 P.length) Q) := by
  let c := 6+4*peelCharge 14 P.length
  have E : c+2=16*4^(j+13) := by
    have N : 1≤(4:Nat)^P.length := Nat.one_le_pow _ _ (by decide)
    dsimp only [c]
    rw [peelCharge_formula,←show P.length+1=j+13 by omega,Nat.pow_succ]
    omega
  have P13 : 1≤(4:Nat)^(j+13) := Nat.one_le_pow _ _ (by decide)
  have M : c%2=0 := by dsimp only [c]; omega
  have K : (48*4^(j+13)-28)+c+2=64*4^(j+13)-28 := by omega
  have U := h452DebitPrefixBudgetGeometric c (48*4^(j+13)-28) Q M (by rwa [K])
  exact dTwoFloorDepositBudgetMono (by omega) _ U
#print axioms h452FirstPeelRightGuardFromRaw32
end
end BB6.H452
