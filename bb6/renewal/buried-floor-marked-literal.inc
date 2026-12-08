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
