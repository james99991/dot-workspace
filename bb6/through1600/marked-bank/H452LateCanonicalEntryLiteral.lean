import CanonicalRenewal
namespace BB6.H452
set_option maxHeartbeats 1500000

private theorem aOverEvenWord (u : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mAR,(.O,0)::(.W,0)::L,(.W,2*u)::(.Z,0)::R⟩ =
      some ⟨.mBR,(.W,2*u+1)::L,(.O,0)::(.Z,0)::R⟩ := by
  have E : (2*u)%2=0 := by omega
  have D : (2*u)/2=u := by omega
  have Push (v : Nat) : pushWL v ((.W,1)::L) = (.W,v+1)::L := by
    cases v <;> simp [pushWL,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  have K := Push (2*u)
  simp only [stepMacro,E,D,Nat.reduceBEq,ite_true,pushOL,pushZ1L,show pushWL 1 ((.W,0)::L) = (.W,1)::L by rfl,K,pushOR]

theorem h452LateCanonicalEntryLit0 {n : Nat} (a b c p : Nat) (L : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mEL,(.O,2)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.W,1)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,9)::[]⟩) : MacroAt (n+11) ⟨.mBR,(.O,2)::(.W,2*p+5)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,9)::[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.W,1)::(.O,1)::(.W,2*p+5)::(.O,1)::(.W,9)::[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,1)::(.W,2*p+5)::(.O,1)::(.W,9)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.Z,0)::(.O,0)::(.W,2*p+5)::(.O,1)::(.W,9)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+5)::(.O,1)::(.W,9)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,0)::(.W,2*p+5)::(.O,1)::(.W,9)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.Z,0)::(.W,2*p+5)::(.O,1)::(.W,9)::[]⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,0)::(.Z,0)::(.W,2*p+5)::(.O,1)::(.W,9)::[]⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.W,2*p+5)::(.O,1)::(.W,9)::[]⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mAR,(.O,0)::(.W,2*p+6)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,1)::(.W,9)::[]⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mFL,(.O,0)::(.W,2*p+6)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.Z,0)::(.O,0)::(.W,9)::[]⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,2)::(.W,2*p+5)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,9)::[]⟩ := .next H10 (by core_step)
  exact H11
#print axioms h452LateCanonicalEntryLit0
theorem h452LateCanonicalEntryLit1 {n : Nat} (a b c p : Nat) (L : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*p+4)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.W,14)::[]⟩) : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*p+4)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,13)::[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*p+4)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,2)::(.W,13)::[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*p+4)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.W,0)::(.O,1)::(.W,13)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.W,2*p+5)::(.O,1)::(.W,13)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.W,2*p+5)::(.O,1)::(.W,13)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*p+5)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,1)::(.W,13)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*p+5)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.Z,0)::(.O,0)::(.W,13)::[]⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*p+4)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,13)::[]⟩ := .next H6 (by core_step)
  exact H7
#print axioms h452LateCanonicalEntryLit1
theorem h452LateCanonicalEntryLit2 {n : Nat} (a b c p : Nat) (L : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*p+3)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.W,18)::[]⟩) : MacroAt (n+24) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+3)::(.O,1)::(.W,17)::[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*p+3)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,2)::(.W,17)::[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*p+3)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.W,0)::(.O,1)::(.W,17)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.W,2*p+4)::(.O,1)::(.W,17)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,0)::(.W,2*p+4)::(.O,1)::(.W,17)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,0)::(.W,2*p+4)::(.O,1)::(.W,17)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.Z,0)::(.W,2*p+4)::(.O,1)::(.W,17)::[]⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,1)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*p+4)::(.O,1)::(.W,17)::[]⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,0)::(.Z,0)::(.W,2*p+4)::(.O,1)::(.W,17)::[]⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.Z,1)::(.W,2*p+4)::(.O,1)::(.W,17)::[]⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,2)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,0)::(.Z,1)::(.W,2*p+4)::(.O,1)::(.W,17)::[]⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.W,2*p+4)::(.O,1)::(.W,17)::[]⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,2)::(.W,2*p+3)::(.O,1)::(.W,17)::[]⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.W,0)::(.O,1)::(.W,2*p+3)::(.O,1)::(.W,17)::[]⟩ := .next H12 (by core_step)
  have H14 : MacroAt (n+14) ⟨.mEL,(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.W,1)::(.O,1)::(.W,2*p+3)::(.O,1)::(.W,17)::[]⟩ := .next H13 (by core_step)
  have H15 : MacroAt (n+15) ⟨.mEL,(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.W,2*a+2)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*p+3)::(.O,1)::(.W,17)::[]⟩ := .next H14 (by core_step)
  have H16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.O,0)::(.W,2*a+2)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*p+3)::(.O,1)::(.W,17)::[]⟩ := .next H15 (by core_step)
  have H17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,(.Z,0)::(.W,2*a+2)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*p+3)::(.O,1)::(.W,17)::[]⟩ := .next H16 (by core_step)
  have H18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::L,(.O,0)::(.Z,0)::(.W,2*a+2)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*p+3)::(.O,1)::(.W,17)::[]⟩ := .next H17 (by core_step)
  have H19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::L,(.W,2*a+2)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*p+3)::(.O,1)::(.W,17)::[]⟩ := .next H18 (by core_step)
  have H20 : MacroAt (n+20) ⟨.mBR,(.W,2*a+3)::(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::L,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*p+3)::(.O,1)::(.W,17)::[]⟩ := .next H19 (by simpa only [show 2*(a+1)=2*a+2 by omega] using aOverEvenWord (a+1) _ _)
  have H21 : MacroAt (n+21) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+3)::(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::L,(.W,1)::(.O,1)::(.W,2*p+3)::(.O,1)::(.W,17)::[]⟩ := .next H20 (by core_step)
  have H22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a+3)::(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::L,(.O,1)::(.W,2*p+3)::(.O,1)::(.W,17)::[]⟩ := .next H21 (by core_step)
  have H23 : MacroAt (n+23) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a+3)::(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::L,(.Z,0)::(.O,0)::(.W,2*p+3)::(.O,1)::(.W,17)::[]⟩ := .next H22 (by core_step)
  have H24 : MacroAt (n+24) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+3)::(.O,1)::(.W,17)::[]⟩ := .next H23 (by core_step)
  exact H24
#print axioms h452LateCanonicalEntryLit2
theorem h452LateCanonicalEntryLit3 {n : Nat} (a b c p : Nat) (L : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+4)::(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::L,(.W,2*p+2)::(.O,1)::(.W,25)::[]⟩) : MacroAt (n+13) ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,1)::(.W,25)::[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+4)::(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::L,(.O,2)::(.W,2*p+1)::(.O,1)::(.W,25)::[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+4)::(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::L,(.W,0)::(.O,1)::(.W,2*p+1)::(.O,1)::(.W,25)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::L,(.W,2*a+5)::(.O,1)::(.W,2*p+1)::(.O,1)::(.W,25)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mEL,(.Z,1)::(.W,2*c+1)::L,(.W,2*b)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::(.O,1)::(.W,25)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*c+1)::L,(.O,0)::(.W,2*b)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::(.O,1)::(.W,25)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*c+1)::L,(.Z,0)::(.W,2*b)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::(.O,1)::(.W,25)::[]⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*c)::L,(.O,0)::(.Z,0)::(.W,2*b)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::(.O,1)::(.W,25)::[]⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*c)::L,(.W,2*b)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::(.O,1)::(.W,25)::[]⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mBR,(.W,2*b+1)::(.O,0)::(.W,2*c)::L,(.O,0)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::(.O,1)::(.W,25)::[]⟩ := .next H8 (aOverEvenWord b _ _)
  have H10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::L,(.W,2*a+5)::(.O,1)::(.W,2*p+1)::(.O,1)::(.W,25)::[]⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,2*a+5)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::L,(.O,1)::(.W,2*p+1)::(.O,1)::(.W,25)::[]⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mFL,(.O,0)::(.W,2*a+5)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::L,(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,1)::(.W,25)::[]⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,1)::(.W,25)::[]⟩ := .next H12 (by core_step)
  exact H13
#print axioms h452LateCanonicalEntryLit3
end BB6.H452
