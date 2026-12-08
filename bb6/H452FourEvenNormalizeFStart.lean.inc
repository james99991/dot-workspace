section
/-- The first normalization F-four repeat pays down the fourth
right rail to stored width 11. The failed next repeat guard does
not imply that the machine halts. -/
theorem h452NormalizeFirstFourBill (a b c : Nat) (R : List Nat) (N : R≠[]) :
    clockSweep 43596 (a::b::c::2790155::R)=
      (a-43596)::(b-174384)::(c-697536)::11::clockSweep 11160576 R ∧
    ¬ClockBudget 43602 (a::b::c::2790155::R) := by
  cases R with
  | nil => exact (N rfl).elim
  | cons h R =>
    refine ⟨rfl,?_⟩
    intro B
    have H := B.2.2.2.2.2.2.2.1
    have J : ¬(4*(4*(4*43602)))+1≤2790155 := by decide
    exact J H

theorem bH452NormalizeFirstFour {n : Nat} (p a b c : Nat) (R : List Nat)
    (T : List (TokL × Nat)) (N : R≠[])
    (B : ClockBudget 43596 (a::b::c::2790155::R))
    (H : MacroAt n ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+14532)::T,
      (.Z,0)::(.O,0)::(.W,a)::corePack (b::c::2790155::R)⟩) :
    MacroAt (n+7266*fFourCount (R.length+2))
      ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p)::T,
        (.Z,0)::(.O,0)::(.W,a-43596)::corePack ((b-174384)::(c-697536)::11::clockSweep 11160576 R)⟩ := by
  obtain ⟨d,e,V,J,Q,_⟩ := fFourRepeat 7266 p a b (c::2790155::R) T B H
  have E := (h452NormalizeFirstFourBill a b c R N).1
  change clockSweep 43596 (a::b::c::2790155::R)=d::e::V at J
  rw [E] at J
  obtain ⟨I,K⟩ := List.cons.inj J
  subst d
  obtain ⟨I,K⟩ := List.cons.inj K
  subst e V
  exact Q
#print axioms h452NormalizeFirstFourBill
#print axioms bH452NormalizeFirstFour
end
