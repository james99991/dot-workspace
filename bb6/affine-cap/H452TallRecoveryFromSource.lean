import H452TallThinRecoveryTurns

namespace BB6.H452

/-! Prepay the recovery cases on the original right tape. The address
of the verified descent is retained, so no prepared intermediate
clock or arbitrary replacement of the right budget is allowed. -/
theorem h452TallRecoverySourceRead (ds : List Nat) (p q : TallCutEntry)
    (h w c : Nat) (R : List Nat)
    (O : ClockBudget 0 (p.head::p.rails))
    (Run : h452TallRunMixed ds p=some q)
    (Rest : (p.head::p.rails).drop ds.length=h::w::c::R) :
    let a := h452TallChildAddress ds
    let V := clockSweep (64*a) (c::R)
    q.head=h-4*a ∧ q.rails=(w-16*a)::V ∧ (w-16*a)%2=1 ∧
      ∀ b, ClockBudget b V ↔ ClockBudget (64*a+b) (c::R) := by
  dsimp only
  let a := h452TallChildAddress ds
  have B := h452TallMixedPrepaid ds p q O Run
  have E := h452TallMixedRight ds p q Run
  rw [Rest] at B E
  change ClockBudget (4*a) (h::w::c::R) at B
  change q.head::q.rails=(h-4*a)::(w-(4*(4*a)))::clockSweep (4*(4*(4*a))) (c::R) at E
  have Eq0 : 4*(4*a)=16*a := by omega
  have Eq1 : 4*(4*(4*a))=64*a := by omega
  rw [Eq1,Eq0] at E
  obtain ⟨H,T⟩ := List.cons.inj E
  have J : ClockBudget (16*a) (w::c::R) := by rw [←Eq0]; exact B.2.2
  have K : ClockBudget (64*a) (c::R) := by rw [←Eq1]; exact B.2.2.2.2
  have Odd : (w-16*a)%2=1 := by have P := J.2.1; have W := J.1; omega
  exact ⟨H,T,Odd,fun b => h452ClockBudgetSweepIffAdd _ _ _ (by omega) K⟩

/-- The selected source rail predicts W2 versus W4 without replay:
the paid descent subtracts a multiple of four and exhausts its capacity. -/
theorem h452TallFirstUnpaidSourceResidue (ds : List Nat) (p q : TallCutEntry)
    (h c : Nat) (R : List Nat)
    (O : ClockBudget 0 (p.head::p.rails))
    (Run : h452TallRunMixed ds p=some q)
    (Rest : (p.head::p.rails).drop ds.length=h::c::R)
    (Thin : q.head=1 ∨ q.head=3) :
    h452TallChildAddress ds=h452RailCapacity h ∧ q.head=h%4 := by
  have B := h452TallMixedPrepaid ds p q O Run
  have E := h452TallMixedRight ds p q Run
  rw [Rest] at B E
  let a := h452TallChildAddress ds
  have Paid : 4*a+1≤h := B.2.1
  change q.head::q.rails=(h-4*a)::clockSweep (4*(4*a)) (c::R) at E
  have Q : q.head=h-4*a := (List.cons.inj E).1
  change a=h452RailCapacity h ∧ q.head=h%4
  unfold h452RailCapacity
  rcases Thin with H|H <;> omega

private theorem recoverySweepCons (d c : Nat) (R : List Nat) :
    ∃ x S, clockSweep d (c::R)=x::S ∧ S.length=R.length := by
  have L := clockSweep_length d (c::R)
  cases E : clockSweep d (c::R) with
  | nil => simp [E] at L
  | cons x S =>
    rw [E] at L
    exact ⟨x,S,rfl,by simpa using L⟩

/-- Exact third recovered core on the W2 branch, guarded entirely by
three original-source checks once the mixed address is known. -/
theorem h452TallW2BurstFromSource (ds : List Nat) (p q : TallCutEntry)
    (h w c : Nat) (R : List Nat)
    (O : ClockBudget 0 (p.head::p.rails))
    (Run : h452TallRunMixed ds p=some q)
    (Rest : (p.head::p.rails).drop ds.length=h::w::c::R)
    (ThinRail : h=4*h452TallChildAddress ds+1)
    (Next : 16*h452TallChildAddress ds+7≤w)
    (Budget : ClockBudget (64*h452TallChildAddress ds+24) (c::R))
    (Machine : MacroAt p.time p.config) :
    let a := h452TallChildAddress ds
    ∃ e U, clockSweep 4 ((w-16*a-2)::clockSweep (64*a+8) (c::R))=e::U ∧
      MacroAt (q.time+39+2*coreCount R.length+coreCount (R.length+1))
        ⟨.mBR,(.O,1)::(.W,q.a+3)::q.suffix,(.W,e+1)::corePack U⟩ := by
  dsimp only
  let a := h452TallChildAddress ds
  obtain ⟨W,T,Parity,Pay⟩ := h452TallRecoverySourceRead ds p q h w c R O Run Rest
  obtain ⟨d,S,E,Len⟩ := recoverySweepCons (64*a) c R
  change ClockBudget (64*a+24) (c::R) at Budget
  have B := (Pay 24).mpr Budget
  change ClockBudget 24 (clockSweep (64*a) (c::R)) at B
  rw [E] at B
  have Thin : q.head=1 := by omega
  have Remainder : q.rails=(w-16*a)::d::S := by
    change q.rails=(w-16*a)::clockSweep (64*a) (c::R) at T
    simpa only [E] using T
  have K := h452TallRunMixed_sound ds p q Run Machine
  have K' : MacroAt q.time
      ⟨.mBR,(.O,2)::(.W,q.a+2)::q.suffix,
        (.O,0)::(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,w-16*a)::(.O,1)::(.W,d)::corePack S⟩ := by
    simpa only [Thin,Remainder,TallCutEntry.config,corePack] using K
  have H' : 7≤w-16*a ∧ (w-16*a)%2=1 := ⟨by omega,Parity⟩
  obtain ⟨e,U,EU,G⟩ := h452TallW2ThirdRecoveredCore S q.suffix H' B K'
  have Sum : q.a+2+1=q.a+3 := by omega
  refine ⟨e,U,?_,by simpa only [Len,Sum] using G⟩
  change clockSweep 4 ((w-16*a-2)::clockSweep (64*a+8) (c::R))=e::U
  rwa [←clockSweep_add,E]

/-- On the W4 branch the new turn preserves the number of right
rails. Only twelve extra credits are needed on the original suffix. -/
theorem h452TallW4BurstFromSource (ds : List Nat) (p q : TallCutEntry)
    (h w c : Nat) (R : List Nat)
    (O : ClockBudget 0 (p.head::p.rails))
    (Run : h452TallRunMixed ds p=some q)
    (Rest : (p.head::p.rails).drop ds.length=h::w::c::R)
    (ThinRail : h=4*h452TallChildAddress ds+3)
    (Next : 16*h452TallChildAddress ds+5≤w)
    (Budget : ClockBudget (64*h452TallChildAddress ds+12) (c::R))
    (Machine : MacroAt p.time p.config) :
    let a := h452TallChildAddress ds
    ∃ e U, clockSweep (64*a+12) (c::R)=e::U ∧
      MacroAt (q.time+46+3*coreCount R.length)
        ⟨.mBR,(.O,1)::(.W,w-16*a-3)::(.O,1)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,q.a+2)::q.suffix,
          (.W,e+1)::corePack U⟩ := by
  dsimp only
  let a := h452TallChildAddress ds
  obtain ⟨W,T,Parity,Pay⟩ := h452TallRecoverySourceRead ds p q h w c R O Run Rest
  obtain ⟨d,S,E,Len⟩ := recoverySweepCons (64*a) c R
  change ClockBudget (64*a+12) (c::R) at Budget
  have B := (Pay 12).mpr Budget
  change ClockBudget 12 (clockSweep (64*a) (c::R)) at B
  rw [E] at B
  have Thin : q.head=3 := by omega
  have Remainder : q.rails=(w-16*a)::d::S := by
    change q.rails=(w-16*a)::clockSweep (64*a) (c::R) at T
    simpa only [E] using T
  have K := h452TallRunMixed_sound ds p q Run Machine
  have K' : MacroAt q.time
      ⟨.mBR,(.O,2)::(.W,q.a+2)::q.suffix,
        (.O,0)::(.Z,0)::(.O,0)::(.W,3)::(.O,1)::(.W,w-16*a)::(.O,1)::(.W,d)::corePack S⟩ := by
    simpa only [Thin,Remainder,TallCutEntry.config,corePack] using K
  have H' : 5≤w-16*a ∧ (w-16*a)%2=1 := ⟨by omega,Parity⟩
  obtain ⟨e,U,EU,G⟩ := h452TallW4ThirdRecoveredCore S q.suffix H' B K'
  refine ⟨e,U,?_,by simpa only [Len] using G⟩
  change clockSweep (64*a+12) (c::R)=e::U
  rwa [←clockSweep_add,E]

#print axioms h452TallRecoverySourceRead
#print axioms h452TallFirstUnpaidSourceResidue
#print axioms h452TallW2BurstFromSource
#print axioms h452TallW4BurstFromSource
end BB6.H452
