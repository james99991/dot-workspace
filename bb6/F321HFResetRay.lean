import F321HFInterval
namespace BB6.F321

/-- On a reset ray with fixed d, T always has slope 1 in A0.
The other affine slope changes by 2h-1 (High) or 4h (Far). -/
structure HFResetRay where
  offset : Int
  slope : Int
  debit : Int

def HFResetRay.read (s : HFResetRay) (A0 : Int) : Int × Int :=
  (A0+s.offset,s.slope*A0-s.debit)

def HFResetRay.next (s : HFResetRay) : HFBlock → HFResetRay
  | .high => ⟨s.offset+1, 2*s.slope-1, 2*s.debit+s.offset⟩
  | .far => ⟨s.offset+6, 4*s.slope, 4*s.debit⟩

def HFResetRay.blocks (s : HFResetRay) (bs : List HFBlock) : HFResetRay :=
  bs.foldl HFResetRay.next s

def HFResetRay.permits (s : HFResetRay) (A0 : Int) : HFBlock → Prop
  | .high => 2*s.debit+s.offset+2 ≤ (2*s.slope-1)*A0
  | .far => (4*s.slope-1)*A0 ≤ 4*s.debit+s.offset+3

theorem hfResetRayGuard (s : HFResetRay) (A0 : Int) (b : HFBlock) :
    s.permits A0 b ↔
      (HFLedger.mk (A0+s.offset) s.slope s.debit).permits A0 b := by
  cases b with
  | high =>
    rw [hfHighBound]
    simp only [HFResetRay.permits, Int.sub_mul, Int.one_mul]
    omega
  | far =>
    rw [hfFarBound]
    simp only [HFResetRay.permits, Int.sub_mul, Int.one_mul]
    omega

theorem hfResetRayNext (s : HFResetRay) (A0 : Int) (b : HFBlock) :
    (s.next b).read A0 =
      (match b with
       | .high => bitStep true (s.read A0)
       | .far => bitStep false (bitStep false (s.read A0))) := by
  cases b <;> simp only [HFResetRay.next,HFResetRay.read,bitStep,Prod.mk.injEq,
    Int.mul_sub,Int.sub_mul,Int.one_mul,Int.mul_assoc, if_true,Bool.false_eq_true,if_false] <;> omega

theorem hfResetRaySlope (s : HFResetRay) (bs : List HFBlock) (S : 1≤s.slope) :
    1≤(s.blocks bs).slope := by
  induction bs generalizing s with
  | nil => exact S
  | cons b bs ih =>
    apply ih
    cases b <;> simp [HFResetRay.next] <;> omega

theorem hfResetRayGate (s : HFResetRay) (A0 : Int) :
    2*(s.read A0).2 = (s.read A0).1+1 ↔
      (2*s.slope-1)*A0=s.offset+1+2*s.debit := by
  simp only [HFResetRay.read,Int.mul_sub,Int.sub_mul,Int.one_mul,Int.mul_assoc]
  omega

/-- A fixed real word ending in the gate has at most one possible
starting A0 per reset ray, even before checking its guards. -/
theorem hfResetRayTerminalUnique (s : HFResetRay) (bs : List HFBlock) (S : 1≤s.slope)
    (x y : Int) (X : 2*((s.blocks bs).read x).2=((s.blocks bs).read x).1+1)
    (Y : 2*((s.blocks bs).read y).2=((s.blocks bs).read y).1+1) : x=y := by
  rw [hfResetRayGate] at X Y
  have E := hfResetRaySlope s bs S
  have C : 0<2*(s.blocks bs).slope-1 := by omega
  exact Int.eq_of_mul_eq_mul_left (by omega : 2*(s.blocks bs).slope-1≠0) (X.trans Y.symm)

theorem hfEqualResetCanReachGate :
    step 10 10 = some (24,1) ∧ run 2 (24,1)=some (14,13) ∧ step 14 13=none := by decide

theorem hfMiddleResetCanReachGate :
    step 16 18 = some (70,2) ∧ run 3 (70,2)=some (38,37) ∧ step 38 37=none := by decide

theorem hfEqualResetCanReachGateWithMixedWord :
    step 30 30 = some (64,1) ∧ run 4 (64,1)=some (8,61) ∧
      step 8 61=some (38,37) ∧ step 38 37=none := by decide

#print axioms hfEqualResetCanReachGateWithMixedWord
#print axioms hfResetRayGuard
#print axioms hfResetRayNext
#print axioms hfResetRayTerminalUnique
#print axioms hfEqualResetCanReachGate
#print axioms hfMiddleResetCanReachGate
end BB6.F321
