import F321HFReverseGeometry

set_option maxHeartbeats 450000
namespace BB6.F321

/-- Center the accumulated constant at the current, rather than
the final, mass. The signed error beta−alpha·sigma always lies
between −delta and 2delta. -/
def HFReverseOffset (l : HFReverseLedger) : Prop :=
  l.alpha*l.sigma≤l.beta+l.delta ∧ l.beta≤l.alpha*l.sigma+2*l.delta

private theorem highPowerLinear (n : Nat) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

private theorem farPowerLinear (n : Nat) : 1+3*n≤4^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_add]
    omega

private theorem highOffset (l : HFReverseLedger) (n : Nat)
    (bounds : HFReverseBounds l) (offset : HFReverseOffset l) :
    HFReverseOffset (hfReversePush l (.high n)) := by
  have E : l.alpha≤l.delta := by have H := bounds.1; omega
  have N := Nat.mul_le_mul_right n E
  rw [Nat.mul_comm l.delta n] at N
  have Q := Nat.mul_le_mul_right l.delta (highPowerLinear n)
  rw [Nat.add_mul,Nat.one_mul] at Q
  have P := Nat.mul_le_mul_right l.delta (show 1≤2^n from Nat.pow_pos (by decide))
  rw [Nat.one_mul] at P
  change l.alpha*(l.sigma+n)≤l.beta+2^n*l.delta ∧
    l.beta≤l.alpha*(l.sigma+n)+2*(2^n*l.delta)
  rw [Nat.mul_add l.alpha l.sigma n]
  obtain ⟨L,R⟩ := offset
  omega

private theorem farOffset (l : HFReverseLedger) (n : Nat)
    (bounds : HFReverseBounds l) (offset : HFReverseOffset l) :
    HFReverseOffset (hfReversePush l (.far n)) := by
  let f : Nat := 4^n
  let a := l.alpha+l.delta*(f-1)
  let b := l.beta+l.delta*((f-1)*l.sigma+6*n*f)
  have f1 : 1≤f := Nat.pow_pos (by decide)
  have E := Nat.sub_add_cancel f1
  have M : b+l.alpha*l.sigma+6*n*l.alpha =
      a*(l.sigma+6*n)+l.beta+6*n*l.delta := by
    dsimp [a,b]
    grind
  have A : l.alpha≤l.delta := by have H := bounds.1; omega
  have T := Nat.mul_le_mul_left (6*n) A
  have P := Nat.mul_le_mul_right l.delta f1
  rw [Nat.one_mul] at P
  have Q := Nat.mul_le_mul_right (2*l.delta) (farPowerLinear n)
  rw [Nat.add_mul,Nat.one_mul] at Q
  have Q' : 2*l.delta+6*n*l.delta≤2*(f*l.delta) := by
    have X : (3*n)*(2*l.delta)=6*n*l.delta := by
      calc
        _ = (3*2)*n*l.delta := by ac_rfl
        _ = _ := rfl
    have Y : 4^n*(2*l.delta)=2*(f*l.delta) := by
      change f*(2*l.delta)=2*(f*l.delta)
      ac_rfl
    rwa [X,Y] at Q
  change a*(l.sigma+6*n)≤b+f*l.delta ∧ b≤a*(l.sigma+6*n)+2*(f*l.delta)
  obtain ⟨Lo,Hi⟩ := offset
  omega

private theorem hfOffsetAux (bs : List HFBlock) (l : HFReverseLedger)
    (bounds : HFReverseBounds l) (offset : HFReverseOffset l) :
    HFReverseOffset (bs.foldl hfReversePush l) := by
  induction bs generalizing l with
  | nil => exact offset
  | cons a rest ih =>
    rw [List.foldl_cons]
    apply ih _ (hfReversePushBounds l a bounds)
    cases a with
    | high n => exact highOffset l n bounds offset
    | far n => exact farOffset l n bounds offset

theorem hfReverseOffset (bs : List HFBlock) :
    HFReverseOffset (hfReverseFold bs) :=
  hfOffsetAux bs hfReverseSeed (by unfold HFReverseBounds hfReverseSeed; decide)
    (by unfold HFReverseOffset hfReverseSeed; decide)

/-- Every guarded reverse word has a uniform error of two counter
units below and one above the centered linear expression.
No total-mass guard is needed for this estimate. -/
theorem hfReverseCenteredEnvelope {bs : List HFBlock} {s t : Nat × Nat}
    (R : HFReverseRun bs t s) :
    let l := hfReverseFold bs
    hfD t+l.alpha*hfSum s≤l.delta*(hfD s+2) ∧
      l.delta*hfD s≤hfD t+l.alpha*hfSum s+l.delta := by
  let l := hfReverseFold bs
  obtain ⟨M,E⟩ := hfReverseFoldSound R
  change hfSum s+l.sigma=hfSum t at M
  change l.delta*hfD s+l.beta=hfD t+l.alpha*hfSum t at E
  rw [←M,Nat.mul_add l.alpha (hfSum s) l.sigma] at E
  obtain ⟨Lo,Hi⟩ := hfReverseOffset bs
  change l.alpha*l.sigma≤l.beta+l.delta at Lo
  change l.beta≤l.alpha*l.sigma+2*l.delta at Hi
  change hfD t+l.alpha*hfSum s≤l.delta*(hfD s+2) ∧
    l.delta*hfD s≤hfD t+l.alpha*hfSum s+l.delta
  rw [Nat.mul_add l.delta (hfD s) 2,Nat.mul_comm l.delta 2]
  omega

#print axioms hfReverseOffset
#print axioms hfReverseCenteredEnvelope
end BB6.F321
