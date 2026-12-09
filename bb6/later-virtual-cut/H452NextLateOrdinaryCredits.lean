import H452NextLateDonorBalances
import H452QuarterMargin
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2400000

/-- At the same right-aligned depth d, the ordinary recurrence uses
    price 4^(d+1), not 4^d. The guarded debit is 14*4^d+2;
    the conservative f=28 test is 19*4^d+2. -/
theorem h452OrdinaryRightAlignedDepth (d w : Nat) :
    (7*(4^(d+1):Nat)/2+2≤w ↔ 14*4^d+2≤w) ∧
    (19*(4^(d+1):Nat)+8≤4*w ↔ 19*4^d+2≤w) := by
  rw [Nat.pow_succ]
  omega

/-- The newer exposed source retains its physical depth. Its first
    corridor read loses at most 16 units in q-scale, and the composed
    strip plus repair loses another 80 units. -/
theorem h452NewExposedRetainedWidth (q p c w u : Nat)
    (First : p-(16*4^q-2)≤c)
    (Strip : 2*u+2=c-(32*4^q+1))
    (Fund : 48*4^q≤2*u+2)
    (Out : w=2*u+4-48*4^q) :
    p+3+176*4^q-17*4^(q+2)≤w := by
  rw [Nat.pow_add,show (4:Nat)^2=16 by decide]
  have P : 1≤(4:Nat)^q := Nat.one_le_pow _ _ (by decide)
  omega

/-- At the original marked input, 31 quarter credits suffice for one
    ordinary debit on such a newer word after repair, and 36 suffice
    for the conservative guard. The marked-input quarter convention
    is at d+1, the same price used by the ordinary recurrence. -/
theorem h452NewExposedNextOrdinary (q p w : Nat)
    (Drift : p+3+176*4^q-17*4^(q+2)≤w) :
    (h452QuarterCredit 31 (q+3) (p+3+176*4^q) → 224*4^q+2≤w) ∧
    (h452QuarterCredit 36 (q+3) (p+3+176*4^q) → 304*4^q+2≤w) := by
  have E : q+3=(q+2)+1 := by omega
  rw [E,h452QuarterCreditAtPositiveDepth _ _ _ (by decide),h452QuarterCreditAtPositiveDepth _ _ _ (by decide)]
  rw [Nat.pow_add,show (4:Nat)^2=16 by decide] at Drift ⊢
  omega

/-- The last two exposed words instead move one depth toward the
    bottom. Their older source uses a different original baseline. -/
theorem h452OldExposedShiftedWidth (q p c w u : Nat)
    (First : p-32*4^q≤c)
    (Strip : 2*u+2=c-(32*4^q+1))
    (Fund : 48*4^q≤2*u+2)
    (Out : w=2*u+4-48*4^q) :
    p+3+704*4^q-(51*4^(q+2)+2)≤w := by
  rw [Nat.pow_add,show (4:Nat)^2=16 by decide]
  omega

theorem h452OldExposedNextOrdinary (q p w : Nat)
    (Drift : p+3+704*4^q-(51*4^(q+2)+2)≤w) :
    (h452QuarterCredit 17 (q+4) (p+3+704*4^q) → 224*4^q+2≤w) ∧
    (h452QuarterCredit 18 (q+4) (p+3+704*4^q) → 304*4^q+2≤w) := by
  have E : q+4=(q+3)+1 := by omega
  rw [E,h452QuarterCreditAtPositiveDepth _ _ _ (by decide),h452QuarterCreditAtPositiveDepth _ _ _ (by decide)]
  rw [Nat.pow_add,show (4:Nat)^2=16 by decide] at Drift
  rw [Nat.pow_add,show (4:Nat)^3=64 by decide]
  have P : 1≤(4:Nat)^q := Nat.one_le_pow _ _ (by decide)
  omega

/-- The factor-of-four distinction is substantive. The currently
    available source-width inequality alone permits a newer source
    with 22 credits whose output misses the next conservative guard. -/
theorem h452New22NotEnoughForGuard (q : Nat) :
    let source := 352*4^q+2
    let out := source-17*4^(q+2)
    h452QuarterCredit 22 (q+3) source ∧ ¬(304*4^q+2≤out) := by
  intro source out
  have E : q+3=(q+2)+1 := by omega
  rw [E,h452QuarterCreditAtPositiveDepth _ _ _ (by decide)]
  dsimp only [source,out]
  rw [Nat.pow_add,show (4:Nat)^2=16 by decide]
  have Pos : 1≤(4:Nat)^q := Nat.one_le_pow _ _ (by decide)
  omega

/-- The actual donor readout gives the exposed-width formula used
    above. Read a nonlast word in the entire incoming right bank and
    translate its position into the reverse outgoing vector. -/
theorem h452ExposedPhysicalDonorReadout
    (j i : Nat) (D V R U : List Nat)
    (J : 2≤j) (LD : D.length=j-2) (LV : V.length=15)
    (RN : R≠[]) (I : i<15)
    (B : ClockBudget (192*4^(D.length+1)-4) (V++R))
    (Paid : ∀ i (I : i<D.length), D[i]%2=1 ∧ 192*4^(i+1)-3≤D[i])
    (Read : V[i]?.getD 0+1=2*U[364-i]?.getD 0+4-4*4^i)
    (Fund : 48*4^(j+i)≤2*U[364-i]?.getD 0+2) :
    let Q := sweepOlderPrefix 252 (h452Normalize33Age 0 D)++
      clockSweep (64*4^(D.length+1)-4) (V++R)
    let M := (Q.reverse.map (fun x => (x-3)/2)).drop 1
    let Out := h452LateDebitWithCredit 1 256 M
    2*(Out[(V++R).length-2-i]?.getD 0)+2=
      2*U[364-i]?.getD 0+4-48*4^(j+i) := by
  intro Q M Out
  have LR : 1≤R.length := by
    have H : R.length≠0 := by intro E; exact RN (List.length_eq_zero_iff.mp E)
    omega
  have H := h452LateDonorColumnPhysical D (V++R) (by intro Z; have L := congrArg List.length Z; simp [LV] at L) B Paid
    (D.length+i) (by rw [List.length_append,LV]; omega)
  change 2*Out[D.length+(V++R).length-2-(D.length+i)]?.getD 0+2=
      (if D.length+i<D.length then D[D.length+i]?.getD 0+1-(768*4^(D.length+i)-4)
       else (V++R)[D.length+i-D.length]?.getD 0+1-(192*4^(D.length+1)-4)*4^(D.length+i-D.length)) at H
  rw [ite_eq_right (by omega),show D.length+(V++R).length-2-(D.length+i)=(V++R).length-2-i by omega,
    Nat.add_sub_cancel_left,List.getElem?_append_left (by omega : i<V.length),Read] at H
  have A : (192:Nat)*4^(D.length+1)*4^i=48*4^(j+i) := by
    rw [LD,show j-2+1=j-1 by omega,Nat.mul_assoc,←Nat.pow_add,
      show j+i=(j-1+i)+1 by omega,Nat.pow_succ]
    omega
  rw [Nat.sub_mul,A,Nat.sub_sub] at H
  rw [show (V++R).length-(2+i)=(V++R).length-2-i by omega] at H
  have Mon : (4:Nat)^i≤4^(j+i) := Nat.pow_le_pow_right (by decide) (by omega)
  have P : 1≤(4:Nat)^(j+i) := Nat.one_le_pow _ _ (by decide)
  omega

def H452LateExposedDonorReads (j : Nat) (U : List Nat)
    (X : H452Normalize33Tape) (W : List Nat) : Prop :=
  let R := (2*X.p+13)::X.R
  let D := (h452Normalize33Writes X.a X.b X.c X.d W).reverse
  let Q := sweepOlderPrefix 252 (h452Normalize33Age 0 D)++
    clockSweep (64*4^(D.length+1)-4) R
  let M := (Q.reverse.map (fun x => (x-3)/2)).drop 1
  let Out := h452LateDebitWithCredit 1 256 M
  ∀ i : Nat, i<15 → 2*(Out[R.length-2-i]?.getD 0)+2=
    2*U[364-i]?.getD 0+4-48*4^(j+i)

#print axioms h452OrdinaryRightAlignedDepth
#print axioms h452NewExposedRetainedWidth
#print axioms h452NewExposedNextOrdinary
#print axioms h452OldExposedShiftedWidth
#print axioms h452OldExposedNextOrdinary
#print axioms h452New22NotEnoughForGuard
#print axioms h452ExposedPhysicalDonorReadout
end BB6.H452
