import H452NextLateExposedSource
import H452QuarterMargin
import H452QuarterRawMargin
import H452NextLateStripLeftLedger
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem h452ExposedNewFirstCutFromRaw (j f : Nat) (P A cS : List Nat)
    (J : 2≤j) (LP : P.length=j+12)
    (E : A=((2*f+1)-2)::debitPrefix 14 P)
    (Read : ∀ i : Nat, j-2≤i → i≤j+12 → A[i]?.getD 0-12*4^i≤cS[i]?.getD 0) :
    ∀ i : Nat, i<13 → P[j+i-1]?.getD 0-(16*4^(j+i)-2)≤cS[j+i]?.getD 0 := by
  intro i I
  let q := j+i
  have K : q-1<P.length := by dsimp [q]; omega
  have K0 : q-1<(debitPrefix 14 P).length := by rwa [h452DebitPrefixLen]
  have e : q=(q-1)+1 := by dsimp [q]; omega
  have D : peelCharge 14 (q-1)=4*4^q-2 := by
    have H := congrArg (fun i : Nat => (4:Nat)^i) e
    change 4^q=4^(q-1)*4 at H
    rw [peelCharge_formula,H]
    omega
  have P0 : 1≤(4:Nat)^q := Nat.one_le_pow _ _ (by decide)
  have R := Read q (by dsimp [q]; omega) (by dsimp [q]; omega)
  rw [E] at R
  have B : (((2*f+1)-2)::debitPrefix 14 P)[q]?.getD 0=(debitPrefix 14 P)[q-1]?.getD 0 := by
    obtain ⟨k,E⟩ := Nat.exists_eq_succ_of_ne_zero (show q≠0 by dsimp [q]; omega)
    rw [E]
    rfl
  rw [B,List.getElem?_eq_getElem K0,Option.getD_some,h452DebitPrefixAt _ _ _ K,D,Nat.sub_sub] at R
  have T : (4*4^q-2)+12*4^q=16*4^q-2 := by omega
  rw [T] at R
  change P[q-1]?.getD 0-(16*4^q-2)≤cS[q]?.getD 0
  simpa only [List.getElem?_eq_getElem K,Option.getD_some] using R

/-- Two source banks fund the exposed strip: raw P loses at most 16
    units before the calibrated cut (with correction +2), whereas the
    first two words of the older bank Q lose at most 32 units. -/
theorem h452ExposedRightFundsFromRaw (j : Nat) (P Q cS A U : List Nat)
    (Cut : ∀ i : Nat, i<15 → A[j+i]?.getD 0=cS[j+i]?.getD 0-28*4^(j+i))
    (NewRead : ∀ i : Nat, i<13 →
      P[j+i-1]?.getD 0-(16*4^(j+i)-2)≤cS[j+i]?.getD 0)
    (OldRead : ∀ r : Nat, r<2 →
      Q[r]?.getD 0-32*4^(j+13+r)≤cS[j+13+r]?.getD 0)
    (NewFunds : ∀ i : Nat, i<13 → 96*4^(j+i)-1≤P[j+i-1]?.getD 0)
    (OldFunds : ∀ r : Nat, r<2 → 128*4^(j+13+r)-1≤Q[r]?.getD 0)
    (Source : H452StripExposedReads j A U) :
    ∀ i : Nat, i<15 → 48*4^(j+i)≤2*U[364-i]?.getD 0+2 := by
  intro i I
  apply (h452StripExposedSourceSharp j A U Source i I).2
  rw [Cut i I]
  have Pos : 1≤(4:Nat)^(j+i) := Nat.one_le_pow _ _ (by decide)
  by_cases L : i<13
  · have R := NewRead i L
    have B := NewFunds i L
    omega
  · let r := i-13
    have E : j+13+r=j+i := by dsimp [r]; omega
    have B := OldFunds r (by dsimp [r]; omega)
    have R := OldRead r (by dsimp [r]; omega)
    rw [E] at B R
    omega

theorem h452ExposedNewRawFundingFromQuarters (j : Nat) (R : List Nat)
    (J : 17≤j) (LR : R.length=j+12)
    (Q : ∀ (i : Nat) (I : i<R.reverse.length), 11≤i →
      h452QuarterCredit 17 (i+4) (44*4^(i+2)+2*R.reverse[i]+2)) :
    ∀ i : Nat, i<13 → 96*4^(j+i)-1≤(R.reverse.map (fun v => 2*v-1))[j+i-1]?.getD 0 := by
  intro i I
  let r := j+i-1
  have K : r<R.reverse.length := by simp [LR,r]; omega
  have Km : r<(R.reverse.map (fun v : Nat => 2*v-1)).length := by simpa only [List.length_map] using K
  have T := Q r K (by dsimp [r]; omega)
  rw [show r+4=(r+3)+1 by omega,h452QuarterCreditAtPositiveDepth _ _ _ (by decide),
    Nat.pow_add,Nat.pow_add,show (4:Nat)^3=64 by decide,show (4:Nat)^2=16 by decide] at T
  have E : j+i=r+1 := by dsimp [r]; omega
  have Pow : (4:Nat)^(j+i)=4^r*4 := by rw [E,Nat.pow_succ]
  change 96*4^(j+i)-1≤(R.reverse.map (fun v => 2*v-1))[r]?.getD 0
  rw [List.getElem?_eq_getElem Km,Option.getD_some,List.getElem_map,Pow]
  omega

/-- The later repair right strip is funded when the original newer
    bank pays the 13 raw tests. The older two tests have already been
    paid by the marked input's older-bank guard. -/
def H452StripRawExposedPays (j : Nat) (P U : List Nat) : Prop :=
  (∀ i : Nat, i<13 → 96*4^(j+i)-1≤P[j+i-1]?.getD 0) →
  ∀ i : Nat, i<15 → 48*4^(j+i)≤2*U[364-i]?.getD 0+2

def H452StripRawTailPays (j g l : Nat) (P U : List Nat) : Prop :=
  (U[j+364]?.getD 0=g-25 ∧ U[j+365]?.getD 0=l-7) ∧
  ((12≤l) → (∀ q : Nat, 11≤q → q<j → 96*4^q-1≤P[q-1]?.getD 0) → H452StripTailPaid j U)

theorem h452WholeRawFundingOfQuarters (j : Nat) (R : List Nat)
    (J : 17≤j) (LR : R.length=j+12)
    (Q : ∀ (i : Nat) (I : i<R.reverse.length), 10≤i →
      h452QuarterCredit 17 (i+4) (44*4^(i+2)+2*R.reverse[i]+2)) :
    ∀ q : Nat, 11≤q → q≤j+12 →
      96*4^q-1≤(R.reverse.map (fun v => 2*v-1))[q-1]?.getD 0 := by
  intro q Lo Hi
  let r := q-1
  have K : r<R.reverse.length := by simp [LR,r]; omega
  have Km : r<(R.reverse.map (fun v : Nat => 2*v-1)).length := by simpa only [List.length_map] using K
  have T := Q r K (by dsimp [r]; omega)
  rw [show r+4=(r+3)+1 by omega,h452QuarterCreditAtPositiveDepth _ _ _ (by decide),
    Nat.pow_add,Nat.pow_add,show (4:Nat)^3=64 by decide,show (4:Nat)^2=16 by decide] at T
  have E : q=r+1 := by dsimp [r]; omega
  have Pow : (4:Nat)^q=4^r*4 := by rw [E,Nat.pow_succ]
  change 96*4^q-1≤(R.reverse.map (fun v => 2*v-1))[r]?.getD 0
  rw [List.getElem?_eq_getElem Km,Option.getD_some,List.getElem_map,Pow]
  omega

#print axioms h452WholeRawFundingOfQuarters
#print axioms h452ExposedNewRawFundingFromQuarters
#print axioms h452ExposedNewFirstCutFromRaw
#print axioms h452ExposedRightFundsFromRaw
end BB6.H452
