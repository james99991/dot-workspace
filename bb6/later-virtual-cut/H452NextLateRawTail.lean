import H452QuarterFullNewVector
import H452QuarterRawMargin
import H452QuarterMargin
import H452NextLateStripLeftLedger
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2400000

def H452StripRawTailReads (j : Nat) (P U : List Nat) : Prop :=
  ∀ q : Nat, 11≤q → q<j →
    2*U[365+(j-1-q)]?.getD 0=P[q-1]?.getD 0-(48*4^q+1)

theorem h452QuarterNewRawRead (j f : Nat) (P A cS : List Nat)
    (LP : P.length=j+12) (E : A=((2*f+1)-2)::debitPrefix 14 P)
    (Read : ∀ i : Nat, i<j → cS[i]?.getD 0=A[i]?.getD 0-12*4^i) :
    ∀ q : Nat, 1≤q → q<j →
      cS[q]?.getD 0=P[q-1]?.getD 0-(16*4^q-2) := by
  intro q Low High
  have K : q-1<P.length := by omega
  have K0 : q-1<(debitPrefix 14 P).length := by rwa [h452DebitPrefixLen]
  have e : q=(q-1)+1 := by omega
  have D : peelCharge 14 (q-1)=4*4^q-2 := by
    have H := congrArg (fun i : Nat => (4:Nat)^i) e
    change 4^q=4^(q-1)*4 at H
    rw [peelCharge_formula,H]
    omega
  have P0 : 1≤(4:Nat)^q := Nat.one_le_pow _ _ (by decide)
  rw [Read q High,E]
  have B : (((2*f+1)-2)::debitPrefix 14 P)[q]?.getD 0=(debitPrefix 14 P)[q-1]?.getD 0 := by
    cases q with
    | zero => omega
    | succ i => rfl
  rw [B,List.getElem?_eq_getElem K0,Option.getD_some,h452DebitPrefixAt _ _ _ K,D,
    List.getElem?_eq_getElem K,Option.getD_some,Nat.sub_sub]
  congr 1
  omega

theorem h452StripRawTailCompose (j a : Nat) (P cS A U : List Nat)
    (Source : ∀ q : Nat, 1≤q → q<j → cS[q]?.getD 0=P[q-1]?.getD 0-(16*4^q-2))
    (Next : ∀ q : Nat, 11≤q → q<j → A[q]?.getD 0=cS[q]?.getD 0-28*4^q)
    (Trace : H452StripTailReads j a A U) :
    H452StripRawTailReads j P U := by
  intro q M N
  have K := Trace.1 (j-1-q) (by omega)
  rw [show j-1-(j-1-q)=q by omega,Next q M N,Source q (by omega) N] at K
  have H : 1≤(4:Nat)^q := Nat.one_le_pow _ _ (by decide)
  have B : (16*4^q-2)+28*4^q+(4*4^q+3)=48*4^q+1 := by omega
  rw [←B, ←Nat.sub_sub, ←Nat.sub_sub]
  simpa only [Nat.sub_sub, Nat.add_assoc] using K

/-- At each deep repeated deposit, the exact source threshold is 96
    units of geometric reserve minus one. For shallow slots and final
    anchors the existing absolute reserve avoids new raw premises. -/
theorem h452StripRawTailSharp (j : Nat) (P U : List Nat) (TR : H452StripRawTailReads j P U) :
    ∀ q : Nat, 11≤q → q<j →
      (192*4^(q-1)≤2*U[365+(j-1-q)]?.getD 0+2 ↔ 96*4^q-1≤P[q-1]?.getD 0) := by
  intro q L N
  have Eq : q=(q-1)+1 := by omega
  have Pow := congrArg (fun x : Nat => (4:Nat)^x) Eq
  change (4:Nat)^q=4^(q-1)*4 at Pow
  have Pos : 1≤(4:Nat)^(q-1) := Nat.one_le_pow _ _ (by decide)
  rw [TR q L N,Pow]
  omega

/-- The deep left-deposit test is exactly seventeen quarter credits
    on the corresponding physical word of the original D2 input.
    This includes raw index 10 (deep deposit index 11). -/
theorem h452StripRawTailPhysicalSharp (j : Nat) (R U : List Nat)
    (LR : R.length=j+12)
    (TR : H452StripRawTailReads j (R.reverse.map (fun v => 2*v-1)) U)
    (r : Nat) (L : 10≤r) (H : r+1<j) :
    192*4^r≤2*U[365+(j-1-(r+1))]?.getD 0+2 ↔
      h452QuarterCredit 17 (r+4) (44*4^(r+2)+2*R.reverse[r]'(by simp [LR]; omega)+2) := by
  have I : r<R.reverse.length := by simpa [LR] using (show r<j+12 by omega)
  have Im : r<(R.reverse.map (fun v : Nat => 2*v-1)).length := by simpa only [List.length_map] using I
  have T := h452StripRawTailSharp j _ U TR (r+1) (by omega) H
  simp only [Nat.add_sub_cancel,List.getElem?_eq_getElem Im,Option.getD_some,List.getElem_map] at T
  rw [T,show r+4=(r+3)+1 by omega,h452QuarterCreditAtPositiveDepth _ _ _ (by decide)]
  rw [Nat.pow_succ (4:Nat) r,Nat.pow_add,Nat.pow_add,show (4:Nat)^3=64 by decide,
    show (4:Nat)^2=16 by decide]
  have Pos : 1≤(4:Nat)^r := Nat.one_le_pow _ _ (by decide)
  omega

#print axioms h452QuarterNewRawRead
#print axioms h452StripRawTailCompose
#print axioms h452StripRawTailSharp
#print axioms h452StripRawTailPhysicalSharp
end BB6.H452
