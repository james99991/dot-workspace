import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.Congr
import Lean.Elab.Tactic.Decide
namespace BB6.H452

/-- Subtracting an aligned debit preserves the quotient interval exactly. -/
theorem alignedDebitInterval (x u q fee : Nat)
    (Q : x/u=q) (U : 0<u) (F : fee≤q) :
    (q-fee)*u≤x-fee*u ∧ x-fee*u<(q-fee+1)*u := by
  have Lo : q*u≤x := (Nat.le_div_iff_mul_le U).1 (by rw [Q]; exact Nat.le_refl _)
  have Hi : x<(q+1)*u := (Nat.div_lt_iff_lt_mul U).1 (by rw [Q]; omega)
  have E : (q-fee)*u+fee*u=q*u := by
    rw [←Nat.add_mul,Nat.sub_add_cancel F]
  have E' : (q-fee+1)*u+fee*u=(q+1)*u := by
    rw [←Nat.add_mul]
    congr 1
    omega
  omega

/-- One measured rail stays strictly below a competitor after unequal
aligned debits and a bounded relative rebase. The initial units are U,V;
the new units are u,v. The measured rail moves e slots shallower, and the
competitor may be s slots deeper relative to that shift. -/
theorem payerWinsRelativeRebase (x y U V u v q g markFee otherFee e s : Nat)
    (Upos : 0<U) (upos : 0<u) (vpos : 0<v)
    (Mark : x/U=q) (Other : g*V≤y)
    (M : markFee≤q) (O : otherFee≤g)
    (MarkUnit : U=4^e*u) (OtherUnit : 4^e*v≤4^s*V)
    (Gap : 4^s*(q-markFee+1)≤g-otherFee) :
    (x-markFee*U)/u < (y-otherFee*V)/v := by
  have A := (alignedDebitInterval x U q markFee Mark Upos M).2
  have E : (q-markFee+1)*U=(4^e*(q-markFee+1))*u := by
    rw [MarkUnit]
    rw [←Nat.mul_assoc,Nat.mul_comm (q-markFee+1) (4^e)]
  rw [E] at A
  have L := (Nat.div_lt_iff_lt_mul upos).2 A
  have Pay : (g-otherFee)*V+otherFee*V=g*V := by
    rw [←Nat.add_mul,Nat.sub_add_cancel O]
  have Y : (g-otherFee)*V≤y-otherFee*V := by omega
  have H1 := Nat.mul_le_mul_left (q-markFee+1) OtherUnit
  have H2 := Nat.mul_le_mul_right V Gap
  have T : (4^e*(q-markFee+1))*v≤(g-otherFee)*V := by
    calc
      _ = (q-markFee+1)*(4^e*v) := by rw [←Nat.mul_assoc,Nat.mul_comm (q-markFee+1) (4^e)]
      _ ≤ (q-markFee+1)*(4^s*V) := H1
      _ = (4^s*(q-markFee+1))*V := by rw [←Nat.mul_assoc,Nat.mul_comm (q-markFee+1) (4^s)]
      _ ≤ _ := H2
  exact Nat.lt_of_lt_of_le L ((Nat.le_div_iff_mul_le vpos).2 (Nat.le_trans T Y))

/-- The conservative initial floor that suffices for two adverse relative
slots after the common connector debit is 11,993,088. -/
theorem rootedRaceTwoSlotsArithmetic :
    4^2*(4128767-3604480+1)=11993088-3604480 ∧
    (16711679-3604480)-4^2*(4128767-3604480+1)=4718591 := by decide

/-- A common residual debit cannot use up the relative-depth separation
while it is funded by the marked quotient. -/
theorem payerRaceGapCommonDebit (q g m s : Nat) (M : m≤q)
    (H : 4^s*(q+1)≤g) :
    4^s*(q-m+1)≤g-m := by
  have P : 1≤(4:Nat)^s := Nat.pow_pos (by decide)
  have V := Nat.mul_le_mul_right m P
  simp only [Nat.one_mul] at V
  have E : 4^s*(q-m+1)+4^s*m = 4^s*(q+1) := by
    rw [←Nat.mul_add]
    congr 1
    omega
  omega

#print axioms payerWinsRelativeRebase
#print axioms rootedRaceTwoSlotsArithmetic
#print axioms payerRaceGapCommonDebit
end BB6.H452
