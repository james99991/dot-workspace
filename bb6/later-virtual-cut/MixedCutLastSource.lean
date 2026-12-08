import MixedExactSuffix
import TerminalSecondCut
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452NormalizeAgeLength (i : Nat) (A : List Nat) :
    (h452Normalize33Age i A).length=A.length := by
  induction A generalizing i with
  | nil => rfl
  | cons h A ih => simp only [h452Normalize33Age,List.length_cons,ih]

theorem h452NormalizeAgeLast (i : Nat) (A : List Nat) (N : A≠[]) :
    (h452Normalize33Age i A).getLast?.getD 0 =
      A.getLast?.getD 0-h452Normalize33Reserve (i+A.length-1) := by
  induction A generalizing i with
  | nil => exact (N rfl).elim
  | cons h A ih =>
    cases A with
    | nil =>
      simp only [h452Normalize33Age,List.length_cons,List.length_nil,
        Nat.add_zero,Nat.add_sub_cancel] <;> rfl
    | cons h' A =>
      have T := ih (i+1) (by simp)
      rw [show i+1+(h'::A).length-1=i+(h::h'::A).length-1 by simp only [List.length_cons]; omega] at T
      simpa only [h452Normalize33Age,List.getLast?_cons_cons] using T

theorem h452NormalizeCutLastOfHead (b : Nat) (S : List Nat) (N : S≠[])
    (B : S.head?.getD 0=2*(b-1)+1) :
    (sweepOlderPrefix 44 (h452Normalize33Age 0 S.reverse)).getLast?.getD 0 =
      2*(b-1)+1-(48*4^(S.length-1)-4) := by
  have K : S.reverse≠[] := by simpa using N
  have K' : h452Normalize33Age 0 S.reverse≠[] := by
    intro E
    have H := h452NormalizeAgeLength 0 S.reverse
    rw [E,List.length_nil] at H
    exact K (List.length_eq_zero_iff.mp H.symm)
  rw [h452SweepOlderPrefixLast 44 _ K',h452NormalizeAgeLast 0 _ K,h452NormalizeAgeLength,
    List.getLast?_reverse,List.length_reverse,Nat.zero_add,B]
  have Q := h452Normalize33ReserveClosed (S.length-1)
  have L : 1≤(4:Nat)^(S.length-1) := Nat.one_le_pow _ _ (by decide)
  omega

theorem h452CalibratedCutLastFormula (m : Nat) (U V : Nat)
    (X : U=8192*4^m+128*(76250534*4^348)+1391619)
    (Q : 1≤U) :
    2*(U-1)+1-(48*4^(m+4)-4)=4*4^(m+5)+76250534*4^352+2783241 := by
  rw [X,Nat.pow_add,Nat.pow_add,show (4:Nat)^4=256 by decide,show (4:Nat)^5=1024 by decide]
  have C : 256*(76250534*(4:Nat)^348)=76250534*4^352 := by decide +kernel
  rw [←C]
  have N : 1≤(4:Nat)^m := Nat.one_le_pow _ _ (by decide)
  omega

#print axioms h452NormalizeCutLastOfHead
#print axioms h452CalibratedCutLastFormula
end BB6.H452
