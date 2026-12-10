"""Propose the canonical transfer's base arithmetic bounds from an audit frame."""
import json,sys
D=json.load(open(sys.argv[1]))
assert len(D["W"])==1141 and len(D["R"])==151
def vec(xs):
 return "["+",\n".join(xs)+"]"
print('''import H452Normalize33Monotone
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def checkCanonicalLeft (a b c d fee : Nat) : List Nat → Bool
  | [] => true
  | e::W => (decide (6≤a ∧ 1≤b ∧ 1≤d ∧ fee≤2*a)) &&
      checkCanonicalLeft (b-1) c (d-1) e ((fee-12)/4) W

theorem checkCanonicalLeft_sound (a b c d : Nat) (W : List Nat)
    (H : checkCanonicalLeft a b c d (h452Normalize33Reserve (W.length-1)) W = true) :
    h452Normalize33LeftPaid a b c d W := by
  induction W generalizing a b c d with
  | nil => exact True.intro
  | cons e W ih =>
    simp only [List.length_cons,Nat.add_sub_cancel,checkCanonicalLeft,Bool.and_eq_true,decide_eq_true_eq] at H
    rcases H with ⟨⟨A,B,C,D⟩,E⟩
    refine ⟨A,B,C,D,ih _ _ _ _ ?_⟩
    cases W with
    | nil => rfl
    | cons h W =>
      simp only [List.length_cons,Nat.add_sub_cancel] at *
      rw [show (h452Normalize33Reserve (W.length+1)-12)/4=h452Normalize33Reserve W.length by
        simp [h452Normalize33Reserve,Nat.mul_comm]] at E
      exact E
''')
print(f'''def fifthCanonicalBase : H452Normalize33Tape :=
  ⟨{D["a"]},{D["b"]},{D["c"]},{D["d"]},{D["p"]},{vec(D["R"])}⟩
def fifthCanonicalLeft : List Nat := {vec(D["W"])}

theorem fifthCanonicalBaseLeftPaid :
    h452Normalize33LeftPaid fifthCanonicalBase.a fifthCanonicalBase.b fifthCanonicalBase.c fifthCanonicalBase.d fifthCanonicalLeft := by
  apply checkCanonicalLeft_sound
  decide +kernel

theorem fifthCanonicalBaseRightPaid :
    ClockBudget (h452Normalize33Reserve fifthCanonicalLeft.length)
      ((2*fifthCanonicalBase.p+13)::fifthCanonicalBase.R) := by
  apply checkClockBudgetAgedSound
  decide +kernel

#print axioms fifthCanonicalBaseLeftPaid
#print axioms fifthCanonicalBaseRightPaid
end BB6.H452
''')
