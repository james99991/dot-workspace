import F368FusedFlatRank

namespace BB6.F368.FlatWord
open BB6.F368.TwoSweep
open BB6.F368.ThinGate
open BB6.F368.FusedFlatRank
open BB6.F368.TailPhase (alternatingAdd)

def body : Nat → List Bool
  | 0 => [false,true]
  | j+1 => true::false::body j

def word : Nat → List Bool
  | 0 => [true,true]
  | j+1 => false::false::body j

/-- Exact, reversible description of the old raw stream consumed by
a flat scanner exit. For positive j the word is 00(10)^(j-1)01. -/
theorem flatWordExact {L U : Side} {j : Nat} :
    FlatLeave L U j ↔ L=pre (word j) U := by
  constructor
  · intro h
    induction h with
    | terminal => rfl
    | @more L U j b h ih =>
      cases j with
      | zero =>
        have B : (!b)=true := congrFun ih 0
        have F : b=false := by cases b <;> first | rfl | contradiction
        subst b
        have E : L=push true U := congrArg pop ih
        rw [E]
        rfl
      | succ j =>
        have B : (!b)=false := congrFun ih 0
        have F : b=true := by cases b <;> first | rfl | contradiction
        subst b
        have E : L=pre (false::body j) U := congrArg pop ih
        rw [E]
        rfl
  · rintro rfl
    induction j with
    | zero => exact .terminal _
    | succ j ih =>
      cases j with
      | zero => exact FlatLeave.more false ih
      | succ j => exact FlatLeave.more true ih

theorem wordLength (j : Nat) : (word j).length=2*j+2 := by
  have B (k : Nat) : (body k).length=2*k+2 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [body,ih]; omega
  cases j with
  | zero => rfl
  | succ k => simp [word,B]; omega

/-- A flat scanner return has a closed form in both tails, including
its primitive clock. Each F/P is 12 moves, final B/P is 10. -/
theorem flatWordRun {L U : Side} {j : Nat} (h : FlatLeave L U j) (R : Side) :
    zrun (12*j+10) (d0 L (P R)) =
       some (a false U (P (alternating (j+1) R))) := by
  induction h generalizing R with
  | terminal U => exact bOnP U R
  | @more L U j b h ih =>
    rw [show 12*(j+1)+10=(3+9)+(12*j+10) by omega,zrunAdd,zrunAdd,
      fOnP,Option.bind_some,enter,Option.bind_some]
    change zrun (12*j+10) (d0 (push (!b) L) (P (alternating 1 R)))=_
    rw [ih,←alternatingAdd]

theorem flatWordConverse (j : Nat) (U R : Side) :
    zrun (12*j+10) (d0 (pre (word j) U) (P R)) =
       some (a false U (P (alternating (j+1) R))) :=
  flatWordRun (flatWordExact.mpr rfl) R

#print axioms flatWordExact
#print axioms flatWordRun
#print axioms flatWordConverse
end BB6.F368.FlatWord
