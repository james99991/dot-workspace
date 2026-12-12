import H452ShortRailSupport
import H452BBDebtStencil
namespace BB6.H452.BBDebt
open Backward ShortRail

/-- This transfer does not assert uniqueness of an inverse, or blank reachability. -/
theorem debtWalk (L R : Stream) :
    walk 5 (cfg .A (true ::: true ::: false ::: L) (true ::: true ::: R)) =
      some (cfg .A (true ::: true ::: false ::: true ::: L) (true ::: R)) := by
  let a := cfg .A (true ::: true ::: false ::: L) (true ::: true ::: R)
  let f := cfg .F (true ::: false ::: L) (false ::: true ::: true ::: R)
  let u := cfg .A (false ::: L) (true ::: false ::: true ::: true ::: R)
  let b := cfg .B (true ::: true ::: L) (false ::: true ::: true ::: R)
  let c := cfg .C (false ::: false ::: true ::: L) (true ::: true ::: R)
  let v := cfg .A (true ::: true ::: false ::: true ::: L) (true ::: R)
  have w0 : step a=some f := stepL (by rfl) _ _
  have w1 : step f=some u := stepL (by rfl) _ _
  have w2 : step u=some b := stepR (by rfl) _ _
  have w3 : step b=some c := stepR (by rfl) _ _
  have w4 : step c=some v := stepR (by rfl) _ _
  change walk 5 a=some v
  simp [walk,w0,w1,w2,w3,w4]
def ones : Nat → Stream → Stream
  | 0, L => L
  | n+1, L => true ::: ones n L

def atDebt (n m : Nat) (L R : Stream) : Cfg :=
    cfg .A (true ::: true ::: false ::: ones n L) (ones m R)

/-- For at least three left ones and two right ones the five-move
inverse is exhaustive, not just a possible inverse. -/
theorem debtRunSplit (n m : Nat) (L R : Stream) :
    Reach (atDebt (n+3) (m+2) L R) ↔ Reach (atDebt (n+2) (m+3) L R) := by
  constructor
  · intro H
    exact BB6.H452.ForkAAStencil.run.reduce (ones n L) (ones m R) H
  · intro H
    exact walkReach H (debtWalk (ones (n+2) L) (ones (m+1) R))

/-- Absorb any number of extra left ones into a right rail with no
enumeration cap; the only remaining reachable family has two left ones. -/
theorem debtReduce (n m : Nat) (L R : Stream) :
    Reach (atDebt (n+2) (m+2) L R) ↔ Reach (atDebt 2 (m+n+2) L R) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have H := debtRunSplit n m L R
    have I := ih (m+1)
    have E : m+(n+1)+2=(m+1)+n+2 := by omega
    rw [E]
    exact H.trans I

#print axioms debtRunSplit
#print axioms debtReduce
#print axioms debtWalk
end BB6.H452.BBDebt
