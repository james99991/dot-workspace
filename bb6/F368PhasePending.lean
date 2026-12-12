import F368PhaseStack

namespace BB6.F368.PhasePending
open BB6.F368.TwoSweep
open BB6.F368.LateDoubleKClock (p pair k block)
open BB6.F368.EvenPackets (tag)
open BB6.F368.PhaseParser (Token Phase loadedWord drain drainExact)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def pendingAt (L R : Side) : Zip :=
  a true (pre pair (pre tag (pre pair (pre p L)))) R
def deposit (R : Side) : Side := pre k (pre p (pre block R))

/-- The extra A below a pending J is the scanner's original seed.
The pending branch erases the entire special frame, plus the first A
of the older suspended packet stack. The tail and new right deposit
are exact. -/
theorem popPendingA (L R : Side) :
    zrun 47 (pendingAt (pre pair L) (push false R)) =
      some (a true L (deposit (push false R))) := rfl

/-- If the first older token is J, the same deposit is made, but two
plain packets remain above the rest of the suspended stack. -/
theorem popPendingJ (L R : Side) :
    zrun 49 (pendingAt (pre tag L) (push false R)) =
      some (a true (pre pair (pre pair L)) (deposit (push false R))) := rfl

theorem pendingResumeA (w : List Token) (L R : Side) :
    let out := deposit (push false R)
    zrun (47+(drain w .zero L out).1)
        (pendingAt (pre pair (pre (loadedWord w) (pre pair L))) (push false R)) =
      some (drain w .zero L out).2 := by
  dsimp only
  rw [zrunAdd,popPendingA,Option.bind_some]
  exact drainExact _ .zero _ _ rfl

theorem pendingResumeJ (w : List Token) (L R : Side) :
    let out := deposit (push false R)
    zrun (49+(drain w .two L out).1)
        (pendingAt (pre tag (pre (loadedWord w) (pre pair L))) (push false R)) =
      some (drain w .two L out).2 := by
  dsimp only
  rw [zrunAdd,popPendingJ,Option.bind_some]
  exact drainExact _ .two _ _ rfl

def afterP (R : Side) : Side := pre p (pre pair R)

/-- An internal P in the right input flips the packet loader back to
the literal D sweep. This rule does not look beyond either frame. -/
theorem turnAtInternalP (b : Bool) (L R : Side) :
    zrun 7 (a false (push b L) (push true (pre p R))) =
      some (⟨.d,b,L,afterP R⟩ : Zip) := by
  cases b <;> rfl

theorem internalPTerminatesIfOne (L R : Side) :
    zrun 7 (a false (push true L) (push true (pre p R))) =
      some (d1 L (afterP R)) := turnAtInternalP true L R

/-- At the end of a well-formed packet load the top loaded bit is
always zero, including the empty packet word. Thus internal P
cannot immediately stop; the remaining question is the D sweep. -/
theorem internalPStartsD0 (w : List Token) (L R : Side) :
    let S := pre (loadedWord w) (pre pair L)
    zrun 7 (a false S (push true (pre p R))) =
      some (d0 (pop S) (afterP R)) := by
  cases w with
  | nil => exact turnAtInternalP false _ _
  | cons f w =>
    cases f <;> exact turnAtInternalP false _ _

#print axioms turnAtInternalP
#print axioms internalPStartsD0
#print axioms popPendingA
#print axioms popPendingJ
#print axioms pendingResumeA
#print axioms pendingResumeJ
end BB6.F368.PhasePending
