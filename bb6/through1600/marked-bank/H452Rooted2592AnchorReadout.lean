import H452Rooted2592Rich
import H452OrdinaryFullReadout
import H452PayloadCore

namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def h452Late2300To2592Elapsed : Nat :=
  (29988*(4^1296-4^1150)+252*146*(1147+2)+126*146*145+411752790*146)/3

private theorem fixedElapsed :
    3*h452Late2300To2592Elapsed+29988*4^1150 =
      29988*4^1296+252*146*(1147+2)+126*146*145+411752790*146 := by
  decide +kernel

private theorem solveClock (t x d k g : Nat)
    (A : 3*t+k=3*x+g) (B : 3*d+k=g) : t=x+d := by omega

/-- The authentic next repair starts at scale 2592 with an exact head
and exact limiting inherited width. Its prior absolute clock remains
existential, but the elapsed time since scale 2300 is exact. -/
theorem blankH452Scale2592Readout :
    ∃ (p r : DTwoArithmetic),
      h452Late2298O2P2Target.time<p.time ∧ MacroAt p.time p.config ∧
      dTwoCheckedOrdinaryRunWeak 146 p=some r ∧ MacroAt r.time r.config ∧
      10^784≤r.time ∧ r.time=p.time+h452Late2300To2592Elapsed ∧
      r.N=4^1296 ∧ r.tailWidths.length=1293 ∧
      r.head=1179136*4^1290+4824759 ∧
      r.tailWidths.reverse[1146]?=some (4^1147-MarkedBankArithmetic.h452MarkedPenultFixedDebit) ∧ r.checkWeak=false := by
  obtain ⟨p,r,Past,At,Len,Run,Reached,Scale,Weak,Resid,Long⟩ := blankH452MarkedThrough2592
  obtain ⟨RL,RS,Clock⟩ := h452WeakOrdinaryClosedClock 146 p r (by omega) Run
  have Pq : p.q=4^1145 := by unfold DTwoArithmetic.q; rw [Len]
  have PN : p.N=4^1150 := by
    unfold DTwoArithmetic.N
    rw [Pq,show (1024:Nat)=4^5 by decide,←Nat.pow_add]
  rw [Len,PN,Scale] at Clock
  have Clock' : 3*r.time+29988*4^1150 =
      3*p.time+(29988*4^1296+252*146*(1147+2)+126*146*145+411752790*146) := by
    simpa only [Nat.add_assoc] using Clock
  have H := h452WeakFinalHeadReadout 145 p r (by omega) Run
  rw [Pq,←Nat.pow_add] at H
  exact ⟨p,r,Past,At,Run,Reached,Long,solveClock _ _ _ _ _ Clock' fixedElapsed,
    Scale,by omega,H,Resid,Weak⟩

#print axioms blankH452Scale2592Readout
end BB6.H452
