import H452PostW10Transfer
import H452PostW10TransferLedger
namespace BB6.H452
set_option maxHeartbeats 1500000

structure PostW10TransferFrame where
  a : Nat
  b : Nat
  p : Nat
  R : List Nat

def PostW10TransferFrame.config (X : PostW10TransferFrame)
    (W : List Nat) (L : List (TokL × Nat)) : Config :=
  ⟨.mBR,(.O,1)::(.W,2*X.a+4)::(.O,0)::(.W,2*X.b+2)::
      W.foldr (fun e T => (.Z,1)::(.W,2*e+1)::T) L,
      (.W,2*X.p+2)::corePack X.R⟩

def PostW10TransferFrame.advance (X : PostW10TransferFrame) (e : Nat) :
    PostW10TransferFrame := ⟨X.b-1,e-1,X.a,postW10TransferOld X.p X.R⟩

def postW10GrowingReady : PostW10TransferFrame → List Nat → Prop
  | _, [] => True
  | X, e::W => 1≤X.b ∧ 1≤e ∧ (X.R≠[] → 6≤X.p ∧ ClockBudget 48 X.R) ∧
      postW10GrowingReady (X.advance e) W

def postW10GrowingFinish : PostW10TransferFrame → List Nat → PostW10TransferFrame
  | X, [] => X
  | X, e::W => postW10GrowingFinish (X.advance e) W

private theorem postW10GrowingOldLen (p : Nat) (R : List Nat) :
    (postW10TransferOld p R).length = R.length+1 := by
  cases R <;> simp [postW10TransferOld,clockSweep_length]

private theorem postW10GrowingClockPrepend (r k : Nat) :
    (216*4^r-1)+postW10TransferElapsed (r+1) k=postW10TransferElapsed r (k+1) := by
  have E := h452PostW10TransferClockClosed (r+1) k
  have F := h452PostW10TransferClockClosed r (k+1)
  have P : 0<(4:Nat)^r := Nat.pow_pos (by decide)
  rw [show r+1+k=r+(k+1) by omega,Nat.pow_succ (4:Nat) r] at E
  omega

/-- Iterate the actual later 33-call block while its width guards hold.
The tape after the last block stays symbolic. -/
theorem h452PostW10TransferFold {n : Nat} (X : PostW10TransferFrame) (W : List Nat)
    (L : List (TokL × Nat)) (B : postW10GrowingReady X W)
    (H : MacroAt n (X.config W L)) :
    MacroAt (n+postW10TransferElapsed X.R.length W.length)
      ((postW10GrowingFinish X W).config [] L) := by
  induction W generalizing n X with
  | nil => simpa [postW10TransferElapsed,postW10GrowingFinish] using H
  | cons e W ih =>
    obtain ⟨M,E,B0,B1⟩ := B
    let T := W.foldr (fun e T => (.Z,1)::(.W,2*e+1)::T) L
    have V := h452PostW10Transfer33 X.a X.b e X.p T X.R B0 H
    have t : 2*(X.b-1)+4=2*X.b+2 := by omega
    have u : 2*(e-1)+2=2*e := by omega
    have C : MacroAt (n+(216*4^X.R.length-1)) ((X.advance e).config W L) := by
      simp only [PostW10TransferFrame.config,PostW10TransferFrame.advance,t,u]
      have Q := h452PostW10TransferClock X.R.length
      rw [←Q,←Nat.add_assoc,←Nat.add_assoc]
      exact V
    have F := ih (X.advance e) B1 C
    have len : (X.advance e).R.length=X.R.length+1 := postW10GrowingOldLen X.p X.R
    simp only [len,Nat.add_assoc,postW10GrowingClockPrepend] at F
    exact F

#print axioms h452PostW10TransferFold
end BB6.H452
