import H452EarlyPostW10
namespace BB6.H452
set_option maxHeartbeats 1500000

def earlyPaidFee : Nat → Nat
  | 0 => 0
  | k+1 => 32+4*earlyPaidFee k

def earlyPaidHead : Nat → Nat
  | 0 => 0
  | k+1 => 8+earlyPaidFee k

def earlyPaidBudget (k p : Nat) (R : List Nat) : Prop :=
  R≠[] → earlyPaidHead k≤2*p ∧ ClockBudget (earlyPaidFee k) R

private theorem earlyPaidCurrent (k p : Nat) (R : List Nat)
    (B : earlyPaidBudget (k+1) p R) :
    R≠[] → 4≤p ∧ ClockBudget 32 R := by
  intro N
  obtain ⟨P,Q⟩ := B N
  change 8+earlyPaidFee k≤2*p at P
  change ClockBudget (32+4*earlyPaidFee k) R at Q
  exact ⟨by omega,clockBudgetMono (by omega) R Q⟩

private theorem earlyPaidNext (k a p : Nat) (R : List Nat)
    (B : earlyPaidBudget (k+1) p R) (G : earlyPaidHead k≤2*a) :
    earlyPaidBudget k a (earlyPostW10Old p R) := by
  intro _
  refine ⟨G,?_⟩
  cases R with
  | nil =>
    change (2*p+9)%2=1
    omega
  | cons h R =>
    obtain ⟨P,Q⟩ := B (by simp)
    change 8+earlyPaidFee k≤2*p at P
    change ClockBudget (32+4*earlyPaidFee k) (h::R) at Q
    have H := clockBudgetSweep 32 (4*earlyPaidFee k) (h::R) rfl Q
    have N : clockSweep 32 (h::R)≠[] := by
      intro E
      have L := clockSweep_length 32 (h::R)
      rw [E] at L
      contradiction
    change ClockBudget (earlyPaidFee k) ((2*p-7)::clockSweep 32 (h::R))
    cases E : clockSweep 32 (h::R) with
    | nil => exact (N E).elim
    | cons h R =>
      rw [E] at H
      exact ⟨by omega,by omega,H⟩

structure EarlyPaidFrame where
  a : Nat
  p : Nat
  R : List Nat

def EarlyPaidFrame.config (X : EarlyPaidFrame) (W : List Nat) (L : List (TokL × Nat)) : Config :=
  ⟨.mBR,(.O,1)::(.W,2*X.a+3)::W.foldr (fun b T => (.Z,0)::(.W,2*b+2)::T) L,
    (.W,2*X.p+2)::corePack X.R⟩

def EarlyPaidFrame.advance (X : EarlyPaidFrame) (b : Nat) : EarlyPaidFrame :=
  ⟨b-1,X.a,earlyPostW10Old X.p X.R⟩

def earlyPaidPlan (a : Nat) : List Nat → Prop
  | [] => True
  | b::W => 1≤b ∧ earlyPaidHead W.length≤2*a ∧ earlyPaidPlan (b-1) W

def earlyPaidFinish : EarlyPaidFrame → List Nat → EarlyPaidFrame
  | X, [] => X
  | X, b::W => earlyPaidFinish (X.advance b) W

def earlyPaidElapsed (r : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 144*4^r+5+earlyPaidElapsed (r+1) k

theorem h452EarlyPostW10PaidClock (r k : Nat) :
    earlyPaidElapsed r k+48*4^r = 48*4^(r+k)+5*k := by
  induction k generalizing r with
  | zero => simp [earlyPaidElapsed]
  | succ k ih =>
    have H := ih (r+1)
    rw [show r+1+k=r+(k+1) by omega,Nat.pow_succ (4:Nat) r] at H
    change 144*4^r+5+earlyPaidElapsed (r+1) k+48*4^r=48*4^(r+(k+1))+5*(k+1)
    omega

/-- Entire finite 19-call transfer pass, with one prepayment check per
original rail and a list of independent fresh-deposit obligations. -/
theorem h452EarlyPostW10PaidFold {n : Nat} (X : EarlyPaidFrame)
    (W : List Nat) (L : List (TokL × Nat))
    (B : earlyPaidBudget W.length X.p X.R) (P : earlyPaidPlan X.a W)
    (H : MacroAt n (X.config W L)) :
    MacroAt (n+earlyPaidElapsed X.R.length W.length) ((earlyPaidFinish X W).config [] L) := by
  induction W generalizing n X with
  | nil => simpa [earlyPaidFinish,earlyPaidElapsed] using H
  | cons b W ih =>
    obtain ⟨J,G,T⟩ := P
    let L' := W.foldr (fun b T => (.Z,0)::(.W,2*b+2)::T) L
    have Q := h452EarlyPostW10Paid19 X.a b X.p L' X.R
      (earlyPaidCurrent W.length X.p X.R B) H
    have J' : 2*(b-1)+3=2*b+1 := by omega
    have Q' : MacroAt (n+(144*4^X.R.length+5)) ((X.advance b).config W L) := by
      simpa only [EarlyPaidFrame.config,EarlyPaidFrame.advance,J',Nat.add_assoc,L'] using Q
    have F := ih (X.advance b) (earlyPaidNext W.length X.a X.p X.R B G) T Q'
    have Len : (X.advance b).R.length=X.R.length+1 := by
      change (earlyPostW10Old X.p X.R).length=X.R.length+1
      cases X.R <;> simp [earlyPostW10Old,clockSweep_length]
    simpa only [earlyPaidFinish,earlyPaidElapsed,List.length_cons,Len,Nat.add_assoc] using F

#print axioms h452EarlyPostW10PaidClock
#print axioms h452EarlyPostW10PaidFold
end BB6.H452
