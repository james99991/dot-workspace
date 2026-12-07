/-- Count-only form of a sequence of exact relays. Its first W is
distinguished: the geometric budget is imposed on the O2 tail. -/
def relayClock : List Nat → Nat → List Nat → Nat × List Nat
  | [], b, R => (b+1,R)
  | a::xs, b, R => relayClock xs (a+1) (b::R)

theorem wordRelayRight_eq_relayClock (xs : List Nat) (b : Nat) (R : List Nat) :
    wordRelayRight xs b (corePack R)=
      (.O,0)::(.W,(relayClock xs b R).1)::corePack (relayClock xs b R).2 := by
  induction xs generalizing b R with
  | nil => rfl
  | cons a xs ih => exact ih (a+1) (b::R)

/-- The extra margin required at a relay word depends on its distance
from the head at the end of the chain. Counts are zero-based. -/
def RelayMargin (p : Nat) : List Nat → Nat → Prop
  | [], _ => True
  | a::xs, b => b%2=1 ∧ p*4^xs.length+1≤b ∧ RelayMargin p xs (a+1)

theorem relayClock_budget_iff (p : Nat) (xs : List Nat) (b : Nat) (R : List Nat)
    (hR : R≠[]) :
    ClockBudget p (relayClock xs b R).2 ↔
      RelayMargin p xs b ∧ ClockBudget (p*4^xs.length) R := by
  induction xs generalizing b R with
  | nil => simp [relayClock,RelayMargin]
  | cons a xs ih =>
    have H := ih (a+1) (b::R) (by simp)
    change ClockBudget p (relayClock xs (a+1) (b::R)).2 ↔ _
    rw [H]
    cases R with
    | nil => exact (hR rfl).elim
    | cons h R =>
      simp only [ClockBudget,RelayMargin,List.length_cons,Nat.pow_succ]
      have hMul : 4*(p*4^xs.length)=p*(4^xs.length*4) := by ac_rfl
      rw [hMul]
      simp [and_assoc,and_left_comm,and_comm]

/-- A nonempty tail has exactly the same budget obligation as before,
at the geometric charge multiplied by four for every inserted word. -/
theorem reachableRelayBudget {n : Nat} (p a : Nat) (xs : List Nat) (b : Nat)
    (R : List Nat) (T : List (TokL × Nat)) (hne : R≠[])
    (hp : RelayMargin p (a::xs) b)
    (hb : ClockBudget (p*4^(xs.length+1)) R)
    (h : MacroAt n ⟨.mAR,(.O,2)::wordRelayLeft T a xs,(.O,0)::(.W,b+1)::corePack R⟩) :
    ∃ c S, ClockBudget p S ∧
      MacroAt (n+10+11*xs.length) ⟨.mCL,T,(.O,0)::(.W,c)::corePack S⟩ := by
  refine ⟨(relayClock (a::xs) b R).1,(relayClock (a::xs) b R).2,?_,?_⟩
  · exact (relayClock_budget_iff p (a::xs) b R hne).mpr ⟨hp,hb⟩
  · simpa only [wordRelayRight_eq_relayClock] using aWordRelayChain a xs b T (corePack R) h

#print axioms reachableRelayBudget

/-- Move the arbitrary-length packet recovery back past any earlier
sequence of ordinary word relays. Its margin is tested on the original
counts and scales with the number of relays still to be performed. -/
theorem relayChainThroughPacketRecovery {n : Nat} (u : Nat) (xs : List Nat) (b v a k : Nat)
    (R : List Nat) (T : List (TokL × Nat)) (hne : R≠[])
    (hp : RelayMargin 40 (u::xs) b)
    (hb : ClockBudget (40*4^(xs.length+1)) R)
    (hHead : (relayClock (u::xs) b R).1=2*a+12)
    (h : MacroAt n ⟨.mAR,(.O,2)::wordRelayLeft
         ((.W,2*v+4)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::T) u xs,
      (.O,0)::(.W,b+1)::corePack R⟩) :
    ∃ d S, clockSweep 40 (relayClock (u::xs) b R).2=d::S ∧
      MacroAt (n+10+11*xs.length+packetRecoveryCount ((relayClock (u::xs) b R).2.length-1))
        ⟨.mAR,(.O,0)::(.W,k+1)::T,
          (.O,0)::(.Z,0)::(.W,2*v+2)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,d)::corePack S⟩ ∧
      ClockQuiet ((.W,k)::T)
        (n+10+11*xs.length+packetDonorCount ((relayClock (u::xs) b R).2.length-1))
        (fullClockCount (relayClock (u::xs) b R).2.length) := by
  have hC := aWordRelayChain u xs b _ (corePack R) h
  rw [wordRelayRight_eq_relayClock,hHead] at hC
  have hb' := (relayClock_budget_iff 40 (u::xs) b R hne).mpr ⟨hp,hb⟩
  cases hs : (relayClock (u::xs) b R).2 with
  | nil =>
    rw [hs] at hb'
    exact hb'.elim
  | cons c S =>
    rw [hs] at hb' hC
    obtain ⟨d,U,hU,hA,hQ⟩ := cArbitraryPacketThroughRecovery v a c k S T hb' hC
    exact ⟨d,U,hU,by simpa [hs] using hA,by simpa [hs] using hQ⟩

#print axioms relayChainThroughPacketRecovery
