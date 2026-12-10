import H452DigitPhaseStep
namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- At position d, charge each digit until the phase ends or this
rail becomes a head. The constants 1 and 19 are residual stored
widths, not physical widths. The terminal rail is checked separately. -/
def digitClosedFloor : List Nat → Nat → Nat
  | [], _ => 1
  | _::_, 0 => 19
  | m::ms, d+1 => 16*m*4^d + digitClosedFloor ms d

def digitClosedPlan (ms : List Nat) (d : Nat) : List Nat → Prop
  | [] => False
  | [w] => w%2=1
  | w::v::R => w%2=1 ∧ digitClosedFloor ms d ≤ w ∧ digitClosedPlan ms (d+1) (v::R)

theorem h452DigitClosedFloorPositive (ms : List Nat) (d : Nat) :
    1 ≤ digitClosedFloor ms d := by
  induction ms generalizing d with
  | nil => simp [digitClosedFloor]
  | cons m ms ih =>
    cases d with
    | zero => change 1 ≤ 19; decide
    | succ d =>
      change 1 ≤ 16*m*4^d + digitClosedFloor ms d
      have := ih d
      omega

theorem h452DigitClosedSweep (m : Nat) (ms : List Nat) (d : Nat) (R : List Nat)
    (P : digitClosedPlan (m::ms) (d+1) R) :
    digitClosedPlan ms d (clockSweep (16*m*4^d) R) := by
  induction R generalizing d with
  | nil => exact False.elim P
  | cons w R ih =>
    cases R with
    | nil =>
      change (w+16*m*4^d)%2=1
      have W : w%2=1 := P
      have E : 16*m*4^d = 2*(8*m*4^d) := by
        calc
          _ = (2*8)*m*4^d := rfl
          _ = _ := by ac_rfl
      omega
    | cons h R =>
      rcases P with ⟨O,F,T⟩
      change 16*m*4^d + digitClosedFloor ms d ≤ w at F
      have E : 16*m*4^d = 2*(8*m*4^d) := by
        calc
          _ = (2*8)*m*4^d := rfl
          _ = _ := by ac_rfl
      have Q : 4*(16*m*4^d)=16*m*4^(d+1) := by rw [Nat.pow_succ]; ac_rfl
      have D := ih (d+1) T
      have S : clockSweep (16*m*4^(d+1)) (h::R) ≠ [] := by
        intro F
        have J := clockSweep_length (16*m*4^(d+1)) (h::R)
        rw [F] at J
        contradiction
      change digitClosedPlan ms d ((w-16*m*4^d)::clockSweep (4*(16*m*4^d)) (h::R))
      rw [Q]
      cases Y : clockSweep (16*m*4^(d+1)) (h::R) with
      | nil => exact (S Y).elim
      | cons g W =>
        rw [Y] at D
        exact ⟨by omega,by omega,D⟩

theorem h452DigitClosedFirstClock (m : Nat) (ms : List Nat) (d : Nat) (R : List Nat)
    (P : digitClosedPlan (m::ms) (d+1) R) : ClockBudget (16*m*4^d) R := by
  induction R generalizing d with
  | nil => exact False.elim P
  | cons w R ih =>
    cases R with
    | nil => exact P
    | cons h R =>
      rcases P with ⟨O,F,T⟩
      change 16*m*4^d + digitClosedFloor ms d ≤ w at F
      have N := h452DigitClosedFloorPositive ms d
      have Q : 4*(16*m*4^d)=16*m*4^(d+1) := by rw [Nat.pow_succ]; ac_rfl
      refine ⟨O,by omega,?_⟩
      rw [Q]
      exact ih (d+1) T

def digitBankPaid : List Nat → List Nat → Prop
  | [], _ => True
  | _::_, [] => False
  | m::ms, p::R =>
    (∃ b, p=2*b+19) ∧ ClockBudget (16*m) R ∧ digitBankPaid ms (clockSweep (16*m) R)

theorem h452DigitClosedPrepay (ms R : List Nat)
    (N : ms.length < R.length) (P : digitClosedPlan ms 0 R) : digitBankPaid ms R := by
  induction ms generalizing R with
  | nil => exact True.intro
  | cons m ms ih =>
    cases R with
    | nil => exact False.elim P
    | cons p R =>
      cases R with
      | nil => simp at N
      | cons w R =>
        rcases P with ⟨O,F,T⟩
        have G : 19≤p := F
        have B : ClockBudget (16*m) (w::R) := by
          simpa using h452DigitClosedFirstClock m ms 0 (w::R) T
        have D : digitClosedPlan ms 0 (clockSweep (16*m) (w::R)) := by
          simpa using h452DigitClosedSweep m ms 0 (w::R) T
        have J : ms.length < (clockSweep (16*m) (w::R)).length := by
          simp only [clockSweep_length,List.length_cons] at *
          omega
        exact ⟨⟨(p-19)/2,by omega⟩,B,ih _ J D⟩

def digitBankRun : List Nat → List Nat → List Nat
  | [], R => R
  | _::_, [] => []
  | m::ms, _::R => digitBankRun ms (clockSweep (16*m) R)

def digitBankTime : List Nat → List Nat → Nat
  | [], _ => 0
  | _::_, [] => 0
  | m::ms, _::R => digitBlockTime m R + digitBankTime ms (clockSweep (16*m) R)

theorem h452DigitPaidIterate {n : Nat} (ms : List Nat) (a z : Nat)
    (L : List (TokL × Nat)) (R : List Nat) (M : ∀ m ∈ ms, m≤3)
    (B : digitBankPaid ms R)
    (H : MacroAt n
      ⟨.mBR,(.O,2)::(.W,2*a+7)::(.O,1)::(.W,z+4)::L,oddRelayFeed R⟩) :
    ∃ a' z' L', MacroAt (n+digitBankTime ms R)
      ⟨.mBR,(.O,2)::(.W,2*a'+7)::(.O,1)::(.W,z'+4)::L',
        oddRelayFeed (digitBankRun ms R)⟩ := by
  induction ms generalizing n a z L R with
  | nil => exact ⟨a,z,L,by simpa [digitBankRun,digitBankTime] using H⟩
  | cons m ms ih =>
    cases R with
    | nil => exact False.elim B
    | cons p R =>
      obtain ⟨⟨b,rfl⟩,P,N⟩ := B
      obtain ⟨a',z',L',T⟩ := h452DigitPhaseStep m a b z L R (M m (by simp)) P H
      obtain ⟨a'',z'',L'',U⟩ := ih a' z' L' _ (fun j hj => M j (List.mem_cons_of_mem _ hj)) N T
      exact ⟨a'',z'',L'',by simpa [digitBankRun,digitBankTime,Nat.add_assoc] using U⟩

#print axioms h452DigitClosedPrepay
#print axioms h452DigitPaidIterate
end BB6.H452
