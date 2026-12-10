import H452DigitExactFrame
namespace BB6.H452
set_option maxHeartbeats 1500000

structure DigitLeftFrame where
  a : Nat
  z : Nat
  tail : List (TokL × Nat)

def DigitLeftFrame.tape (L : DigitLeftFrame) : List (TokL × Nat) :=
  (.O,2)::(.W,2*L.a+7)::(.O,1)::(.W,L.z+4)::L.tail

def DigitLeftFrame.shift (L : DigitLeftFrame) (m p : Nat) : DigitLeftFrame :=
  ⟨digitNewA m ((p-19)/2),digitNewZ m L.a,digitNewL m L.z L.tail⟩

def digitLeftRun : List Nat → List Nat → DigitLeftFrame → DigitLeftFrame
  | [], _, L => L
  | _::_, [], L => L
  | m::ms, p::R, L => digitLeftRun ms (clockSweep (16*m) R) (L.shift m p)

theorem h452DigitPaidExactIterate {n : Nat} (ms : List Nat)
    (L : DigitLeftFrame) (R : List Nat) (M : ∀ m ∈ ms, m≤3)
    (B : digitBankPaid ms R)
    (H : MacroAt n ⟨.mBR,L.tape,oddRelayFeed R⟩) :
    MacroAt (n+digitBankTime ms R)
      ⟨.mBR,(digitLeftRun ms R L).tape,oddRelayFeed (digitBankRun ms R)⟩ := by
  induction ms generalizing n L R with
  | nil => simpa [digitBankRun,digitBankTime,digitLeftRun] using H
  | cons m ms ih =>
    cases R with
    | nil => exact False.elim B
    | cons p R =>
      obtain ⟨⟨b,rfl⟩,P,N⟩ := B
      have E : (2*b+19-19)/2=b := by omega
      have T := h452DigitPhaseStepExact m L.a b L.z L.tail R (M m (by simp)) P H
      have W : MacroAt (n+digitBlockTime m R)
          ⟨.mBR,(L.shift m (2*b+19)).tape,oddRelayFeed (clockSweep (16*m) R)⟩ := by
        simpa [DigitLeftFrame.shift,DigitLeftFrame.tape,E] using T
      have U := ih _ _ (fun j hj => M j (List.mem_cons_of_mem _ hj)) N W
      simpa [digitBankRun,digitBankTime,digitLeftRun,Nat.add_assoc] using U

/-- Single pass. Each promotion uses its exact original width minus
the accumulated prefix spend. No intermediate right banks are built. -/
def digitLeftRunLinear : List Nat → List Nat → Nat → DigitLeftFrame → DigitLeftFrame
  | [], _, _, L => L
  | _::_, [], _, L => L
  | m::ms, p::R, v, L =>
    digitLeftRunLinear ms R (4*v+m) (L.shift m (p-16*v))

theorem h452DigitLeftLinearAux (ms R : List Nat) (v : Nat) (L : DigitLeftFrame)
    (N : ms.length < R.length) :
    digitLeftRun ms (clockSweep (16*v) R) L = digitLeftRunLinear ms R v L := by
  induction ms generalizing R v L with
  | nil => rfl
  | cons m ms ih =>
    cases R with
    | nil => simp at N
    | cons p R =>
      cases R with
      | nil => simp at N
      | cons q R =>
         simp only [clockSweep,digitLeftRun,digitLeftRunLinear]
         have E : clockSweep (16*m) (clockSweep (4*(16*v)) (q::R)) =
             clockSweep (16*(4*v+m)) (q::R) := by
           rw [clockSweep_add,Nat.mul_add]
           ac_rfl
         rw [E]
         exact ih _ _ _ (by simpa using N)

theorem h452DigitLeftLinear (ms R : List Nat) (L : DigitLeftFrame)
    (N : ms.length < R.length) : digitLeftRun ms R L = digitLeftRunLinear ms R 0 L := by
  have E : clockSweep 0 R = R := by
    clear N
    induction R with
    | nil => rfl
    | cons p R ih =>
      cases R with
      | nil => rfl
      | cons q R =>
        change p::clockSweep 0 (q::R) = p::q::R
        exact congrArg (List.cons p) ih
  simpa [E] using h452DigitLeftLinearAux ms R 0 L N

#print axioms h452DigitLeftLinear
#print axioms h452DigitPaidExactIterate
end BB6.H452
