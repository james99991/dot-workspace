/-- Later in the aged unwind, each paid short core moves one
even stored left width rightward. The next width is reduced by
two and becomes the new left head. -/
def agedShortChainLeft (p : Nat) (ps : List Nat) (T : List (TokL × Nat)) :=
  (.O,2)::(.W,0)::(.Z,0)::(.W,2*p+2)::
    ps.foldr (fun q U => (.Z,0)::(.W,2*q+4)::U) T

def agedShortChainOne (p : Nat) (R : List Nat) :=
  (2*p+3)::clockSweep 2 R

def agedShortChainBudget : Nat → List Nat → List Nat → Prop
  | _,[],_ => True
  | p,q::qs,R => 2≤R.length ∧ ClockBudget 2 R ∧
      agedShortChainBudget q qs (agedShortChainOne p R)

def agedShortChainResult : Nat → List Nat → List Nat → Nat × List Nat × Nat
  | p,[],R => (p,R,0)
  | p,q::qs,R =>
    let f := agedShortChainResult q qs (agedShortChainOne p R)
    (f.1,f.2.1,(shortCount (R.length-1)+18)+f.2.2)

/-- The repeated clean short phase is certified with one guard
per removed width, without enumerating the recursive cores. -/
theorem bAgedShortChain {n : Nat} (p : Nat) (ps R : List Nat) (T : List (TokL × Nat))
    (B : agedShortChainBudget p ps R)
    (H : MacroAt n ⟨.mBR,agedShortChainLeft p ps T,oddRelayFeed R⟩) :
    let f := agedShortChainResult p ps R
    MacroAt (n+f.2.2) ⟨.mBR,agedShortChainLeft f.1 [] T,oddRelayFeed f.2.1⟩ := by
  induction ps generalizing n p R with
  | nil => simpa [agedShortChainResult] using H
  | cons q qs ih =>
    cases R with
    | nil =>
      change 2≤([] : List Nat).length ∧ _ at B
      exact False.elim (by simpa using B.1)
    | cons c R =>
      obtain ⟨LR,BR,BN⟩ := B
      have RN : R≠[] := by intro E; simp [E] at LR
      let U := qs.foldr (fun z V => (.Z,0)::(.W,2*z+4)::V) T
      have H' := bOddRelayShortAny p (2*q+2) c R U RN BR (by
        change MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*p+2)::(.Z,0)::(.W,2*q+4)::U,_⟩ at H
        exact H)
      have HS : MacroAt (n+(shortCount R.length+18))
          ⟨.mBR,agedShortChainLeft q qs T,oddRelayFeed (agedShortChainOne p (c::R))⟩ := H'
      have J := ih q (agedShortChainOne p (c::R)) BN HS
      simpa only [agedShortChainResult,List.length_cons,Nat.add_sub_cancel,Nat.add_assoc] using J

#print axioms bAgedShortChain

def agedShortReserve : Nat → Nat
  | 0 => 0
  | k+1 => 2+4*agedShortReserve k

def agedShortDeposits : Nat → List Nat → Prop
  | _,[] => True
  | p,q::qs => agedShortReserve qs.length+1≤2*p+3 ∧ agedShortDeposits q qs

/-- A single starting reserve suffices: after paying two units
per depth, each old word slides one slot deeper, multiplying
its remaining per-depth requirement by four. -/
theorem agedShortChainBudgetOfReserve (p : Nat) (ps R : List Nat)
    (LR : 2≤R.length) (B : ClockBudget (agedShortReserve ps.length) R)
    (D : agedShortDeposits p ps) : agedShortChainBudget p ps R := by
  induction ps generalizing p R with
  | nil => trivial
  | cons q qs ih =>
    have B0 : ClockBudget (2+4*agedShortReserve qs.length) R := B
    obtain ⟨HD,HQ⟩ := D
    have Bnext := clockBudgetSweep 2 (4*agedShortReserve qs.length) R (by decide) B0
    have N : (clockSweep 2 R).length=R.length := clockSweep_length _ _
    have BW : ClockBudget (agedShortReserve qs.length) (agedShortChainOne p R) := by
      cases E : clockSweep 2 R with
      | nil =>
        rw [E,List.length_nil] at N
        omega
      | cons c S =>
        rw [E] at Bnext
        change ClockBudget (agedShortReserve qs.length) ((2*p+3)::clockSweep 2 R)
        rw [E]
        exact ⟨by omega,HD,Bnext⟩
    have LN : 2≤(agedShortChainOne p R).length := by simp only [agedShortChainOne,List.length_cons,clockSweep_length]; omega
    exact ⟨LR,clockBudgetMono (by omega) _ B0,ih q (agedShortChainOne p R) LN BW HQ⟩

#print axioms agedShortChainBudgetOfReserve

theorem agedShortReserveClosed (k : Nat) :
    agedShortReserve k=(2*4^k-2)/3 := by
  have E : 3*agedShortReserve k+2=2*4^k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [agedShortReserve,Nat.pow_succ]
      omega
  omega

#print axioms agedShortReserveClosed
