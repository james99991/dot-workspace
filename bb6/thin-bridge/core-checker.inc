section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Parse exactly the O2-separated tail of a B-core clock packet. -/
def bCertDecode : List (TokR × Nat) → Option (List Nat)
  | [] => some []
  | (.O,1)::(.W,b)::R => (bCertDecode R).map (b :: ·)
  | _ => none

theorem bCertDecode_sound (T : List (TokR × Nat)) (R : List Nat)
    (e : bCertDecode T=some R) : T=corePack R := by
  induction T using bCertDecode.induct generalizing R with
  | case1 => simp [bCertDecode] at e; simp [e,corePack]
  | case2 b T ih =>
    rw [bCertDecode] at e
    cases z : bCertDecode T with
    | none => simp [z] at e
    | some U =>
      simp only [z,Option.map_some,Option.some.injEq] at e
      rw [←e,corePack,ih _ z]
  | case3 => simp_all [bCertDecode]

def bCertCheckedClock (short : Bool) (outLeft : List (TokL × Nat)) (b : Nat)
    (T : List (TokR × Nat)) : Option (Nat × Config) :=
  match bCertDecode T with
  | none => none
  | some R =>
    let fee := if short then 2 else 4
    if checkClockBudgetAged fee (b::R) then
      match clockSweep fee (b::R) with
      | [] => none
      | d::S =>
        some (if short then shortCount R.length else coreCount R.length,
          ⟨.mBR,outLeft,(.W,d+1)::corePack S⟩)
    else
      none

def bCertCore : Config → Option (Nat × Config)
  | ⟨.mBR,(.O,2)::(.W,a+2)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,b)::R⟩ =>
    bCertCheckedClock false ((.O,1)::(.W,a+1)::L) b R
  | ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,a)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,b)::R⟩ =>
    bCertCheckedClock true ((.O,1)::(.W,a+1)::L) b R
  | _ => none

theorem bCertCore_sound {n k : Nat} {s t : Config}
    (eq : bCertCore s=some (k,t)) (h : MacroAt n s) : MacroAt (n+k) t := by
  unfold bCertCore at eq
  split at eq
  next a L b R =>
    unfold bCertCheckedClock at eq
    cases dec : bCertDecode R with
    | none => simp [dec] at eq
    | some P =>
      simp only [dec,Bool.false_eq_true,ite_false] at eq
      split at eq
      next hb =>
        obtain ⟨d,S,sw,plan⟩ := corePlanOfBudget b P (checkClockBudgetAgedSound _ _ hb)
        rw [sw,Option.some.injEq,Prod.mk.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        rw [bCertDecode_sound R P dec] at h
        exact (plan.run a n L h).1
      next => contradiction
  next a L b R =>
    unfold bCertCheckedClock at eq
    cases dec : bCertDecode R with
    | none => simp [dec] at eq
    | some P =>
      simp only [dec,ite_true] at eq
      split at eq
      next hb =>
        obtain ⟨d,S,sw,plan⟩ := shortCorePlanOfBudget b P (checkClockBudgetAgedSound _ _ hb)
        rw [sw,Option.some.injEq,Prod.mk.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        rw [bCertDecode_sound R P dec] at h
        exact (plan.run a n L h).1
      next => contradiction
  next => contradiction

def bCertTick (s : Config) : Option (Nat × Config) :=
  match bCertCore s with
  | some p => some p
  | none => (stepMacro s).map (fun t => (1,t))

theorem bCertTick_sound {n k : Nat} {s t : Config}
    (eq : bCertTick s=some (k,t)) (h : MacroAt n s) : MacroAt (n+k) t := by
  unfold bCertTick at eq
  split at eq
  next p c => exact bCertCore_sound (c.trans eq) h
  next c =>
    cases a : stepMacro s with
    | none => simp [a] at eq
    | some v =>
      simp only [a,Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact .next h a

/-- The arithmetic certifier may use a checked B core or a single exact macro. -/
def bCertRun : Nat → Config → Option (Nat × Config)
  | 0,s => some (0,s)
  | k+1,s =>
    match bCertTick s with
    | none => none
    | some (a,t) =>
      match bCertRun k t with
      | none => none
      | some (b,u) => some (a+b,u)

theorem bCertRun_sound (calls : Nat) {n k : Nat} {s t : Config}
    (eq : bCertRun calls s=some (k,t)) (h : MacroAt n s) : MacroAt (n+k) t := by
  induction calls generalizing n k s with
  | zero =>
    simp only [bCertRun,Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    simpa using h
  | succ k ih =>
    simp only [bCertRun] at eq
    cases a : bCertTick s with
    | none => simp [a] at eq
    | some p =>
      obtain ⟨c,u⟩ := p
      simp only [a,Option.bind_some] at eq
      cases b : bCertRun k u with
      | none => simp [b] at eq
      | some p =>
        obtain ⟨d,v⟩ := p
        simp only [b,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        rw [←Nat.add_assoc]
        exact ih b (bCertTick_sound a h)

#print axioms bCertRun_sound
end
