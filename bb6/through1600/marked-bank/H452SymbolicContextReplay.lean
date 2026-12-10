import H452SymbolicCore

namespace BB6.H452.Symbolic

def addLeftContext (u : SL) (s : SymConfig) : SymConfig :=
  ⟨s.mode,s.L++u,s.R⟩

/-- Only use local context arguments on a truncated configuration whose
available left prefix satisfies the required lookahead. -/
def contextualReplay : List Bool → SymConfig → Option (Nat × SymConfig)
  | [], s => some (0,s)
  | f::fs, s =>
    if 7≤s.L.length then do
      let (a,t) ← tick f s
      let (b,z) ← contextualReplay fs t
      some (a+b,z)
    else none

def TickKeepsContext : Prop :=
  ∀ (f : Bool) (s t : SymConfig) (u : SL) (k : Nat),
    7≤s.L.length → tick f s=some (k,t) →
    tick f (addLeftContext u s)=some (k,addLeftContext u t)

/-- Separate the semantic frame argument (one tick) from the large
checked replay. There is no assumption on values, sizes, or tags on
the uninspected suffix itself. -/
theorem contextualReplay_sound (Frame : TickKeepsContext)
    (env : Nat → Nat) (u : SL) (fs : List Bool) {s t : SymConfig} {n k : Nat}
    (Run : contextualReplay fs s=some (k,t))
    (At : MacroAt n (interp env (addLeftContext u s))) :
    MacroAt (n+k) (interp env (addLeftContext u t)) := by
  induction fs generalizing s n k with
  | nil =>
    simp only [contextualReplay,Option.some.injEq,Prod.mk.injEq] at Run
    obtain ⟨rfl,rfl⟩ := Run
    simpa only [Nat.add_zero] using At
  | cons f fs ih =>
    by_cases H : 7≤s.L.length
    · cases V : tick f s with
      | none => simp [contextualReplay,H,V] at Run
      | some x =>
        obtain ⟨a,v⟩ := x
        cases R : contextualReplay fs v with
        | none => simp [contextualReplay,H,V,R] at Run
        | some y =>
          obtain ⟨b,w⟩ := y
          simp [contextualReplay,H,V,R] at Run
          obtain ⟨rfl,rfl⟩ := Run
          rw [←Nat.add_assoc]
          exact ih R (tick_sound env f (Frame f s v u a H V) At)
    · simp [contextualReplay,H] at Run

/-- The arithmetic of a B core sees no left context: only the already
constructed output is changed. The pattern selection in `core` is a
separate obligation. -/
theorem coreFinish_addLeftContext
    (short : Bool) (L u : SL) (b : Nat) (ts : List Nat) (T : SR) :
    coreFinish short (L++u) b ts T =
      (coreFinish short L b ts T).map (fun p => (p.1,addLeftContext u p.2)) := by
  cases V : decodeRails T with
  | none => simp [coreFinish,V]
  | some rails =>
    by_cases B : checkClockBudgetAged (if short then 2 else 4) (b::bases rails)=true
    · cases S : clockSweep (if short then 2 else 4) (b::bases rails) with
      | nil => simp [coreFinish,V,B,S]
      | cons c R => simp [coreFinish,V,B,S,addLeftContext]
    · simp [coreFinish,V,B]

#print axioms contextualReplay_sound
#print axioms coreFinish_addLeftContext
end BB6.H452.Symbolic
