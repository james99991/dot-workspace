import H452GatePreimage

/- An obstruction to exact finite-depth saturation, not to an
inductive language. The inputs below are explicitly prepared. -/
namespace BB6.H452.GateCalendar
open BB6.H452.Backward
open BB6.H452.GatePreimage

def stored : Nat → List Bool → List Bool
  | 0,L => [false,true,false]++L
  | n+1,L => [true,true,false]++stored n L

def entrance (n : Nat) (L R : List Bool) : Word :=
  ⟨false,stored n L,R⟩

private theorem leftStep (q t : Mode) (w : Bool) (x : Word)
    (h : instruction q x.head=some (w,-1,t)) :
    step (literal q x)=some (literal t (leftMove w x)) := by
  change (instruction q x.head).map _=some _
  rw [h]
  simp [literal,cellsLeft]

theorem ticksAdd (a b : Nat) (s : Cfg) :
    ticks (a+b) s=(ticks a s).bind (ticks b) := by
  induction a generalizing s with
  | zero => simp [ticks]
  | succ a ih =>
    rw [Nat.succ_add]
    cases h : step s with
    | none => simp [ticks,h]
    | some t => simp [ticks,h,ih]

theorem firstC (n : Nat) (L R : List Bool) :
    ticks 1 (literal .E (entrance (n+1) L R)) =
       some (literal .C ⟨true,true::false::stored n L,true::R⟩) := by
  change step (literal .E (entrance (n+1) L R))=_
  rw [leftStep .E .C true _ rfl]
  rfl

theorem thenD (n : Nat) (L R : List Bool) :
    ticks 2 (literal .E (entrance (n+1) L R)) =
       some (literal .D ⟨true,false::stored n L,true::true::R⟩) := by
  rw [show 2=1+1 by rfl,ticksAdd,firstC,Option.bind_some]
  rw [ticks,leftStep .C .D true _ rfl]
  rfl

theorem oneBlock (n : Nat) (L R : List Bool) :
    ticks 3 (literal .E (entrance (n+1) L R)) =
       some (literal .E (entrance n L ([false,true,true]++R))) := by
  rw [show 3=2+1 by rfl,ticksAdd,thenD,Option.bind_some]
  rw [ticks,leftStep .D .E false _ rfl]
  rfl

theorem baseGate (L R : List Bool) :
    OddCPre (literal .E (entrance 0 L R)) := by
  refine ⟨Or.inr rfl,rfl,rfl,0,?_,rfl⟩
  intro i hi hu
  have E : i=1 := by omega
  subst i
  rfl

theorem reachesAtThreeN (n : Nat) (L R : List Bool) :
    ∃ t, ticks (3*n) (literal .E (entrance n L R))=some t ∧ OddCPre t := by
  induction n generalizing R with
  | zero => exact ⟨_,rfl,baseGate L R⟩
  | succ n ih =>
    obtain ⟨t,Z,H⟩ := ih ([false,true,true]++R)
    exact ⟨t,by rw [show 3*(n+1)=3+3*n by omega,ticksAdd,oneBlock,Option.bind_some]; exact Z,H⟩

theorem noEarlierGate (n : Nat) (L R : List Bool) (k : Nat) (bound : k<3*n)
    {t : Cfg} (h : ticks k (literal .E (entrance n L R))=some t) : ¬ OddCPre t := by
  induction n generalizing R k t with
  | zero => omega
  | succ n ih =>
    by_cases small : k<3
    · have X : k=0 ∨ k=1 ∨ k=2 := by omega
      rcases X with rfl|rfl|rfl
      · change some (literal .E (entrance (n+1) L R))=some t at h
        have E := Option.some.inj h
        subst t
        intro p
        have z := p.2.2.1
        cases z
      · rw [firstC] at h
        have E := Option.some.inj h
        subst t
        rintro ⟨(q|q),_⟩ <;> cases q
      · rw [thenD] at h
        have E := Option.some.inj h
        subst t
        rintro ⟨(q|q),_⟩ <;> cases q
    · rw [show k=3+(k-3) by omega,ticksAdd,oneBlock,Option.bind_some] at h
      exact ih _ (k-3) (by omega) h

/-- All visits to C in the family have a 1 under the head and a 1
immediately to its left. They evade both kinds of existing C
clamps (head-zero cylinders, or all-zero-left escape). -/
theorem cVisits (n : Nat) (L R : List Bool) (k : Nat) (bound : k≤3*n)
    {t : Cfg} (h : ticks k (literal .E (entrance n L R))=some t) (q : t.mode=.C) :
    t.tape 0=true ∧ t.tape (-1)=true := by
  induction n generalizing R k t with
  | zero =>
    have E : k=0 := by omega
    subst k
    change some (literal .E (entrance 0 L R))=some t at h
    have X := Option.some.inj h
    subst t
    cases q
  | succ n ih =>
    by_cases small : k<3
    · have X : k=0 ∨ k=1 ∨ k=2 := by omega
      rcases X with rfl|rfl|rfl
      · change some (literal .E (entrance (n+1) L R))=some t at h
        have E := Option.some.inj h
        subst t
        cases q
      · rw [firstC] at h
        have E := Option.some.inj h
        subst t
        exact ⟨rfl,rfl⟩
      · rw [thenD] at h
        have E := Option.some.inj h
        subst t
        cases q
    · rw [show k=3+(k-3) by omega,ticksAdd,oneBlock,Option.bind_some] at h
      exact ih _ (k-3) (by omega) h q

def GateWithin (n : Nat) (s : Cfg) : Prop :=
  ∃ k≤n, ∃ t, ticks k s=some t ∧ OddCPre t

theorem exactLayersStrictEveryThree (n : Nat) :
    ∃ s, GateWithin (3*(n+1)) s ∧ ¬ GateWithin (3*n) s := by
  refine ⟨literal .E (entrance (n+1) [] []),?_,?_⟩
  · obtain ⟨t,Z,H⟩ := reachesAtThreeN (n+1) [] []
    exact ⟨3*(n+1),by omega,t,Z,H⟩
  · rintro ⟨k,B,t,Z,H⟩
    exact noEarlierGate (n+1) [] [] k (by omega) Z H

private theorem withinSucc (n : Nat) (s : Cfg) :
    GateWithin (n+1) s ↔ OddCPre s ∨ ∃ t, step s=some t ∧ GateWithin n t := by
  constructor
  · rintro ⟨k,B,u,H,g⟩
    cases k with
    | zero =>
      change some s=some u at H
      cases H
      exact Or.inl g
    | succ k =>
      cases f : step s with
      | none => simp [ticks,f] at H
      | some t =>
        exact Or.inr ⟨t,rfl,k,by omega,u,by simpa [ticks,f] using H,g⟩
  · rintro (g|⟨t,st,k,B,u,H,g⟩)
    · exact ⟨0,by omega,s,rfl,g⟩
    · exact ⟨k+1,by omega,u,by simpa [ticks,st] using H,g⟩

theorem primitiveGateStagesNeverFix (n : Nat) :
    ¬ (∀ s, GateWithin (n+1) s ↔ GateWithin n s) := by
  intro fix
  have stable (k : Nat) (s : Cfg) : GateWithin (n+k) s ↔ GateWithin n s := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih =>
      rw [show n+(k+1)=n+k+1 by omega,withinSucc]
      rw [←fix s,withinSucc]
      constructor
      · rintro (g|⟨t,st,h⟩)
        · exact Or.inl g
        · exact Or.inr ⟨t,st,(ih t).mp h⟩
      · rintro (g|⟨t,st,h⟩)
        · exact Or.inl g
        · exact Or.inr ⟨t,st,(ih t).mpr h⟩
  let s := literal .E (entrance (n+1) [] [])
  obtain ⟨t,Z,H⟩ := reachesAtThreeN (n+1) [] []
  have A : GateWithin (n+(3*(n+1)-n)) s :=
    ⟨3*(n+1),by omega,t,Z,H⟩
  obtain ⟨k,B,u,Y,G⟩ := (stable (3*(n+1)-n) s).mp A
  exact noEarlierGate (n+1) [] [] k (by omega) Y G

#print axioms primitiveGateStagesNeverFix
#print axioms reachesAtThreeN
#print axioms noEarlierGate
#print axioms cVisits
#print axioms exactLayersStrictEveryThree
end BB6.H452.GateCalendar
