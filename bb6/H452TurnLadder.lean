import H452TurnProvenance
import H452MixedTiles

/- Prepared tapes with arbitrarily many genuine reversals before
D1's counterpart, the undefined F0 query, on this H452 table.
This is not a blank-tape witness. -/
namespace BB6.H452.TurnLadder
open BB6.H452.Backward
open BB6.H452.GatePreimage
open BB6.H452.DirectionalStar
open BB6.H452.MixedTiles

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def traced : Nat → WordCfg → Option (List Bool × WordCfg)
  | 0,s => some ([],s)
  | n+1,s =>
    match instruction s.1 s.2.head with
    | some (w,d,q) =>
      let u := (q,if d=1 then rightMove w s.2 else leftMove w s.2)
      (traced n u).map fun (ds,v) => (decide (d=1)::ds,v)
    | none => none

theorem tracedExit (n : Nat) (s : WordCfg) :
    (traced n s).map Prod.snd=wordTicks n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases E : instruction s.1 s.2.head with
    | none => simp [traced,wordTicks,wordStep,E] <;> rfl
    | some op =>
      obtain ⟨w,d,q⟩ := op
      let u := (q,if d=1 then rightMove w s.2 else leftMove w s.2)
      have I := ih u
      rw [traced,wordTicks,wordStep,E]
      change ((traced n u).map _).map Prod.snd=wordTicks n u
      cases J : traced n u <;> simpa [J] using I

theorem tracedAppend {m n : Nat} {s t u : WordCfg} {a b : List Bool}
    (H : traced m s=some (a,t)) (K : traced n t=some (b,u)) :
    traced (m+n) s=some (a++b,u) := by
  induction m generalizing s a with
  | zero =>
    have E : []=a ∧ s=t := by simpa [traced] using H
    rcases E with ⟨rfl,rfl⟩
    simpa using K
  | succ m ih =>
    cases E : instruction s.1 s.2.head with
    | none => simp [traced,E] at H
    | some op =>
      obtain ⟨w,d,q⟩ := op
      let r := (q,if d=1 then rightMove w s.2 else leftMove w s.2)
      rw [traced,E] at H
      change (traced m r).map _=some (a,t) at H
      cases T : traced m r with
      | none => simp [T] at H
      | some z =>
        obtain ⟨ds,v⟩ := z
        have HH : decide (d=1)::ds=a ∧ v=t := by simpa [T] using H
        obtain ⟨rfl,rfl⟩ := HH
        rw [Nat.succ_add,traced,E]
        change (traced (m+n) r).map _=_
        simp [ih T]

def tile : List Bool := [true,true,false,false,false]
def marks : List Bool := [true,true,false,true,true]
def cap : List Bool := [true,false,false,true,false]
def tileClock : List Bool :=
  [false,false,false,true,false,false,true,true,true,true,false,false,false,false,false]
def capClock : List Bool := [false,false,true,false,false,false]

private theorem tileTrace (L R : List Bool) :
    traced 15 (.D,leftEntry (tile++L) R)=
      some (tileClock,(.D,leftEntry L (marks++R))) := rfl

private theorem capTrace (L R : List Bool) :
    traced 6 (.D,leftEntry (cap++L) R)=
      some (capClock,(.F,⟨false,L,[false,true,false,false]++R⟩)) := rfl

private theorem sameCopies (a : List Bool) (n : Nat) :
    copies a n++a=a++copies a n := by
  induction n with
  | zero => simp [copies]
  | succ k ih =>
    change (a++copies a k)++a=a++(a++copies a k)
    rw [List.append_assoc,ih]

theorem repeatTrace (n : Nat) (L R : List Bool) :
    traced (15*n) (.D,leftEntry (copies tile n++L) R)=
      some (copies tileClock n,(.D,leftEntry L (copies marks n++R))) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [show 15*(n+1)=15+15*n by omega]
    change traced (15+15*n) (.D,leftEntry ((tile++copies tile n)++L) R)=
      some (tileClock++copies tileClock n,(.D,leftEntry L (copies marks (n+1)++R)))
    rw [List.append_assoc]
    have K := tracedAppend (tileTrace (copies tile n++L) R) (ih (marks++R))
    have R' : copies marks n++(marks++R)=copies marks (n+1)++R := by
      rw [←List.append_assoc,sameCopies,copies]
    rw [R'] at K
    exact K

theorem haltingTrace (n : Nat) (L R : List Bool) :
    traced (15*n+6) (.D,leftEntry (copies tile n++(cap++L)) R)=
      some (copies tileClock n++capClock,(.F,⟨false,L,[false,true,false,false]++(copies marks n++R)⟩)) :=
  tracedAppend (repeatTrace n (cap++L) R) (capTrace L (copies marks n++R))

def turnsFrom (b : Bool) : List Bool → Nat
  | [] => 0
  | a::w => (if a=b then 0 else 1)+turnsFrom a w

private theorem tileTurns (xs : List Bool) :
    turnsFrom false (tileClock++xs)=4+turnsFrom false xs := by
  simp [tileClock,turnsFrom]
  omega

theorem exactReversals (n : Nat) : turnsFrom false (copies tileClock n++capClock)=4*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,List.append_assoc,tileTurns,ih]
    omega

inductive Segments : Nat → List Bool → Prop
  | nil : Segments 0 []
  | cons {r n : Nat} {d : Bool} {ds : List Bool} :
      0<n → Segments r ds → Segments (r+1) (List.replicate n d++ds)

private theorem flatTurn (prev d : Bool) (n : Nat) (xs : List Bool) (H : 0<n) :
    turnsFrom prev (List.replicate n d++xs) ≤ 1+turnsFrom d xs := by
  cases n with
  | zero => omega
  | succ n =>
    have M : turnsFrom d (List.replicate n d++xs)=turnsFrom d xs := by
      induction n with
      | zero => rfl
      | succ n ih => simpa [List.replicate_succ,turnsFrom] using ih
    simp [List.replicate_succ,turnsFrom,M]
    split <;> omega

theorem turnsBound {n : Nat} {s : List Bool} (H : Segments n s) (d : Bool) :
    turnsFrom d s≤n := by
  induction H generalizing d with
  | nil => exact Nat.le_refl _
  | @cons r n e ds N S ih =>
    have R := flatTurn d e n ds N
    have B := ih e
    omega

theorem noFewPasses (n k : Nat) (H : k<4*n+2) :
    ¬ Segments k (copies tileClock n++capClock) := by
  intro S
  have B := turnsBound S false
  rw [exactReversals] at B
  omega

theorem preparedStop (n : Nat) (L R : List Bool) :
    ∃ t, ticks (15*n+6) (literal .D (leftEntry (copies tile n++(cap++L)) R))=some t
      ∧ step t=none := by
  have H := tracedExit (15*n+6) (.D,leftEntry (copies tile n++(cap++L)) R)
  rw [haltingTrace] at H
  have Z := wordTicksCorrect (15*n+6) (.D,leftEntry (copies tile n++(cap++L)) R)
  rw [←H] at Z
  exact ⟨_,Z.symm,rfl⟩

/-- The suffix after the first three left steps of a tile. This
starts at a genuine right turn, not halfway through a sweep. -/
def firstTurn (L R : List Bool) : Word :=
  ⟨false,false::L,[true,false,false]++R⟩

def turnClock : List Bool :=
  [true,false,false,true,true,true,true,false,false,false,false,false]

theorem firstTurnShape (L R : List Bool) :
    TurnProvenance.BeforeTurn true .C (firstTurn L R) :=
  (TurnProvenance.turnsRight .C _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))

private theorem finishTile (L R : List Bool) :
    traced 12 (.C,firstTurn L R) =
      some (turnClock,(.D,leftEntry L (marks++R))) := rfl

theorem haltsFromActualTurnTrace (n : Nat) (L R : List Bool) :
    traced (12+(15*n+6)) (.C,firstTurn (copies tile n++(cap++L)) R)=
      some (turnClock++(copies tileClock n++capClock),
        (.F,⟨false,L,[false,true,false,false]++(copies marks n++(marks++R))⟩)) :=
  tracedAppend (finishTile _ _) (haltingTrace n L (marks++R))

theorem exactReversalsFromActualTurn (n : Nat) :
    turnsFrom true (turnClock++(copies tileClock n++capClock))=4*n+5 := by
  have E := exactReversals n
  simp [turnClock,turnsFrom,E] <;> omega

theorem noFewPassesFromActualTurn (n k : Nat) (H : k<4*n+5) :
    ¬ Segments k (turnClock++(copies tileClock n++capClock)) := by
  intro S
  have B := turnsBound S true
  rw [exactReversalsFromActualTurn] at B
  omega

theorem preparedStopFromActualTurn (n : Nat) (L R : List Bool) :
    ∃ t, ticks (12+(15*n+6)) (literal .C (firstTurn (copies tile n++(cap++L)) R))=some t
      ∧ step t=none := by
  have H := tracedExit (12+(15*n+6)) (.C,firstTurn (copies tile n++(cap++L)) R)
  rw [haltsFromActualTurnTrace] at H
  have Z := wordTicksCorrect (12+(15*n+6)) (.C,firstTurn (copies tile n++(cap++L)) R)
  rw [←H] at Z
  exact ⟨_,Z.symm,rfl⟩

private theorem stopUndefinedLater {s : Cfg} (H : step s=none) (n : Nat) :
    ticks (n+1) s=none := by simp [ticks,H]

private theorem haltTimeUnique {s t u : Cfg} {n m : Nat}
    (T : ticks n s=some t) (H : step t=none)
    (U : ticks m s=some u) (K : step u=none) : n=m := by
  by_cases B : n=m
  · exact B
  by_cases C : n<m
  · rw [show m=n+(m-n-1+1) by omega,BB6.H452.GateCalendar.ticksAdd,T,Option.bind_some,
      stopUndefinedLater H] at U
    contradiction
  · rw [show n=m+(n-m-1+1) by omega,BB6.H452.GateCalendar.ticksAdd,U,Option.bind_some,
      stopUndefinedLater K] at T
    contradiction

def StopsInSegments (k : Nat) (s : WordCfg) : Prop :=
  ∃ (n : Nat) (d : List Bool) (t : WordCfg),
    traced n s=some (d,t) ∧ step (denote t)=none ∧ Segments k d

theorem noBoundedSegmentStop (n k : Nat) (H : k<4*n+5) (L R : List Bool) :
    ¬ StopsInSegments k (.C,firstTurn (copies tile n++(cap++L)) R) := by
  rintro ⟨m,d,t,E,F,S⟩
  let init : WordCfg := (.C,firstTurn (copies tile n++(cap++L)) R)
  have V := tracedExit m init
  change traced m init=some (d,t) at E
  rw [E,Option.map_some] at V
  have W := wordTicksCorrect m init
  rw [←V,Option.map_some] at W
  obtain ⟨u,T,U⟩ := preparedStopFromActualTurn n L R
  have K := haltTimeUnique W.symm F T U
  rw [K,haltsFromActualTurnTrace] at E
  have Q : turnClock++(copies tileClock n++capClock)=d :=
    congrArg Prod.fst (Option.some.inj E)
  rw [←Q] at S
  exact noFewPassesFromActualTurn n k H S

#print axioms noBoundedSegmentStop
#print axioms firstTurnShape
#print axioms exactReversalsFromActualTurn
#print axioms noFewPassesFromActualTurn
#print axioms preparedStopFromActualTurn
#print axioms haltingTrace
#print axioms exactReversals
#print axioms noFewPasses
#print axioms preparedStop
end BB6.H452.TurnLadder
