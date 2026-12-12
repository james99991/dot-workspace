import H452DirectionalStar

namespace BB6.H452.MixedTiles
open BB6.H452.Backward
open BB6.H452.GatePreimage
open BB6.H452.DirectionalStar

def WordCfg := Mode × Word

def denote (s : WordCfg) : Cfg := literal s.1 s.2

def wordStep (s : WordCfg) : Option WordCfg :=
  (instruction s.1 s.2.head).map fun (w,d,z) =>
    (z,if d=1 then rightMove w s.2 else leftMove w s.2)

private theorem knownDirection {q t : Mode} {b w : Bool} {d : Int}
    (h : instruction q b=some (w,d,t)) : d=1 ∨ d=(-1) := by
  cases q <;> cases b <;> simp [instruction] at h <;> omega

theorem wordStepCorrect (s : WordCfg) :
    (wordStep s).map denote=step (denote s) := by
  obtain ⟨q,x⟩ := s
  change ((instruction q x.head).map _).map denote=(instruction q x.head).map _
  cases i : instruction q x.head with
  | none => rfl
  | some op =>
    obtain ⟨w,d,t⟩ := op
    rcases knownDirection i with rfl|rfl
    · change some (literal t (rightMove w x))=some ⟨t,moved 1 w (cells x)⟩
      rw [literal,cellsRight]
    · change some (literal t (leftMove w x))=some ⟨t,moved (-1) w (cells x)⟩
      rw [literal,cellsLeft]

def wordTicks : Nat → WordCfg → Option WordCfg
  | 0,s => some s
  | n+1,s => (wordStep s).bind (wordTicks n)

theorem wordTicksCorrect (n : Nat) (s : WordCfg) :
    (wordTicks n s).map denote=ticks n (denote s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have H := wordStepCorrect s
    cases i : wordStep s with
    | none => simp [i] at H; simp [ticks,wordTicks,i,←H]
    | some t =>
      simp only [i,Option.map_some] at H
      simp [ticks,wordTicks,i,←H,ih]

open BB6.H452.GateCalendar (ticksAdd)

/-- Composition works even when a finite tile turns inside its
own segment. Its fixed-length contract preserves both opaque
tape tails, allowing any number of repetitions. -/
theorem rightTileRepeat {q : Mode} {input output : List Bool} {clock : Nat}
    (h : ∀ tail L, ticks clock (literal q (rightEntry (input++tail) L))=
      some (literal q (rightEntry tail (output.reverse++L))))
    (n : Nat) (tail L : List Bool) :
    ticks (clock*n) (literal q (rightEntry (copies input n++tail) L))=
      some (literal q (rightEntry tail ((copies output n).reverse++L))) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [show clock*(n+1)=clock+clock*n by rw [Nat.mul_succ,Nat.add_comm],ticksAdd]
    change (ticks clock (literal q (rightEntry ((input++copies input n)++tail) L))).bind
      (ticks (clock*n))=some (literal q (rightEntry tail ((output++copies output n).reverse++L)))
    rw [List.append_assoc,h,Option.bind_some,ih,List.reverse_append,List.append_assoc]

theorem leftTileRepeat {q : Mode} {input output : List Bool} {clock : Nat}
    (h : ∀ tail R, ticks clock (literal q (leftEntry (input++tail) R))=
      some (literal q (leftEntry tail (output.reverse++R))))
    (n : Nat) (tail R : List Bool) :
    ticks (clock*n) (literal q (leftEntry (copies input n++tail) R))=
      some (literal q (leftEntry tail ((copies output n).reverse++R))) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [show clock*(n+1)=clock+clock*n by rw [Nat.mul_succ,Nat.add_comm],ticksAdd]
    change (ticks clock (literal q (leftEntry ((input++copies input n)++tail) R))).bind
      (ticks (clock*n))=some (literal q (leftEntry tail ((output++copies output n).reverse++R)))
    rw [List.append_assoc,h,Option.bind_some,ih,List.reverse_append,List.append_assoc]

theorem rightTileAppend {q : Mode} {a b c d : List Bool} {m n : Nat}
    (f : ∀ tail L, ticks m (literal q (rightEntry (a++tail) L))=
      some (literal q (rightEntry tail (b.reverse++L))))
    (g : ∀ tail L, ticks n (literal q (rightEntry (c++tail) L))=
      some (literal q (rightEntry tail (d.reverse++L)))) (tail L : List Bool) :
    ticks (m+n) (literal q (rightEntry ((a++c)++tail) L))=
      some (literal q (rightEntry tail ((b++d).reverse++L))) := by
  rw [ticksAdd,List.append_assoc,f,Option.bind_some,g,List.reverse_append,List.append_assoc]

theorem leftTileAppend {q : Mode} {a b c d : List Bool} {m n : Nat}
    (f : ∀ tail R, ticks m (literal q (leftEntry (a++tail) R))=
      some (literal q (leftEntry tail (b.reverse++R))))
    (g : ∀ tail R, ticks n (literal q (leftEntry (c++tail) R))=
      some (literal q (leftEntry tail (d.reverse++R)))) (tail R : List Bool) :
    ticks (m+n) (literal q (leftEntry ((a++c)++tail) R))=
      some (literal q (leftEntry tail ((b++d).reverse++R))) := by
  rw [ticksAdd,List.append_assoc,f,Option.bind_some,g,List.reverse_append,List.append_assoc]

#print axioms rightTileAppend
#print axioms leftTileAppend
#print axioms rightTileRepeat
#print axioms leftTileRepeat

/-- These fixed mixed-direction tiles never read a cell outside the
tile before returning to the same mode and leaving its far side.
The visible adjacent lists remain symbolic. -/
theorem tileAR0 (tail other : List Bool) :
    ticks 8 (literal .A (rightEntry ([false,true,false,true]++tail) other))=
      some (literal .A (rightEntry tail ([true,false,true,true]++other))) := by
  have E : wordTicks 8 (.A,rightEntry ([false,true,false,true]++tail) other)=
      some (.A,rightEntry tail ([true,false,true,true]++other)) := rfl
  have H := wordTicksCorrect 8 (.A,rightEntry ([false,true,false,true]++tail) other)
  rw [E] at H
  exact H.symm

#print axioms tileAR0
theorem tileAR1 (tail other : List Bool) :
    ticks 6 (literal .A (rightEntry ([false,true,true,false]++tail) other))=
      some (literal .A (rightEntry tail ([true,false,false,true]++other))) := by
  have E : wordTicks 6 (.A,rightEntry ([false,true,true,false]++tail) other)=
      some (.A,rightEntry tail ([true,false,false,true]++other)) := rfl
  have H := wordTicksCorrect 6 (.A,rightEntry ([false,true,true,false]++tail) other)
  rw [E] at H
  exact H.symm

#print axioms tileAR1
theorem tileBL0 (tail other : List Bool) :
    ticks 25 (literal .B (leftEntry ([false,true,true,false,false,true,true,false,true]++tail) other))=
      some (literal .B (leftEntry tail ([false,false,true,true,false,true,true,true,true]++other))) := by
  have E : wordTicks 25 (.B,leftEntry ([false,true,true,false,false,true,true,false,true]++tail) other)=
      some (.B,leftEntry tail ([false,false,true,true,false,true,true,true,true]++other)) := rfl
  have H := wordTicksCorrect 25 (.B,leftEntry ([false,true,true,false,false,true,true,false,true]++tail) other)
  rw [E] at H
  exact H.symm

#print axioms tileBL0
theorem tileBL1 (tail other : List Bool) :
    ticks 19 (literal .B (leftEntry ([false,true,true,true,false,false,false,true,true]++tail) other))=
      some (literal .B (leftEntry tail ([false,false,true,true,false,true,true,true,true]++other))) := by
  have E : wordTicks 19 (.B,leftEntry ([false,true,true,true,false,false,false,true,true]++tail) other)=
      some (.B,leftEntry tail ([false,false,true,true,false,true,true,true,true]++other)) := rfl
  have H := wordTicksCorrect 19 (.B,leftEntry ([false,true,true,true,false,false,false,true,true]++tail) other)
  rw [E] at H
  exact H.symm

#print axioms tileBL1
theorem tileBR0 (tail other : List Bool) :
    ticks 8 (literal .B (rightEntry ([true,false,true,false]++tail) other))=
      some (literal .B (rightEntry tail ([true,true,false,true]++other))) := by
  have E : wordTicks 8 (.B,rightEntry ([true,false,true,false]++tail) other)=
      some (.B,rightEntry tail ([true,true,false,true]++other)) := rfl
  have H := wordTicksCorrect 8 (.B,rightEntry ([true,false,true,false]++tail) other)
  rw [E] at H
  exact H.symm

#print axioms tileBR0
theorem tileBR1 (tail other : List Bool) :
    ticks 6 (literal .B (rightEntry ([true,true,false,false]++tail) other))=
      some (literal .B (rightEntry tail ([true,true,false,false]++other))) := by
  have E : wordTicks 6 (.B,rightEntry ([true,true,false,false]++tail) other)=
      some (.B,rightEntry tail ([true,true,false,false]++other)) := rfl
  have H := wordTicksCorrect 6 (.B,rightEntry ([true,true,false,false]++tail) other)
  rw [E] at H
  exact H.symm

#print axioms tileBR1
theorem tileCL0 (tail other : List Bool) :
    ticks 24 (literal .C (leftEntry ([true,true,false,false,true,true,false,false]++tail) other))=
      some (literal .C (leftEntry tail ([true,false,true,true,false,true,true,true]++other))) := by
  have E : wordTicks 24 (.C,leftEntry ([true,true,false,false,true,true,false,false]++tail) other)=
      some (.C,leftEntry tail ([true,false,true,true,false,true,true,true]++other)) := rfl
  have H := wordTicksCorrect 24 (.C,leftEntry ([true,true,false,false,true,true,false,false]++tail) other)
  rw [E] at H
  exact H.symm

#print axioms tileCL0
theorem tileCL1 (tail other : List Bool) :
    ticks 18 (literal .C (leftEntry ([true,true,true,false,false,false,true,false]++tail) other))=
      some (literal .C (leftEntry tail ([true,false,true,true,false,true,true,true]++other))) := by
  have E : wordTicks 18 (.C,leftEntry ([true,true,true,false,false,false,true,false]++tail) other)=
      some (.C,leftEntry tail ([true,false,true,true,false,true,true,true]++other)) := rfl
  have H := wordTicksCorrect 18 (.C,leftEntry ([true,true,true,false,false,false,true,false]++tail) other)
  rw [E] at H
  exact H.symm

#print axioms tileCL1
theorem tileCR0 (tail other : List Bool) :
    ticks 6 (literal .C (rightEntry ([false,false,true,true]++tail) other))=
      some (literal .C (rightEntry tail ([false,false,true,true]++other))) := by
  have E : wordTicks 6 (.C,rightEntry ([false,false,true,true]++tail) other)=
      some (.C,rightEntry tail ([false,false,true,true]++other)) := rfl
  have H := wordTicksCorrect 6 (.C,rightEntry ([false,false,true,true]++tail) other)
  rw [E] at H
  exact H.symm

#print axioms tileCR0
theorem tileCR1 (tail other : List Bool) :
    ticks 9 (literal .C (rightEntry ([false,false,true,true,true]++tail) other))=
      some (literal .C (rightEntry tail ([false,false,false,true,true]++other))) := by
  have E : wordTicks 9 (.C,rightEntry ([false,false,true,true,true]++tail) other)=
      some (.C,rightEntry tail ([false,false,false,true,true]++other)) := rfl
  have H := wordTicksCorrect 9 (.C,rightEntry ([false,false,true,true,true]++tail) other)
  rw [E] at H
  exact H.symm

#print axioms tileCR1
theorem tileDL0 (tail other : List Bool) :
    ticks 15 (literal .D (leftEntry ([true,true,false,false,false]++tail) other))=
      some (literal .D (leftEntry tail ([true,true,false,true,true]++other))) := by
  have E : wordTicks 15 (.D,leftEntry ([true,true,false,false,false]++tail) other)=
      some (.D,leftEntry tail ([true,true,false,true,true]++other)) := rfl
  have H := wordTicksCorrect 15 (.D,leftEntry ([true,true,false,false,false]++tail) other)
  rw [E] at H
  exact H.symm

#print axioms tileDL0
theorem tileDL1 (tail other : List Bool) :
    ticks 24 (literal .D (leftEntry ([true,false,false,true,true,false,false,true]++tail) other))=
      some (literal .D (leftEntry tail ([true,true,false,true,true,false,true,true]++other))) := by
  have E : wordTicks 24 (.D,leftEntry ([true,false,false,true,true,false,false,true]++tail) other)=
      some (.D,leftEntry tail ([true,true,false,true,true,false,true,true]++other)) := rfl
  have H := wordTicksCorrect 24 (.D,leftEntry ([true,false,false,true,true,false,false,true]++tail) other)
  rw [E] at H
  exact H.symm

#print axioms tileDL1
theorem tileEL0 (tail other : List Bool) :
    ticks 22 (literal .E (leftEntry ([true,false,false,true,true,false]++tail) other))=
      some (literal .E (leftEntry tail ([false,true,true,false,true,true]++other))) := by
  have E : wordTicks 22 (.E,leftEntry ([true,false,false,true,true,false]++tail) other)=
      some (.E,leftEntry tail ([false,true,true,false,true,true]++other)) := rfl
  have H := wordTicksCorrect 22 (.E,leftEntry ([true,false,false,true,true,false]++tail) other)
  rw [E] at H
  exact H.symm

#print axioms tileEL0
theorem tileEL1 (tail other : List Bool) :
    ticks 24 (literal .E (leftEntry ([false,true,true,false,false,true,true,false]++tail) other))=
      some (literal .E (leftEntry tail ([false,true,true,false,true,true,true,true]++other))) := by
  have E : wordTicks 24 (.E,leftEntry ([false,true,true,false,false,true,true,false]++tail) other)=
      some (.E,leftEntry tail ([false,true,true,false,true,true,true,true]++other)) := rfl
  have H := wordTicksCorrect 24 (.E,leftEntry ([false,true,true,false,false,true,true,false]++tail) other)
  rw [E] at H
  exact H.symm

#print axioms tileEL1
end BB6.H452.MixedTiles
