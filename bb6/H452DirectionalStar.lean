import H452GateCalendar

namespace BB6.H452.DirectionalStar
open BB6.H452.Backward
open BB6.H452.GatePreimage
open BB6.H452.GateCalendar (ticksAdd)

/-- A finite word of instructions that move in one fixed direction.
The input/output words are both in the order the head visits. -/
inductive Burst (d : Int) : Mode → List Bool → List Bool → Mode → Prop
  | none (q : Mode) : Burst d q [] [] q
  | more {q t e : Mode} {b w : Bool} {i o : List Bool} :
      instruction q b=some (w,d,t) → Burst d t i o e →
      Burst d q (b::i) (w::o) e

def leftEntry (bits R : List Bool) : Word := ⟨read0 bits 0,tail0 bits,R⟩
def rightEntry (bits L : List Bool) : Word := ⟨read0 bits 0,L,tail0 bits⟩

private theorem leftStep (q t : Mode) (w : Bool) (x : Word)
    (h : instruction q x.head=some (w,-1,t)) :
    step (literal q x)=some (literal t (leftMove w x)) := by
  change (instruction q x.head).map _=some _
  rw [h]
  simp [literal,cellsLeft]

private theorem rightStep (q t : Mode) (w : Bool) (x : Word)
    (h : instruction q x.head=some (w,1,t)) :
    step (literal q x)=some (literal t (rightMove w x)) := by
  change (instruction q x.head).map _=some _
  rw [h]
  simp [literal,cellsRight]

theorem leftBurst {q t : Mode} {i o : List Bool} (h : Burst (-1) q i o t)
    (suffix R : List Bool) :
    ticks i.length (literal q (leftEntry (i++suffix) R))=
       some (literal t (leftEntry suffix (o.reverse++R))) := by
  induction h generalizing R with
  | none => rfl
  | @more q t e b w i o a h ih =>
    change ticks (i.length+1) (literal q (leftEntry (b::(i++suffix)) R))=_
    rw [ticks,leftStep q t w _ a,Option.bind_some]
    change ticks i.length (literal t (leftEntry (i++suffix) (w::R)))=_
    rw [ih,List.reverse_cons,List.append_assoc]
    rfl

theorem rightBurst {q t : Mode} {i o : List Bool} (h : Burst 1 q i o t)
    (suffix L : List Bool) :
    ticks i.length (literal q (rightEntry (i++suffix) L))=
       some (literal t (rightEntry suffix (o.reverse++L))) := by
  induction h generalizing L with
  | none => rfl
  | @more q t e b w i o a h ih =>
    change ticks (i.length+1) (literal q (rightEntry (b::(i++suffix)) L))=_
    rw [ticks,rightStep q t w _ a,Option.bind_some]
    change ticks i.length (literal t (rightEntry (i++suffix) (w::L)))=_
    rw [ih,List.reverse_cons,List.append_assoc]
    rfl

theorem burstAppend {d : Int} {q t e : Mode} {a b c f : List Bool}
    (h : Burst d q a b t) (j : Burst d t c f e) : Burst d q (a++c) (b++f) e := by
  induction h with
  | none => exact j
  | more op _ ih => exact .more op (ih j)

def copies (w : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => w++copies w n

theorem burstRepeat {d : Int} {q : Mode} {i o : List Bool} (h : Burst d q i o q) (n : Nat) :
    Burst d q (copies i n) (copies o n) q := by
  induction n with
  | zero => exact .none q
  | succ n ih => exact burstAppend h ih

theorem leftStarSound {q : Mode} {i o : List Bool} (h : Burst (-1) q i o q)
    (n : Nat) (suffix R : List Bool) :
    ticks (copies i n).length (literal q (leftEntry (copies i n++suffix) R))=
      some (literal q (leftEntry suffix ((copies o n).reverse++R))) :=
  leftBurst (burstRepeat h n) suffix R

theorem rightStarSound {q : Mode} {i o : List Bool} (h : Burst 1 q i o q)
    (n : Nat) (suffix L : List Bool) :
    ticks (copies i n).length (literal q (rightEntry (copies i n++suffix) L))=
      some (literal q (rightEntry suffix ((copies o n).reverse++L))) :=
  rightBurst (burstRepeat h n) suffix L

/-- All simple literal cycles travelling left without changing
direction, with their exact input and written words. -/
theorem cyclesLeft :
    Burst (-1) .A [true,true] [false,true] .A ∧
    Burst (-1) .B [false,true,true,true] [true,true,false,false] .B ∧
    Burst (-1) .C [true,true,false] [true,false,true] .C ∧
    Burst (-1) .C [true,true,true,false] [true,false,false,true] .C ∧
    Burst (-1) .D [true,false,true] [false,true,true] .D ∧
    Burst (-1) .D [true,true,false,true] [false,false,true,true] .D ∧
    Burst (-1) .E [false,true,true] [true,true,false] .E ∧
    Burst (-1) .E [true,false,true,true] [false,true,true,false] .E ∧
    Burst (-1) .F [true,true] [true,false] .F := by
  repeat' apply And.intro
  all_goals repeat' apply Burst.more rfl
  all_goals exact Burst.none _

/-- Rotations of the simple A/B/C right-going cycle. -/
theorem cyclesRight :
    Burst 1 .A [false,true,false] [true,false,true] .A ∧
    Burst 1 .B [true,false,false] [false,true,true] .B ∧
    Burst 1 .C [false,false,true] [true,true,false] .C := by
  repeat' apply And.intro
  all_goals repeat' apply Burst.more rfl
  all_goals exact Burst.none _

#print axioms leftStarSound
#print axioms rightStarSound
#print axioms cyclesLeft
#print axioms cyclesRight
end BB6.H452.DirectionalStar
