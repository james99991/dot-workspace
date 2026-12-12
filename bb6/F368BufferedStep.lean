import F368ThinGate

/- Bit-at-a-time refinement for the buffered F368 word scanner.
The output so far is the old far right in reverse spatial order.
Only its top P or Q packet is held in the scanner itself. The
distinction between Q and S remembers which packet is next.
No hypothesis constrains any farther left or right cells. -/
namespace BB6.F368.BufferedStep
open BB6.F368.TwoSweep
open BB6.F368.ThinGate

inductive Top where | p | q | s
  deriving DecidableEq, Repr
inductive Pending where | e | z | o | zz | zo | oz
  deriving DecidableEq, Repr

def Pending.word : Pending → List Bool
  | .e => []
  | .z => [false]
  | .o => [true]
  | .zz => [false,false]
  | .zo => [false,true]
  | .oz => [true,false]

def Top.word : Top → List Bool
  | .p => [true,false,true]
  | .q | .s => [false,true,true]

def Top.pushQ : Top → Top
  | .p => .q
  | _ => .s

def Top.ready (t : Top) (R : Side) : Prop :=
  match t with
  | .p => True
  | .q => ∃ T, R=P T
  | .s => ∃ T, R=Q T

def enterD (t : Top) (p : Pending) (L R : Side) : Zip :=
  d0 (pre p.word L) (pre t.word R)

inductive Command where
  | keep (ticks : Nat) (next : Top) (pending : Pending) (emitRev : List Bool)
  | done (ticks : Nat) (head : Bool) (leftPrefix : List Bool) (emitRev : List Bool)
  | stop (ticks : Nat) (emitRev : List Bool)
  deriving Repr

def act (t : Top) (pnd : Pending) (b : Bool) : Command :=
  match pnd,b with
  | .e, false => .keep 0 t .z []
  | .e, true => .keep 0 t .o []
  | .z, false => .keep 0 t .zz []
  | .z, true => .keep 0 t .zo []
  | .o, false => .keep 0 t .oz []
  | .o, true =>
    match t with
    | .p => .done 10 false [] (t.word.reverse++[false,true])
    | .q => .done 3 true [false] (t.word.reverse++[true])
    | .s => .keep 12 .p .zz []
  | .zz, b =>
    match t with
    | .p => .keep 12 .p (if b then .z else .o) [true,false]
    | .q | .s => .done 3 b [] (t.word.reverse++[true,false,true])
  | .zo, false => .keep 3 .p .e t.word.reverse
  | .zo, true => .stop 3 (t.word.reverse++[true,false,true])
  | .oz, b => .keep (if b then 5 else 7) t.pushQ .e t.word.reverse

def Command.ValidAt (a' : Command) (start : Zip) (L R : Side) : Prop :=
  match a' with
  | .keep k t p out =>
    let U := pre out.reverse R
    t.ready U ∧ zrun k start=some (enterD t p L U)
  | .done k x preL out => zrun k start=some (a x (pre preL L) (pre out.reverse R))
  | .stop k out => zrun k start=some (d1 L (pre out.reverse R))

private theorem pushedQReady (t : Top) (R : Side) : t.pushQ.ready (pre t.word R) := by
  cases t <;> exact ⟨R,rfl⟩

/-- Each complete bit-scanner command denotes the actual finite
literal run with full tape effect. Buffer-fill commands are zero
moves; the two thin commands write virtual pending bits. -/
theorem actSound (t : Top) (pnd : Pending) (b : Bool) (L R : Side)
    (H : t.ready R) : (act t pnd b).ValidAt (enterD t pnd (push b L) R) L R := by
  cases pnd with
  | e => cases b <;> exact ⟨H,rfl⟩
  | z => cases b <;> exact ⟨H,rfl⟩
  | o =>
    cases b with
    | false => exact ⟨H,rfl⟩
    | true =>
      cases t with
      | p => exact bOnP _ _
      | q =>
        obtain ⟨T,rfl⟩ := H
        exact bOnQP _ _
      | s =>
        obtain ⟨T,rfl⟩ := H
        refine ⟨trivial,?_⟩
        change zrun (3+9) (d0 (pre [true,true] L) (Q (Q T)))=_
        rw [zrunAdd,bOnQQ,Option.bind_some,enter]
        rfl
  | zz =>
    cases t with
    | p =>
      cases b
      all_goals
        refine ⟨trivial,?_⟩
        change zrun (3+9) (d0 (pre [false,false,_] L) (P R))=_
        rw [zrunAdd,fOnP,Option.bind_some,enter]
        rfl
    | q => exact fOnQ _ _ _
    | s => exact fOnQ _ _ _
  | zo =>
    cases b with
    | false => cases t <;> exact ⟨trivial,left010 _ _⟩
    | true => cases t <;> exact left011 _ _
  | oz =>
    cases t <;> exact ⟨pushedQReady _ _,left10 _ _ _⟩

/-- The neutral scanner's only qualified start consumes the 010
deposit and creates the first delayed P. It emits no bits yet. -/
theorem neutralStart (L R : Side) :
    zrun 3 (d0 (pre [false,true,false] L) R)=some (enterD .p .e L R) :=
  left010 L R

#print axioms actSound
#print axioms neutralStart
inductive Trace where
  | openRun (clock : Nat) (next : Top) (pending : Pending) (emitRev : List Bool)
  | doneRun (clock : Nat) (head : Bool) (remain : List Bool) (emitRev : List Bool)
  | stopRun (clock : Nat) (remain : List Bool) (emitRev : List Bool)
  deriving Repr

def Trace.front (r : Trace) (clock : Nat) (out : List Bool) : Trace :=
  match r with
  | .openRun k t p w => .openRun (clock+k) t p (out++w)
  | .doneRun k b l w => .doneRun (clock+k) b l (out++w)
  | .stopRun k l w => .stopRun (clock+k) l (out++w)

def Trace.clock : Trace → Nat
  | .openRun k .. | .doneRun k .. | .stopRun k .. => k

def Trace.endpoint (r : Trace) (L R : Side) : Zip :=
  match r with
  | .openRun _ t p w => enterD t p L (pre w.reverse R)
  | .doneRun _ b l w => a b (pre l L) (pre w.reverse R)
  | .stopRun _ l w => d1 (pre l L) (pre w.reverse R)

def Trace.ready (r : Trace) (R : Side) : Prop :=
  match r with
  | .openRun _ t _ w => t.ready (pre w.reverse R)
  | _ => True

def Trace.ValidAt (r : Trace) (start : Zip) (L R : Side) : Prop :=
  r.ready R ∧ zrun r.clock start=some (r.endpoint L R)

theorem Trace.frontClock (r : Trace) (k : Nat) (w : List Bool) :
    (r.front k w).clock=k+r.clock := by cases r <;> rfl

theorem Trace.frontEndpoint (r : Trace) (k : Nat) (w : List Bool) (L R : Side) :
    (r.front k w).endpoint L R=r.endpoint L (pre w.reverse R) := by
  cases r <;> simp [Trace.front,Trace.endpoint,List.reverse_append,preAppend]

theorem Trace.frontReady (r : Trace) (k : Nat) (w : List Bool) (R : Side) :
    (r.front k w).ready R=r.ready (pre w.reverse R) := by
  cases r <;> simp [Trace.front,Trace.ready,List.reverse_append,preAppend]

def stream (t : Top) (pnd : Pending) : List Bool → Trace
  | [] => .openRun 0 t pnd []
  | b::bs =>
    match act t pnd b with
    | .keep k u p w => (stream u p bs).front k w
    | .done k x ell w => .doneRun k x (ell++bs) w
    | .stop k w => .stopRun k bs w

theorem streamSound (t : Top) (pnd : Pending) (bs : List Bool) (L R : Side)
    (H : t.ready R) : (stream t pnd bs).ValidAt (enterD t pnd (pre bs L) R) L R := by
  induction bs generalizing t pnd R with
  | nil => exact ⟨H,rfl⟩
  | cons b bs ih =>
    have A := actSound t pnd b (pre bs L) R H
    cases C : act t pnd b with
    | keep k u p w =>
      rw [C] at A
      obtain ⟨J,K⟩ := A
      obtain ⟨G,Q⟩ := ih u p (pre w.reverse R) J
      unfold stream Trace.ValidAt
      rw [C,Trace.frontReady,Trace.frontClock,Trace.frontEndpoint]
      refine ⟨G,?_⟩
      change zrun (k+(stream u p bs).clock) (enterD t pnd (push b (pre bs L)) R)=_
      rw [zrunAdd,K,Option.bind_some]; exact Q
    | done k x ell w =>
      rw [C] at A
      refine ⟨?_,?_⟩ <;> simp only [stream,C,Trace.ready,Trace.clock,Trace.endpoint,preAppend]
      exact A
    | stop k w =>
      rw [C] at A
      refine ⟨?_,?_⟩ <;> simp only [stream,C,Trace.ready,Trace.clock,Trace.endpoint]
      exact A

def Top.mode : Top → Mode
  | .p => .p | .q => .qp | .s => .qq

def control (t : Top) : Pending → Scan
  | .e => .start t.mode | .z => .zero t.mode | .o => .one t.mode
  | .zz => .zz t.mode | .zo => .zo | .oz => .oz t.mode

def Command.control : Command → Scan
  | .keep _ t p _ => BufferedStep.control t p
  | .done .. => .exit
  | .stop .. => .hit

def Trace.control : Trace → Scan
  | .openRun _ t p _ => BufferedStep.control t p
  | .doneRun .. => .exit
  | .stopRun .. => .hit

theorem actControl (t : Top) (p : Pending) (b : Bool) :
    (act t p b).control=readBit (control t p) b := by cases t <;> cases p <;> cases b <;> rfl

theorem Trace.frontControl (r : Trace) (k : Nat) (w : List Bool) :
    (r.front k w).control=r.control := by cases r <;> rfl

theorem controlFinal (s : Scan) (h : s=.exit ∨ s=.hit) (bits : List Bool) :
    bits.foldl readBit s=s := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
    rcases h with rfl|rfl <;> exact ih

theorem streamControl (t : Top) (p : Pending) (bs : List Bool) :
    (stream t p bs).control=bs.foldl readBit (control t p) := by
  induction bs generalizing t p with
  | nil => rfl
  | cons b bs ih =>
    have H := actControl t p b
    change (stream t p (b::bs)).control=bs.foldl readBit (readBit (control t p) b)
    rw [←H]
    cases C : act t p b with
    | keep k u p' w =>
      rw [stream,C,Trace.frontControl]
      exact ih _ _
    | done k x ell w =>
      simp only [stream,C,Command.control,Trace.control]
      exact (controlFinal .exit (Or.inl rfl) bs).symm
    | stop k w =>
      simp only [stream,C,Command.control,Trace.control]
      exact (controlFinal .hit (Or.inr rfl) bs).symm

theorem zerosList (n : Nat) (s : Scan) :
    (List.replicate n false).foldl readBit s=feed n s zeroSide := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (List.replicate n false).foldl readBit (readBit s false)=_
    exact ih _

/-- Nine extra input zeros suffice globally, independent of the
remaining left width or the scanner's buffered mode. -/
theorem eofTerminal (t : Top) (p : Pending) (bs : List Bool) :
    (stream t p (bs++List.replicate 9 false)).control=.hit ∨
    (stream t p (bs++List.replicate 9 false)).control=.exit := by
  rw [streamControl,List.foldl_append,zerosList]
  exact zerosResolve _

theorem eofTerminal12 (t : Top) (p : Pending) (bs : List Bool) :
    (stream t p (bs++List.replicate 12 false)).control=.hit ∨
    (stream t p (bs++List.replicate 12 false)).control=.exit := by
  rw [streamControl,show List.replicate 12 false=
    List.replicate 9 false++List.replicate 3 false by rfl,←List.append_assoc,List.foldl_append]
  rcases eofTerminal t p bs with H|E
  · rw [streamControl] at H
    exact Or.inl (by rw [H]; rfl)
  · rw [streamControl] at E
    exact Or.inr (by rw [E]; rfl)

#print axioms streamSound
#print axioms streamControl
#print axioms eofTerminal
end BB6.F368.BufferedStep
