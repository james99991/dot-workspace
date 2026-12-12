import F368BufferedStep
import F368FusedBoundary

/- The symbolic wire does not assume a right-language invariant:
every emitted bit preserves it in the appropriate buffer frame. -/
namespace BB6.F368.BufferedFrame
open BB6.F368.TwoSweep
open BB6.F368.ThinGate
open BB6.F368.FusedBoundary
open BB6.F368.BufferedStep
open BB6.F368.RightLanguage (Base Stack Lang bootStack pushStack)

def Framed (t : Top) (R : Side) : Prop :=
  match t with
  | .p => TailOK R
  | .q => ∃ T, R=P T ∧ TailOK T
  | .s => ∃ T, R=Q T ∧ Stack T

private theorem pStack {R : Side} (H : TailOK R) : Stack (P R) :=
  H.elim bootStack (pushStack true)
private theorem qStack {R : Side} (H : Stack R) : Stack (Q R) :=
  pushStack false H

theorem topStack (t : Top) (R : Side) (H : Framed t R) :
    Stack (pre t.word R) := by
  cases t with
  | p => exact pStack H
  | q => obtain ⟨T,rfl,G⟩ := H; exact qStack (pStack G)
  | s => obtain ⟨T,rfl,G⟩ := H; exact qStack (qStack G)

def Command.frame (a' : Command) (R : Side) : Prop :=
  match a' with
  | .keep _ t _ out => Framed t (pre out.reverse R)
  | .done _ _ _ out => Lang (pre out.reverse R) ∧ Prefix101 (pre out.reverse R)
  | .stop .. => True

theorem actFrame (t : Top) (p : Pending) (b : Bool) (R : Side) (H : Framed t R) :
    Command.frame (act t p b) R := by
  cases p with
  | e => cases b <;> exact H
  | z => cases b <;> exact H
  | o =>
    cases b with
    | false => exact H
    | true =>
      cases t with
      | p =>
        refine ⟨tailLanguage [true,false,true,false,true] (Or.inl rfl) H,?_⟩
        exact ⟨pre [false,true] R,rfl⟩
      | q =>
        obtain ⟨T,rfl,G⟩ := H
        refine ⟨tailLanguage [true,false,true,true,true,false,true] (Or.inr rfl) G,?_⟩
        exact ⟨pre [true,true,false,true] T,rfl⟩
      | s =>
        obtain ⟨T,rfl,G⟩ := H
        exact Or.inr (qStack G)
  | zz =>
    cases t with
    | p =>
      exact Or.inl (connectorBase [true] (Or.inl rfl) H)
    | q =>
      obtain ⟨T,rfl,G⟩ := H
      refine ⟨tailLanguage [true,false,true,false,true,true,true,false,true] (Or.inr rfl) G,?_⟩
      exact ⟨pre [false,true,true,true,false,true] T,rfl⟩
    | s =>
      obtain ⟨T,rfl,G⟩ := H
      refine ⟨stackLanguage [true,false,true,false,true,true,false,true,true] (Or.inr (Or.inl rfl)) G,?_⟩
      exact ⟨pre [false,true,true,false,true,true] T,rfl⟩
  | zo =>
    cases b with
    | false =>
      change TailOK (pre t.word.reverse.reverse R)
      rw [List.reverse_reverse]
      exact Or.inr (topStack _ _ H)
    | true => trivial
  | oz =>
    change Framed t.pushQ (pre t.word.reverse.reverse R)
    rw [List.reverse_reverse]
    cases t with
    | p => exact ⟨R,rfl,H⟩
    | q => obtain ⟨T,rfl,G⟩ := H; exact ⟨P T,rfl,pStack G⟩
    | s => obtain ⟨T,rfl,G⟩ := H; exact ⟨Q T,rfl,qStack G⟩

def Trace.frame (r : Trace) (R : Side) : Prop :=
  match r with
  | .openRun _ t _ w => Framed t (pre w.reverse R)
  | .doneRun _ _ _ w => Lang (pre w.reverse R) ∧ Prefix101 (pre w.reverse R)
  | .stopRun .. => True

theorem frontFrame (r : Trace) (k : Nat) (w : List Bool) (R : Side) :
    Trace.frame (r.front k w) R=Trace.frame r (pre w.reverse R) := by
  cases r <;> simp [Trace.front,Trace.frame,List.reverse_append,preAppend]

theorem streamFrame (t : Top) (p : Pending) (w : List Bool) (R : Side) (H : Framed t R) :
    Trace.frame (stream t p w) R := by
  induction w generalizing t p R with
  | nil => exact H
  | cons b w ih =>
    have K := actFrame t p b R H
    cases C : act t p b with
    | keep k u p' out =>
      rw [stream,C,frontFrame]
      rw [C] at K
      exact ih _ _ _ K
    | done k x l out =>
      rw [stream,C]
      rw [C] at K
      exact K
    | stop k out => rw [stream,C]; trivial

#print axioms streamFrame
end BB6.F368.BufferedFrame
