import H452ForkAA
import H452EscapeGuard

namespace BB6.H452.ForkRailGuard
open Backward GatePreimage ShortRail
open BB6.H452.LadderSupport (Clamp)

structure Memo where
  good : Bool
  zeroGood : Bool
  bits : List Bool
  deriving DecidableEq

def seed : Memo := ⟨false,false,[false,false,false,false,false]⟩
def push (b : Bool) (m : Memo) : Memo :=
  ⟨(b::m.bits == [true,false,false,true,false,false]) || (b && m.zeroGood),
    !b && m.good, b::m.bits.take 4⟩

def fold (r : List Bool) : Memo := r.foldr push seed

private theorem recent (s : List Bool) :
    (fold s).bits=[read0 s 0, read0 s 1, read0 s 2, read0 s 3, read0 s 4] := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change a :: (fold s).bits.take 4 = _
    rw [ih]
    rfl

private theorem prefixSpec (s : List Bool)
    (H : [read0 s 0,read0 s 1,read0 s 2,read0 s 3,read0 s 4,read0 s 5] =
      [true,false,false,true,false,false]) :
    ∃ R : Stream, read0 s = ForkAA.rail 0 R := by
  refine ⟨fun i=>read0 s (i+6),?_⟩
  have E := List.cons.inj H
  have F := List.cons.inj E.2
  have G := List.cons.inj F.2
  have I := List.cons.inj G.2
  have J := List.cons.inj I.2
  have K := List.cons.inj J.2
  funext i
  cases i with
  | zero => exact E.1
  | succ i =>
    cases i with
    | zero => exact F.1
    | succ i =>
      cases i with
      | zero => exact G.1
      | succ i =>
        cases i with
        | zero => exact I.1
        | succ i =>
          cases i with
          | zero => exact J.1
          | succ i =>
            cases i with
            | zero => exact K.1
            | succ i => rfl

private theorem memorySound (s : List Bool) :
    ((fold s).good=true → ∃ n R, read0 s=ForkAA.rail n R) ∧
    ((fold s).zeroGood=true → ∃ n R, read0 s=(false ::: ForkAA.rail n R)) := by
  induction s with
  | nil => constructor <;> intro H <;> cases H
  | cons b s ih =>
    constructor
    · intro H
      change ((b::(fold s).bits == [true,false,false,true,false,false]) ||
        (b && (fold s).zeroGood))=true at H
      rw [Bool.or_eq_true] at H
      rcases H with p|r
      · rw [recent] at p
        have E : [read0 (b::s) 0,read0 (b::s) 1,read0 (b::s) 2,
            read0 (b::s) 3,read0 (b::s) 4,read0 (b::s) 5] =
            [true,false,false,true,false,false] := eq_of_beq p
        obtain ⟨R,RH⟩ := prefixSpec (b::s) E
        exact ⟨0,R,RH⟩
      · rw [Bool.and_eq_true] at r
        obtain ⟨n,R,E⟩ := ih.2 r.2
        obtain ⟨B,_⟩ := r
        subst b
        have Q : read0 (true::s) = (true ::: read0 s) := by
          funext i; cases i <;> rfl
        exact ⟨n+1,R,by rw [Q,E]; rfl⟩
    · intro H
      change (!b && (fold s).good)=true at H
      rw [Bool.and_eq_true] at H
      have E : b=false := by cases b <;> simp_all
      subst b
      obtain ⟨n,R,E⟩ := ih.1 H.2
      have Q : read0 (false::s) = (false ::: read0 s) := by
        funext i; cases i <;> rfl
      exact ⟨n,R,by rw [Q,E]⟩

inductive State where
  | old (s : Clamp)
  | before (m : Memo)
  | left (need : Nat)
  | done (allow : Bool)
  | reject
  deriving DecidableEq

def railTick : State → Sym → State
  | .before m, .bit b => .before (push b m)
  | .before m, .mark => if m.good then .left 4 else .done true
  | .left (k+1), .bit true => if k=0 then .done false else .left k
  | .left _, .bit false => .done true
  | .done allowed, .bit _ => .done allowed
  | _,_ => .reject

def railFinal : State → Bool
  | .left _ => true
  | .done a => a
  | _ => false

def railReader : Reader State := ⟨.before seed, railTick, railFinal⟩

private theorem rightFold (r : List Bool) :
    (r.reverse.map Sym.bit).foldl railTick (.before seed) = .before (fold r) := by
  induction r with
  | nil => rfl
  | cons b r ih => simp only [List.reverse_cons,List.map_append,List.foldl_append,ih]; rfl

private theorem readDone (l : List Bool) (b : Bool) :
    (l.map Sym.bit).foldl railTick (.done b) = .done b := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

private theorem leftFalse (s : List Bool)
    (h : railFinal ((s.map Sym.bit).foldl railTick (.left 4))=false) :
    ∃ L, s=true::true::true::true::L := by
  cases s with
  | nil => cases h
  | cons a s =>
    cases a
    · change railFinal ((s.map Sym.bit).foldl railTick (.done true))=false at h
      rw [readDone] at h; cases h
    · cases s with
      | nil => cases h
      | cons a s =>
        cases a
        · change railFinal ((s.map Sym.bit).foldl railTick (.done true))=false at h
          rw [readDone] at h; cases h
        · cases s with
          | nil => cases h
          | cons a s =>
            cases a
            · change railFinal ((s.map Sym.bit).foldl railTick (.done true))=false at h
              rw [readDone] at h; cases h
            · cases s with
              | nil => cases h
              | cons a s =>
                cases a
                · change railFinal ((s.map Sym.bit).foldl railTick (.done true))=false at h
                  rw [readDone] at h; cases h
                · exact ⟨s,rfl⟩

theorem railSound (x : Word) (H : Reach (literal .A x)) : accepts railReader x=true := by
  cases E : accepts railReader x
  · have V := E
    unfold accepts encode railReader at V
    simp only [List.foldl_append,rightFold,List.foldl_cons,railTick] at V
    cases G : (fold x.right).good
    · rw [G] at V
      change railFinal ((x.left.map Sym.bit).foldl railTick (.done true))=false at V
      rw [readDone] at V; cases V
    · rw [G] at V
      have W : railFinal (((x.head :: x.left).map Sym.bit).foldl railTick (.left 4))=false := V
      obtain ⟨L,hL⟩ := leftFalse _ W
      have hd := (List.cons.inj hL).1
      have left := (List.cons.inj hL).2
      obtain ⟨n,R,hR⟩ := (memorySound x.right).1 G
      have T : literal .A x = cfg .A (true ::: true ::: true ::: true ::: read0 L) (ForkAA.rail n R) := by
        apply congrArg (Cfg.mk .A)
        funext j
        cases j with
        | ofNat i =>
          cases i with
          | zero => exact hd
          | succ i =>
            change read0 x.right i =
              tape (true ::: true ::: true ::: true ::: read0 L) (ForkAA.rail n R) ((i : Int)+1)
            rw [tapeRight]
            exact congrFun hR i
        | negSucc i =>
          change read0 x.left i = _
          rw [left]
          cases i with
          | zero => rfl
          | succ i =>
            cases i with
            | zero => rfl
            | succ i =>
              cases i with
              | zero => rfl
              | succ i => rfl
      exact False.elim (ForkAA.noRailA n (read0 L) R (T ▸ H))
  · rfl

def lift (g : Reader Clamp) : Reader State :=
  ⟨.old g.seed,fun s a=>match s with | .old p => .old (g.tick p a) | _=>.reject,
    fun s=>match s with | .old p => g.final p | _=>false⟩

def guard (q : Mode) : Reader State :=
  if q = .A then railReader else lift (EscapeGuard.clamp (decide (q=.C)))

private theorem acceptsLift (g : Reader Clamp) (x : Word) :
    accepts (lift g) x = accepts g x := by
  have F (l : List Sym) (s : Clamp) :
      l.foldl (lift g).tick (.old s) = .old (l.foldl g.tick s) := by
    induction l generalizing s with
    | nil => rfl
    | cons a l ih => exact ih _
  unfold accepts
  rw [show (lift g).seed=.old g.seed from rfl, F]
  rfl

theorem guardSound (q : Mode) (x : Word) (H : Reach (literal q x)) :
    accepts (guard q) x=true := by
  by_cases E : q=.A
  · subst q; exact railSound x H
  · unfold guard; rw [ite_eq_right E, acceptsLift]; exact EscapeGuard.clampSound q x H

#print axioms guardSound
end BB6.H452.ForkRailGuard
