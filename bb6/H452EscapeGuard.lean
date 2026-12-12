import H452LadderSupport

namespace BB6.H452.EscapeGuard
open BB6.H452.Backward
open BB6.H452.GatePreimage
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open BB6.H452.LadderSupport (Clamp)

def zpad (n : Nat) : List Bool := List.replicate n false
def rightBad (s : List Bool) : Bool :=
  !read0 s 3 || (!read0 s 2 && (!read0 s 7 || read0 s 5))

def clTick (restricted : Bool) (s : Clamp) (a : Sym) : Clamp :=
  if !restricted then .done true else
  match s,a with
  | .before recent,.bit b => .before ((b::recent).take 8)
  | .before recent,.mark => .head (rightBad recent)
  | .head z,.bit b => .left (!b && z)
  | .left z,.bit b => .done (!(b && z))
  | .done z,.bit _ => .done z
  | _,_ => .reject

def clamp (restricted : Bool) : Reader Clamp :=
  ⟨if restricted then .before (zpad 8) else .done true,
    clTick restricted,fun
      | .left _ => true
      | .done b => b
      | _ => false⟩

private theorem recentRead (R s : List Bool) (H : s.length≤8) :
    (R.reverse.map Sym.bit).foldl (clTick true) (.before s)=.before ((R++s).take 8) := by
  induction R with
  | nil => simp [List.take_of_length_le H]
  | cons b R ih =>
    rw [List.reverse_cons,List.map_append,List.foldl_append,ih]
    simp [clTick,List.take_succ_cons,List.take_take]

private theorem readTake (s : List Bool) (n i : Nat) (H : i<n) :
    read0 (s.take n) i=read0 s i := by
  induction s generalizing n i with
  | nil => simp
  | cons b s ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases i with
      | zero => rfl
      | succ i => exact ih n i (by omega)

private theorem readZero (n i : Nat) : read0 (zpad n) i=false := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [zpad,List.replicate_succ]
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem readPad (s : List Bool) (n i : Nat) :
    read0 (s++zpad n) i=read0 s i := by
  induction s generalizing i with
  | nil => exact readZero n i
  | cons b s ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem guardDone (L : List Bool) (b : Bool) :
    (L.map Sym.bit).foldl (clTick true) (.done b)=.done b := by
  induction L with
  | nil => rfl
  | cons x L ih => exact ih

theorem clampExact (x : Word) :
    accepts (clamp true) x = !(read0 x.left 0 && (!x.head && rightBad x.right)) := by
  unfold accepts encode clamp
  rw [List.foldl_append]
  change ((fun | Clamp.left _ => true | Clamp.done b => b | _ => false)
      ((Sym.mark::Sym.bit x.head::x.left.map Sym.bit).foldl (clTick true)
        ((x.right.reverse.map Sym.bit).foldl (clTick true) (Clamp.before (zpad 8))))) = _
  rw [recentRead _ _ (by decide)]
  have E : rightBad ((x.right++zpad 8).take 8)=rightBad x.right := by
    unfold rightBad
    rw [readTake _ _ _ (by decide),readTake _ _ _ (by decide),readTake _ _ _ (by decide),readTake _ _ _ (by decide),
      readPad,readPad,readPad,readPad]
  rcases x with ⟨b,L,R⟩
  change _ = !(read0 L 0 && (!b && rightBad R))
  cases L with
  | nil => rfl
  | cons l L =>
    change (match (L.map Sym.bit).foldl (clTick true)
      (.done (!(l && (!b && rightBad ((R++zpad 8).take 8))))) with
      | Clamp.left _ => true | Clamp.done b => b | _ => false) = _
    rw [guardDone,E]
    rfl

theorem clampFree (x : Word) : accepts (clamp false) x=true := by
  unfold accepts clamp
  have E (w : List Sym) : w.foldl (clTick false) (.done true)=.done true := by
    induction w with
    | nil => rfl
    | cons a w ih => exact ih
  exact congrArg (fun s : Clamp=>match s with | .left _ => true | .done b => b | _ => false) (E _)

theorem clampSound (q : Mode) (x : Word) (H : Reach (literal q x)) :
    accepts (clamp (decide (q=.C))) x=true := by
  by_cases E : q=.C
  · subst q
    change accepts (clamp true) x=true
    rw [clampExact]
    cases L : read0 x.left 0 <;> cases b : x.head <;> simp [L,b,rightBad]
    case true.false =>
      cases Z : read0 x.right 3
      · have P : patternHolds zeroFourPattern (literal .C x) := by
          refine ⟨rfl,?_⟩
          simp [zeroFourPattern,literal,cells,b,Z]
          exact L
        exact False.elim (zeroFourNotReachable H P)
      · cases Y : read0 x.right 2 <;> cases W : read0 x.right 7 <;> cases V : read0 x.right 5 <;> simp_all
        all_goals first
          | have P : patternHolds basinPattern (literal .C x) := by
              refine ⟨rfl,?_⟩
              simp [basinPattern,literal,cells,b,Y,W]
              exact L
            exact False.elim (basinNotReachable H P)
          | have P : patternHolds oneSixPattern (literal .C x) := by
              refine ⟨rfl,?_⟩
              simp [oneSixPattern,literal,cells,b,Y,V]
              exact L
            exact False.elim (oneSixNotReachable H P)
  · simpa [E] using clampFree x
end BB6.H452.EscapeGuard
