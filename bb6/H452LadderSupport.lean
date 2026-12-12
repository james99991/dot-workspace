import H452GatePreimage
import H452TurnLadder

namespace BB6.H452.LadderSupport
open BB6.H452.Backward
open BB6.H452.GatePreimage
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

deriving instance DecidableEq for Work

def zpad (n : Nat) : List Bool := List.replicate n false
inductive Clamp where
  | before (recent : List Bool)
  | head (rightBad : Bool)
  | left (headBad : Bool)
  | done (allow : Bool)
  | reject
  deriving DecidableEq

def rightBad (s : List Bool) : Bool :=
  !read0 s 3 || (!read0 s 2 && !read0 s 7)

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
    rw [readTake _ _ _ (by decide),readTake _ _ _ (by decide),readTake _ _ _ (by decide),
      readPad,readPad,readPad]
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
      · cases Y : read0 x.right 2 <;> cases W : read0 x.right 7 <;> simp_all
        case false.false =>
          have P : patternHolds basinPattern (literal .C x) := by
            refine ⟨rfl,?_⟩
            simp [basinPattern,literal,cells,b,Y,W]
            exact L
          exact False.elim (basinNotReachable H P)
  · simpa [E] using clampFree x

structure ProductRow where
  pre : Work Nat
  guard : Clamp
  src : Nat
  kids : Array Nat

structure ProductRows where
  size : Nat
  blocks : Array (Array ProductRow)

def ProductRows.get (r : ProductRows) (i : Nat) : Option ProductRow :=
  if i<r.size then
    match r.blocks[i/32]? with
    | none => none
    | some b => b[i%32]?
  else none

private theorem productInBounds {rows : ProductRows} {i : Nat} {p : ProductRow}
    (E : rows.get i=some p) : i<rows.size := by
  by_cases H : i<rows.size
  · exact H
  · simp [ProductRows.get,H] at E

def productRow (D : Reader (Work Nat)) (G : Reader Clamp) (S : Reader Nat)
    (rows : ProductRows) (i : Nat) : Bool :=
  match rows.get i with
  | none => false
  | some p =>
    (!D.final p.pre || !G.final p.guard || S.final p.src) &&
    ([Sym.bit false,Sym.bit true,Sym.mark].zipIdx).all fun (a,j) =>
      match p.kids[j]? with
      | none => false
      | some dest =>
        match rows.get dest with
        | none => false
        | some u =>
          decide (u.pre=D.tick p.pre a ∧ u.guard=G.tick p.guard a ∧ u.src=S.tick p.src a)

theorem productSound (D : Reader (Work Nat)) (G : Reader Clamp) (S : Reader Nat)
    (rows : ProductRows)
    (ok : (List.range rows.size).all (productRow D G S rows)=true)
    (Start : ∃ p, rows.get 0=some p ∧ p.pre=D.seed ∧ p.guard=G.seed ∧ p.src=S.seed)
    (x : Word) (Hd : accepts D x=true) (Hg : accepts G x=true) : accepts S x=true := by
  have P (w : List Sym) (i : Nat) (p : ProductRow) (E : rows.get i=some p) :
      D.final (w.foldl D.tick p.pre)=true →
      G.final (w.foldl G.tick p.guard)=true →
      S.final (w.foldl S.tick p.src)=true := by
    have get (i : Nat) (p : ProductRow) (E : rows.get i=some p) :
        productRow D G S rows i=true := by
      have B := productInBounds E
      exact List.all_eq_true.mp ok i (List.mem_range.mpr B)
    induction w generalizing i p with
    | nil =>
      intro d g
      have V := get i p E
      simp only [productRow,E,Bool.and_eq_true] at V
      have W := V.1
      change D.final p.pre=true at d
      change G.final p.guard=true at g
      simpa [d,g] using W
    | cons a w ih =>
      have V := get i p E
      simp only [productRow,E,Bool.and_eq_true] at V
      let j : Nat := match a with | .bit false => 0 | .bit true => 1 | .mark => 2
      have H : (a,j)∈([Sym.bit false,Sym.bit true,Sym.mark].zipIdx) := by
        cases a with | mark => simp [j] | bit b => cases b <;> simp [j]
      have T := List.all_eq_true.mp V.2 (a,j) H
      rcases J : p.kids[j]? with _|k <;> simp [J] at T
      rcases K : rows.get k with _|u <;> simp [K] at T
      obtain ⟨E0,E1,E2⟩ := T
      simpa [List.foldl_cons,E0,E1,E2] using ih k u K
  obtain ⟨p,E,H0,H1,H2⟩ := Start
  have B := P (encode x) 0 p E (by simpa [accepts,H0] using Hd) (by simpa [accepts,H1] using Hg)
  simpa [accepts,H2] using B

theorem mergeChecks {p : Nat → Bool} {s m n : Nat}
    (A : (List.range' s m).all p=true) (B : (List.range' (s+m) n).all p=true) :
    (List.range' s (m+n)).all p=true := by
  rw [←List.range'_append_1,List.all_append,A,B]
  rfl

end BB6.H452.LadderSupport
