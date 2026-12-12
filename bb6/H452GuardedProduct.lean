import H452LadderSupport
namespace BB6.H452.GuardedProduct
open BB6.H452.GatePreimage
structure ProductRow (V : Type) where
  pre : Work Nat
  guard : V
  src : Nat
  kids : Array Nat

structure ProductRows (V : Type) where
  size : Nat
  blocks : Array (Array (ProductRow V))

def ProductRows.get {V : Type} (r : ProductRows V) (i : Nat) : Option (ProductRow V) :=
  if i<r.size then
    match r.blocks[i/32]? with
    | none => none
    | some b => b[i%32]?
  else none

private theorem productInBounds {V : Type} {rows : ProductRows V} {i : Nat} {p : ProductRow V}
    (E : rows.get i=some p) : i<rows.size := by
  by_cases H : i<rows.size
  · exact H
  · simp [ProductRows.get,H] at E

def productRow {V : Type} [DecidableEq V] (D : Reader (Work Nat)) (G : Reader V) (S : Reader Nat)
    (rows : ProductRows V) (i : Nat) : Bool :=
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

theorem productSound {V : Type} [DecidableEq V] (D : Reader (Work Nat)) (G : Reader V) (S : Reader Nat)
    (rows : ProductRows V)
    (ok : (List.range rows.size).all (productRow D G S rows)=true)
    (Start : ∃ p, rows.get 0=some p ∧ p.pre=D.seed ∧ p.guard=G.seed ∧ p.src=S.seed)
    (x : Word) (Hd : accepts D x=true) (Hg : accepts G x=true) : accepts S x=true := by
  have P (w : List Sym) (i : Nat) (p : ProductRow V) (E : rows.get i=some p) :
      D.final (w.foldl D.tick p.pre)=true →
      G.final (w.foldl G.tick p.guard)=true →
      S.final (w.foldl S.tick p.src)=true := by
    have get (i : Nat) (p : ProductRow V) (E : rows.get i=some p) :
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


end BB6.H452.GuardedProduct
