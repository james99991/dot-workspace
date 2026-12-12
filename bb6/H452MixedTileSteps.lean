import H452ShortRailSupport
namespace BB6.H452.MixedTile
open BB6.H452.Backward BB6.H452.ShortRail

inductive TileKind where
  | A | B
  deriving DecidableEq

def readTile (k : TileKind) (L : Stream) : Stream :=
  match k with
  | .A => true ::: true ::: true ::: false ::: L
  | .B => true ::: true ::: false ::: L

def writeTile (k : TileKind) (R : Stream) : Stream :=
  match k with
  | .A => true ::: false ::: false ::: true ::: R
  | .B => true ::: false ::: true ::: R

def cost : TileKind → Nat
  | .A => 4
  | .B => 3

theorem longTile (k : TileKind) (L R : Stream) :
    walk (cost k) (cfg .C (readTile k L) R) = some (cfg .C L (writeTile k R)) := by
  cases k
  · have s1 : step (cfg .C (true ::: true ::: true ::: false ::: L) R) =
        some (cfg .D (true ::: true ::: false ::: L) (true ::: R)) := stepL (by rfl) _ _
    have s2 : step (cfg .D (true ::: true ::: false ::: L) (true ::: R)) =
        some (cfg .E (true ::: false ::: L) (false ::: true ::: R)) := stepL (by rfl) _ _
    have s3 : step (cfg .E (true ::: false ::: L) (false ::: true ::: R)) =
        some (cfg .B (false ::: L) (false ::: false ::: true ::: R)) := stepL (by rfl) _ _
    have s4 : step (cfg .B (false ::: L) (false ::: false ::: true ::: R)) =
        some (cfg .C L (true ::: false ::: false ::: true ::: R)) := stepL (by rfl) _ _
    simp [cost,readTile,writeTile,walk,s1,s2,s3,s4]
  · have s1 : step (cfg .C (true ::: true ::: false ::: L) R) =
        some (cfg .D (true ::: false ::: L) (true ::: R)) := stepL (by rfl) _ _
    have s2 : step (cfg .D (true ::: false ::: L) (true ::: R)) =
        some (cfg .E (false ::: L) (false ::: true ::: R)) := stepL (by rfl) _ _
    have s3 : step (cfg .E (false ::: L) (false ::: true ::: R)) =
        some (cfg .C L (true ::: false ::: true ::: R)) := stepL (by rfl) _ _
    simp [cost,readTile,writeTile,walk,s1,s2,s3]

/-- The competing short origin across a run of two head-side 1s. -/
theorem shortTile (L R : Stream) :
    walk 3 (cfg .C (false ::: L) (false ::: false ::: R)) =
      some (cfg .C (true ::: true ::: L) (true ::: R)) := by
  have s1 : step (cfg .C (false ::: L) (false ::: false ::: R)) =
      some (cfg .A (false ::: true ::: L) (false ::: R)) := stepR (by rfl) _ _
  have s2 : step (cfg .A (false ::: true ::: L) (false ::: R)) =
      some (cfg .B (false ::: true ::: true ::: L) R) := stepR (by rfl) _ _
  have s3 : step (cfg .B (false ::: true ::: true ::: L) R) =
      some (cfg .C (true ::: true ::: L) (true ::: R)) := stepL (by rfl) _ _
  simp [walk,s1,s2,s3]

def stripLeft (T : Int → Bool) : Stream := fun i => T (-(i : Int))
def stripRight (T : Int → Bool) : Stream := fun i => T ((i : Int)+1)

theorem restore (s : Cfg) : cfg s.mode (stripLeft s.tape) (stripRight s.tape) = s := by
  rcases s with ⟨q,T⟩
  change Cfg.mk q (tape (stripLeft T) (stripRight T)) = Cfg.mk q T
  apply congrArg (Cfg.mk q)
  funext i
  by_cases b : i ≤ 0
  · obtain ⟨j,hj⟩ : ∃ j : Nat, i=-(j : Int) := ⟨(-i).toNat,by omega⟩
    rw [hj,tapeLeft]
    rfl
  · obtain ⟨j,hj⟩ : ∃ j : Nat, i=(j : Int)+1 := ⟨(i-1).toNat,by omega⟩
    rw [hj,tapeRight]
    rfl

def readWord (xs : List TileKind) (L : Stream) : Stream :=
  xs.foldr readTile L

def writeWord (xs : List TileKind) (R : Stream) : Stream :=
  xs.foldl (fun R k => writeTile k R) R

def wordCost : List TileKind → Nat
  | [] => 0
  | k::ks => cost k + wordCost ks

/-- Entire mixed A/B sweep into C, with no bound on length or alternations. -/
theorem longWord (xs : List TileKind) (L R : Stream) :
    walk (wordCost xs) (cfg .C (readWord xs L) R) = some (cfg .C L (writeWord xs R)) := by
  induction xs generalizing R with
  | nil => rfl
  | cons k ks ih =>
    exact walkJoin (longTile k (readWord ks L) R) (ih (writeTile k R))

#print axioms longWord

#print axioms longTile
#print axioms shortTile
end BB6.H452.MixedTile
