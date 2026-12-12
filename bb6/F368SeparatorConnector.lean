import F368ExtendedFatal

/- Empty-left ancestors for every width of the separated F368
family. The trailing right tape is a parameter, not a bounded
or zero-filled sample. These do not assert blank reachability. -/
namespace BB6.F368.SeparatorConnector
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BB6.F368.TwoSweep
open BB6.F368.AuthenticAllowed (pWord kWord aWord powWord powAppend fatalRight)
open BB6.F368.ExtendedFatal (separatedRight separatedPhysical)

private def once : List Bool :=
  [true,false,true,false,true,true,false,true,false,true,true]
private def onceMid : List Bool :=
  [true,false,true,false,true,true,true,false,true,false,true,false,true,true]
private def twice : List Bool :=
  [true,false,true,false,true,false,true,true,false,true,true]
private def twiceMid : List Bool :=
  [true,false,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true,false,true,true]
def seam : Side := pre [true,false,true,false,true] zeroSide

theorem singleEnter (T : Side) :
    zrun 19 (a false zeroSide (pre once (pre aWord T))) =
      some (a false zeroSide (pre onceMid (pre aWord T))) := rfl

theorem singleLeave (T : Side) :
    zrun 27 (a false zeroSide (pre onceMid (pre aWord T))) =
      some (a false seam (pre (pWord++kWord) (pre aWord T))) := rfl

theorem doubleEnter (T : Side) :
    zrun 43 (a false zeroSide (pre twice (pre aWord T))) =
      some (a false zeroSide (pre twiceMid (pre aWord T))) := rfl

theorem doubleLeave (T : Side) :
    zrun 43 (a false zeroSide (pre twiceMid (pre aWord T))) =
      some (a false seam (pre (pWord++kWord++kWord) (pre aWord T))) := rfl

theorem singleConnector (T : Side) :
    zrun 46 (a false zeroSide (pre once (pre aWord T))) =
      some (a false seam (pre (pWord++kWord) (pre aWord T))) := by
  rw [show (46:Nat)=19+27 by decide,zrunAdd,singleEnter,Option.bind_some,singleLeave]

theorem doubleConnector (T : Side) :
    zrun 86 (a false zeroSide (pre twice (pre aWord T))) =
      some (a false seam (pre (pWord++kWord++kWord) (pre aWord T))) := by
  rw [show (86:Nat)=43+43 by decide,zrunAdd,doubleEnter,Option.bind_some,doubleLeave]

private theorem factorK (n : Nat) (R : Side) :
    ∃ T, pre (powWord kWord (n+1)) R=pre aWord T := by
  rw [←powAppend kWord n,preAppend]
  exact ⟨pre [true,true,false,true] (pre (powWord kWord n) R),rfl⟩

private theorem factorA (n : Nat) (R : Side) :
    ∃ T, pre (powWord aWord (n+1)) R=pre aWord T := by
  rw [←powAppend aWord n,preAppend]
  exact ⟨_,rfl⟩

def suffix (n m j : Nat) : Side :=
  pre (powWord kWord n) (pre (powWord aWord (3*m+2))
    (pre pWord (pre (powWord aWord j) zeroSide)))

def parentSingle (m j : Nat) : Side := pre once (suffix 0 m j)
def parentDouble (n m j : Nat) : Side := pre twice (suffix n m j)

theorem suffixFront (n m j : Nat) : ∃ T, suffix n m j=pre aWord T := by
  cases n with
  | zero =>
    unfold suffix
    change ∃ T, pre (powWord aWord ((3*m+1)+1)) (pre pWord (pre (powWord aWord j) zeroSide))=pre aWord T
    exact factorA _ _
  | succ n => exact factorK _ _

private theorem powWordJoin {A : Type} (w : List A) (n m : Nat) :
    powWord w n++powWord w m=powWord w (n+m) := by
  induction n with
  | zero => simp [powWord]
  | succ n ih =>
    rw [←powAppend w n,List.append_assoc,ih,powAppend]
    congr 1
    omega

theorem parentSingleExact (m j : Nat) :
    zrun 46 (a false zeroSide (parentSingle m j)) =
      some (a false seam (pre (separatedRight 1 m j) zeroSide)) := by
  have E : pre (separatedRight 1 m j) zeroSide=pre (pWord++kWord) (suffix 0 m j) := by
    unfold separatedRight fatalRight suffix
    rw [preAppend,preAppend,preAppend]
    rfl
  rw [E,parentSingle]
  obtain ⟨T,eq⟩ := suffixFront 0 m j
  rw [eq,singleConnector]

theorem parentDoubleExact (n m j : Nat) :
    zrun 86 (a false zeroSide (parentDouble n m j)) =
      some (a false seam (pre (separatedRight (n+2) m j) zeroSide)) := by
  have E : pre (separatedRight (n+2) m j) zeroSide =
      pre (pWord++kWord++kWord) (suffix n m j) := by
    unfold separatedRight fatalRight suffix
    have H : powWord kWord (n+2)= (kWord++kWord)++powWord kWord n := by
      change powWord kWord (n+2)=powWord kWord 2++powWord kWord n
      rw [powWordJoin,Nat.add_comm]
    rw [H]
    simp only [←List.append_assoc]
    rw [preAppend,preAppend,preAppend,preAppend]
  rw [E,parentDouble]
  obtain ⟨T,eq⟩ := suffixFront n m j
  rw [eq,doubleConnector]

def parent (n m j : Nat) : Side :=
  match n with
  | 0 => parentSingle m j
  | n+1 => parentDouble n m j

def clock (n : Nat) : Nat := if n=0 then 46 else 86

theorem ancestorExact (n m j : Nat) :
    zrun (clock n) (a false zeroSide (parent n m j)) =
      some (a false seam (pre (separatedRight (n+1) m j) zeroSide)) := by
  cases n
  · exact parentSingleExact m j
  · exact parentDoubleExact _ m j

private theorem seamShape : seam=push true (alternating 2 zeroSide) := rfl

theorem ancestorTripleStops (n m t : Nat) :
    ∃ R, zrun (clock n+(30*(n+1)+30*m+39+14*t))
      (a false zeroSide (parent n m (3*t))) =
        some (d1 (alternating 2 zeroSide) R) := by
  rw [zrunAdd,ancestorExact,Option.bind_some,seamShape,separatedPhysical]
  exact ⟨_,BB6.F368.BirthRepair.separatedTripleStops n m t _⟩

theorem ancestorDoubleBirthStops (n m t : Nat) :
    ∃ R, zrun (clock n+(30*(n+1)+30*m+95+84*t))
      (a false zeroSide (parent n m (6*t+1))) =
        some (d1 (alternating 2 zeroSide) R) := by
  rw [zrunAdd,ancestorExact,Option.bind_some,seamShape,separatedPhysical]
  exact ⟨_,BB6.F368.BirthRepair.separatedDoubleBirthStops n m t _⟩

#print axioms ancestorTripleStops
#print axioms ancestorDoubleBirthStops
#print axioms singleConnector
#print axioms doubleConnector
#print axioms parentSingleExact
#print axioms parentDoubleExact
end BB6.F368.SeparatorConnector
