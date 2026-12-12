import F368PhasePending
namespace BB6.F368.PhaseDSweep

open BB6.F368.TwoSweep
open BB6.F368.LateDoubleKClock (p pair)
open BB6.F368.EvenPackets (tag)
open BB6.F368.PhaseParser (Token loadedWord add)
open BB6.F368.PhaseStack (marker)
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

def dInput (w : List Token) (skip : Bool) (L R : Side) : Zip :=
  let S := pre (loadedWord w) L
  d0 (if skip then pop S else S) R

private theorem alignedJ (L R : Side) :
    zrun 3 (d0 (pre tag L) R)=some (a false (pre p L) (pre p R)) := rfl
private theorem poppedJ (L R : Side) :
    zrun 3 (d0 (pop (pre tag L)) R)=some (a true (pre pair L) (pre p R)) := rfl
private theorem alignedAA (L R : Side) :
    zrun 3 (d0 (pre pair (pre pair L)) R)=
      some (d0 (pop (pre pair L)) (pre p R)) := rfl
private theorem alignedAJ (L R : Side) :
    zrun 3 (d0 (pre pair (pre tag L)) R)=
      some (d0 (pop (pre tag L)) (pre p R)) := rfl
private theorem poppedAA (L R : Side) :
    zrun 5 (d0 (pop (pre pair (pre pair L))) R)=
      some (d0 L (pre marker R)) := rfl
private theorem poppedAJ (L R : Side) :
    zrun 10 (d0 (pop (pre pair (pre tag L))) R)=
      some (d0 (pop (pre pair L)) (pre p (pre marker R))) := rfl

/-- This second parser runs D across the known loaded prefix, not
across the inherited tail. Its only early exits are at J. -/
def dWalk : (w : List Token) → Bool → Side → Side → Nat × Zip
  | [], s, L, R => (0,dInput [] s L R)
  | [.plain], s, L, R => (0,dInput [.plain] s L R)
  | .tagged::w, false, L, R => (3,a false (pre p (pre (loadedWord w) L)) (pre p R))
  | .tagged::w, true, L, R => (3,a true (pre pair (pre (loadedWord w) L)) (pre p R))
  | .plain::.plain::w, false, L, R => add 3 (dWalk (.plain::w) true L (pre p R))
  | .plain::.tagged::w, false, L, R => add 3 (dWalk (.tagged::w) true L (pre p R))
  | .plain::.plain::w, true, L, R => add 5 (dWalk w false L (pre marker R))
  | .plain::.tagged::w, true, L, R => add 10 (dWalk (.plain::w) true L (pre p (pre marker R)))
termination_by w => w.length

theorem dWalkExact (w : List Token) (s : Bool) (L R : Side) :
    zrun (dWalk w s L R).1 (dInput w s L R)=some (dWalk w s L R).2 := by
  fun_induction dWalk w s L R with
  | case1 => rfl
  | case2 => rfl
  | case3 w L R =>
    exact alignedJ _ _
  | case4 w L R =>
    exact poppedJ _ _
  | case5 w L R ih =>
    change zrun (3+(dWalk (.plain::w) true L (pre p R)).1)
      (d0 (pre pair (pre pair (pre (loadedWord w) L))) R) = _
    rw [zrunAdd,alignedAA,Option.bind_some]
    exact ih
  | case6 w L R ih =>
    rw [dWalk]
    change zrun (3+3) (d0 (pre pair (pre tag (pre (loadedWord w) L))) R) = _
    rw [zrunAdd,alignedAJ,Option.bind_some]
    exact poppedJ _ _
  | case7 w L R ih =>
    change zrun (5+(dWalk w false L (pre marker R)).1)
      (d0 (pop (pre pair (pre pair (pre (loadedWord w) L)))) R) = _
    rw [zrunAdd,poppedAA,Option.bind_some]
    exact ih
  | case8 w L R ih =>
    change zrun (10+(dWalk (.plain::w) true L (pre p (pre marker R))).1)
      (d0 (pop (pre pair (pre tag (pre (loadedWord w) L)))) R) = _
    rw [zrunAdd,poppedAJ,Option.bind_some]
    exact ih

theorem dWalkNoHalt (w : List Token) (s : Bool) (L R : Side) :
    (dWalk w s L R).2.q=.d → (dWalk w s L R).2.bit=false := by
  fun_induction dWalk w s L R <;> simp_all [dInput,d0,a,add]

/-- Every load that encounters an internal P completes a positive-time
segment through the known stack, without reaching D1. All old-tail
effects are represented at the returned endpoint, not assumed safe. -/
theorem insidePWord (w : List Token) (L R : Side) :
    let data := w.reverse++[.plain]
    let out := BB6.F368.PhasePending.afterP R
    let r := dWalk data true L out
    zrun (9+BB6.F368.PhaseParser.sweepTime w+r.1)
      (a false L (pre p (pre (BB6.F368.PhaseParser.tapeWord w) (pre p R)))) =
      some r.2 := by
  dsimp only
  have E : pre (loadedWord (w.reverse++[.plain])) L=
      pre (loadedWord w.reverse) (pre pair L) := by
    unfold loadedWord
    rw [List.flatMap_append,preAppend]
    rfl
  rw [show 9+BB6.F368.PhaseParser.sweepTime w+
      (dWalk (w.reverse++[.plain]) true L (BB6.F368.PhasePending.afterP R)).1 =
      2+(BB6.F368.PhaseParser.sweepTime w+(7+
        (dWalk (w.reverse++[.plain]) true L (BB6.F368.PhasePending.afterP R)).1)) by omega,
    zrunAdd,BB6.F368.PhaseParser.entry,Option.bind_some,zrunAdd,BB6.F368.PhaseParser.loadTapeWord,
    Option.bind_some,zrunAdd,BB6.F368.PhasePending.internalPStartsD0,Option.bind_some]
  have F := dWalkExact (w.reverse++[.plain]) true L (BB6.F368.PhasePending.afterP R)
  change zrun _ (d0 (pop (pre (loadedWord (w.reverse++[.plain])) L)) _) = _ at F
  rw [E] at F
  exact F

theorem dWalkDContact (w : List Token) (s : Bool) (L R : Side)
    (H : s=false ∨ w≠[]) (E : (dWalk w s L R).2.q=.d) :
    (dWalk w s L R).2.l=L ∨
    (dWalk w s L R).2.l=pre pair L ∨
    (dWalk w s L R).2.l=push true L := by
  fun_induction dWalk w s L R <;> simp_all [dInput,d0,a,add]
  case case1 => exact Or.inl rfl
  case case2 s L R =>
    cases s
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
#print axioms dWalkNoHalt
#print axioms dWalkDContact
#print axioms insidePWord
#print axioms dWalkExact
end BB6.F368.PhaseDSweep
