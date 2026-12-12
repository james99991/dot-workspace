import F368PhaseParser
namespace BB6.F368.PhaseStack

open BB6.F368.TwoSweep
open BB6.F368.LateDoubleKClock (p pair k)
open BB6.F368.PhaseParser
open BB6.F368.EvenPackets (tag)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def marker : List Bool := [false,true,true]

/-- An older relaunch puts this three-bit marker on the left.
If a later packet sweep exposes it, it is removed with symbolic tails. -/
theorem peel (L R : Side) :
    zrun 5 (a true (pre p L) (push false R)) =
      some (a true L (pre marker (push false R))) := rfl

theorem peelK (L R : Side) :
    zrun 5 (a true (pre p L) (pre k R)) =
      some (a true L (pre marker (pre k R))) := by
  exact peel L (pop (pre k R))

/-- The suffix occurring beneath a relaunch marker is a suspended
parser stack. A later cap-shaped sweep pops the marker, and the same
verified parser resumes on the suspended tokens, with no reads of L. -/
theorem resume (w saved : List Token) (L : Side) (H : capPhase w.reverse .one=true) :
    let old := pre p (pre (loadedWord saved) (pre pair L))
    ∃ R, let out := pre marker (pre k R)
      zrun (11+sweepTime w+(drain w.reverse .one old zeroSide).1+(drain saved .zero L out).1)
        (a false old (pre p (pre (tapeWord w) zeroSide))) =
      some (drain saved .zero L out).2 := by
  dsimp only
  let old := pre p (pre (loadedWord saved) (pre pair L))
  obtain ⟨R,E⟩ := capShape w.reverse .one old zeroSide H
  let out := pre marker (pre k R)
  refine ⟨R,?_⟩
  change zrun (11+sweepTime w+(drain w.reverse .one old zeroSide).1+(drain saved .zero L out).1)
    (a false old (pre p (pre (tapeWord w) zeroSide))) = _
  rw [show 11+sweepTime w+(drain w.reverse .one old zeroSide).1+(drain saved .zero L out).1 =
      (6+sweepTime w+(drain w.reverse .one old zeroSide).1)+(5+(drain saved .zero L out).1) by omega,
    zrunAdd,everyPacketWord,E,Option.bind_some,zrunAdd]
  have P := peelK (pre (loadedWord saved) (pre pair L)) R
  change zrun 5 (a true old (pre k R)) =
    some (a true (pre (loadedWord saved) (pre pair L)) out) at P
  rw [P,Option.bind_some]
  exact drainExact _ .zero _ _ rfl

inductive End where
  | relaunch (saved : List Token)
  | cap
  | one
  | two
  | pending

structure Result where
  time : Nat
  boundary : End
  out : List Token

def Result.wait (n : Nat) (r : Result) : Result := {r with time := n+r.time}

def symbolic : List Token → Phase → List Token → Result
  | [],.zero,out => ⟨0,.one,out⟩
  | [],.one,out => ⟨0,.two,out⟩
  | [],.two,out => ⟨8,.cap,.tagged::out⟩
  | [],.pending,out => ⟨0,.pending,out⟩
  | .plain::w,.zero,out => symbolic w .one out
  | .plain::w,.one,out => symbolic w .two out
  | .plain::w,.two,out => (symbolic w .zero (.tagged::out)).wait 8
  | .plain::w,.pending,out => (symbolic w .pending (.plain::out)).wait 12
  | .tagged::w,.zero,out => ⟨5,.relaunch w,out⟩
  | .tagged::w,.one,out => symbolic w .pending out
  | .tagged::w,.two,out => (symbolic w .two (.tagged::out)).wait 10
  | .tagged::w,.pending,out =>
      (symbolic w .one (.tagged::.plain::.plain::.plain::out)).wait 44

def materialize (r : Result) (L R : Side) : Nat × Zip :=
  let out := pre (tapeWord r.out) R
  let c := match r.boundary with
    | .relaunch w => a false (pre p (pre (loadedWord w) (pre pair L))) (pre p out)
    | .cap => a true L out
    | .one => a true (pre pair L) out
    | .two => a true (pre pair (pre pair L)) out
    | .pending => a true (pre pair (pre tag (pre pair L))) out
  (r.time,c)

private theorem plainOut (w : List Token) (R : Side) :
    pre (tapeWord (.plain::w)) R=pre pair (pre (tapeWord w) R) := by
  rw [show tapeWord (.plain::w)=pair++tapeWord w from rfl,preAppend]

private theorem tagOut (w : List Token) (R : Side) :
    pre (tapeWord (.tagged::w)) R=pre k (pre (tapeWord w) R) := by
  rw [show tapeWord (.tagged::w)=k++tapeWord w from rfl,preAppend]

private theorem bankOut (w : List Token) (R : Side) :
    pre (tapeWord (.plain::.plain::.plain::w)) R=
      pre BB6.F368.LateDoubleKClock.block (pre (tapeWord w) R) := by
  rw [plainOut,plainOut,plainOut]
  rfl

private theorem waitOut (r : Result) (n : Nat) (L R : Side) :
    materialize (r.wait n) L R=add n (materialize r L R) := by
  cases r
  rfl

/-- All arbitrary old-side data lives outside the packet interpreter.
In particular, every relaunch carries an exact suspended token word. -/
theorem abstractExact (w out : List Token) (ph : Phase) (L R : Side) :
    drain w ph L (pre (tapeWord out) R)=materialize (symbolic w ph out) L R := by
  induction w generalizing ph out with
  | nil => cases ph <;> simp [drain,symbolic,materialize,tagOut]
  | cons f w ih =>
    cases f <;> cases ph <;>
      simp only [drain,symbolic,materialize] <;> try rfl
    all_goals first
      | exact ih _ _
      | rw [←tagOut]; exact congrArg (add _) (ih _ _)
      | rw [←plainOut]; exact congrArg (add _) (ih _ _)
      | rw [←bankOut,←tagOut]; exact congrArg (add _) (ih _ _)

theorem turnAtMarker (L R : Side) :
    zrun 4 (a false L (push true (pre marker R))) =
      some (a true (pre pair (pre pair L)) R) := rfl

/-- A later load can stop at the right marker produced by a pop,
rather than at blank. In that case the same parser starts in phase two,
with the remaining right tail passed through symbolically. -/
theorem everyMarkedPacketWord (w : List Token) (L R : Side) (H : R 0=false) :
    zrun (6+sweepTime w+(drain w.reverse .two L R).1)
      (a false L (pre p (pre (tapeWord w) (pre marker R)))) =
      some (drain w.reverse .two L R).2 := by
  rw [show 6+sweepTime w+(drain w.reverse .two L R).1=
      2+(sweepTime w+(4+(drain w.reverse .two L R).1)) by omega,
    zrunAdd,entry,Option.bind_some,zrunAdd,loadTapeWord,Option.bind_some,
    zrunAdd,turnAtMarker,Option.bind_some]
  exact drainExact _ .two _ _ H

theorem symbolicPacketWord (w : List Token) (L : Side) :
    let r := symbolic w.reverse .one []
    zrun (6+sweepTime w+r.time) (a false L (pre p (pre (tapeWord w) zeroSide))) =
      some (materialize r L zeroSide).2 := by
  have E := abstractExact w.reverse [] .one L zeroSide
  change drain w.reverse .one L zeroSide = materialize (symbolic w.reverse .one []) L zeroSide at E
  have Z := everyPacketWord w L
  rw [E] at Z
  exact Z

#print axioms everyMarkedPacketWord
#print axioms symbolicPacketWord
theorem oneAboveMarkerHalts (L R : Side) :
    zrun 5 (a true (pre pair (pre p L)) (push false R)) =
      some (d1 (pre pair L) (pre p (push false R))) := rfl

/-- At a zero-phase relaunch, the most recent output was a K.
Thus the next packet scan (if it ends at blank) ends its drain
with a K, and cannot produce exactly one pair over the left marker. -/
theorem relaunchEmitsTag (w out saved : List Token) (ph : Phase)
    (I : ph=.zero → ∃ t, out=.tagged::t)
    (E : (symbolic w ph out).boundary=.relaunch saved) :
    ∃ t, (symbolic w ph out).out=.tagged::t := by
  induction w generalizing ph out with
  | nil => cases ph <;> simp [symbolic] at E
  | cons f w ih =>
    cases f <;> cases ph
    · exact ih _ _ (by intro h; cases h) E
    · exact ih _ _ (by intro h; cases h) E
    · exact ih _ _ (by intro _; exact ⟨_,rfl⟩) E
    · exact ih _ _ (by intro h; cases h) E
    · exact I rfl
    · exact ih _ _ (by intro h; cases h) E
    · exact ih _ _ (by intro h; cases h) E
    · exact ih _ _ (by intro h; cases h) E

theorem lastTagNoOne (w out : List Token) (ph : Phase) :
    (symbolic (w++[.tagged]) ph out).boundary≠.one := by
  induction w generalizing ph out with
  | nil => cases ph <;> simp [symbolic,Result.wait]
  | cons f w ih =>
    cases f <;> cases ph <;>
      simp only [List.cons_append,symbolic,Result.wait] <;> first | exact ih _ _ | (intro h; cases h)

theorem relaunchNoImmediateOne (w saved : List Token)
    (E : (symbolic w .one []).boundary=.relaunch saved) :
    (symbolic (symbolic w .one []).out.reverse .one []).boundary≠.one := by
  obtain ⟨t,T⟩ := relaunchEmitsTag w [] saved .one (by intro h; cases h) E
  rw [T,List.reverse_cons]
  exact lastTagNoOne _ _ _

#print axioms oneAboveMarkerHalts
#print axioms relaunchNoImmediateOne
theorem twoAboveMarker (L R : Side) :
    zrun 15 (a true (pre pair (pre pair (pre p L))) (push false R)) =
      some (a false (pre pair L) (pre p (pre pair (push false R)))) := rfl
#print axioms twoAboveMarker
#print axioms abstractExact
#print axioms peel
#print axioms resume
end BB6.F368.PhaseStack
