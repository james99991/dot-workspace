import F368SymbolicOuter

namespace BB6.F368.SymbolicPath
open BB6.F368.SymbolicOuter
open BB6.F368.BufferedWire

def grouped (ds : List Bool) : List Bool := ds.flatMap fun b => [b,true]
def virtuals (ds : List Bool) : List Bool := ds.flatMap virtual
def lastSeen (d : Bool) (ds : List Bool) := ds.foldl (fun _ z => z) d

theorem virtualsAppend (as bs : List Bool) : virtuals (as++bs)=virtuals as++virtuals bs :=
  List.flatMap_append

private theorem badRun (w : List Bool) : run .bad w=(.bad,[]) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change ((run .bad w).1,[]++(run .bad w).2) = _
    rw [ih]; rfl

theorem usefulInitial (w : State) (bs : List Bool) (h : useful (run w bs).1=true) :
    useful w=true := by
  cases w <;> first | rfl | simp [badRun,haltRun,useful] at h

theorem usefulCut (w : State) (as bs : List Bool)
    (h : useful (run w (as++bs)).1=true) : useful (run w as).1=true := by
  rw [runAppend] at h
  exact usefulInitial _ _ h

theorem usefulAfter (w : State) (as bs : List Bool)
    (h : useful (run w (as++bs)).1=true) : useful (run (run w as).1 bs).1=true := by
  rw [runAppend] at h
  exact h

theorem farPath (ts : List Bool) : Path .far (bits ts) (bits ts) .far := by
  induction ts with
  | nil => exact .nil _
  | cons b bs ih =>
    change Path .far (bit b::bits bs) ([bit b]++bits bs) .far
    exact .cons (by cases b <;> simp [bit,advance]) ih

theorem enterPath (v : Bool) :
    Path .far [0,bit v,1] [0] (.datum 1 v .start) := by
  refine .cons (t:=.datum 0 false .start) (w:=[0]) (by decide) ?_
  refine .cons (t:=.starter 1 v .start) (w:=[]) ?_ ?_
  · cases v <;> simp [bit,advance,glue,useful]
  · exact .cons (w:=[]) (by cases v <;> decide) (.nil _)

theorem onePair (n : Nat) (last b : Bool) (w : State) (hn : 0<n)
    (h : useful (run w (virtual b)).1=true) :
    Path (.datum n last w) [bit b,1] (run w (virtual b)).2
      (.datum (min (n+1) 2) b (run w (virtual b)).1) := by
  have E : n≠0 := by omega
  have K : (Outer.starter (min (n+1) 2) b (run w (virtual b)).1,(run w (virtual b)).2)∈
      advance (.datum n last w) (bit b) := by
    cases b <;> simp [advance,glue,bit,E,h]
  have J : (Outer.datum (min (n+1) 2) b (run w (virtual b)).1,[])∈
      advance (.starter (min (n+1) 2) b (run w (virtual b)).1) 1 := by simp [advance]
  simpa only [List.append_nil] using Path.cons K (Path.cons J (.nil _))

theorem pairsTwo (ds : List Bool) (last : Bool) (w : State)
    (h : useful (run w (virtuals ds)).1=true) :
    Path (.datum 2 last w) (bits (grouped ds)) (run w (virtuals ds)).2
      (.datum 2 (lastSeen last ds) (run w (virtuals ds)).1) := by
  induction ds generalizing last w with
  | nil => exact .nil _
  | cons b ds ih =>
    change useful (run w (virtual b++virtuals ds)).1=true at h
    have B := onePair 2 last b w (by decide) (usefulCut _ _ _ h)
    have D := ih b (run w (virtual b)).1 (usefulAfter _ _ _ h)
    have P := B.append D
    change Path (.datum 2 last w) (bits ([b,true]++grouped ds))
      (run w (virtual b++virtuals ds)).2
      (.datum 2 (lastSeen b ds) (run w (virtual b++virtuals ds)).1)
    rw [runAppend,show bits ([b,true]++grouped ds)=[bit b,1]++bits (grouped ds)
      by simp [bits,bit]]
    exact P

theorem pairsFromFirst (ds : List Bool) (last : Bool) (w : State)
    (hn : ds≠[]) (h : useful (run w (virtuals ds)).1=true) :
    Path (.datum 1 last w) (bits (grouped ds)) (run w (virtuals ds)).2
      (.datum 2 (lastSeen last ds) (run w (virtuals ds)).1) := by
  cases ds with
  | nil => contradiction
  | cons b ds =>
    change useful (run w (virtual b++virtuals ds)).1=true at h
    have B := onePair 1 last b w (by decide) (usefulCut _ _ _ h)
    have D := pairsTwo ds b (run w (virtual b)).1 (usefulAfter _ _ _ h)
    have P := B.append D
    change Path (.datum 1 last w) (bits ([b,true]++grouped ds))
      (run w (virtual b++virtuals ds)).2
      (.datum 2 (lastSeen b ds) (run w (virtual b++virtuals ds)).1)
    rw [runAppend,show bits ([b,true]++grouped ds)=[bit b,1]++bits (grouped ds)
      by simp [bits,bit]]
    exact P

theorem anchorPath (w : State) : Path (.datum 2 false w) [2] [] (.head w) :=
  Path.cons (s:=.datum 2 false w) (t:=.head w) (b:=2) (w:=[]) (by simp [advance]) (.nil _)

theorem headPath (b : Bool) (w : State) (H : useful (run w (virtual b)).1=true) :
    Path (.head w) [bit b] (run w (virtual b)).2 (.left (run w (virtual b)).1) := by
  have K : (Outer.left (run w (virtual b)).1,(run w (virtual b)).2)∈advance (.head w) (bit b) := by
    cases b <;> simp [advance,glue,bit,H]
  simpa only [List.append_nil] using Path.cons K (.nil _)

theorem leftPath (w : State) (bs : List Bool) (h : useful (run w bs).1=true) :
    Path (.left w) (bits bs) (run w bs).2 (.left (run w bs).1) := by
  induction bs generalizing w with
  | nil => exact .nil _
  | cons b bs ih =>
    change useful (run (step w b).1 bs).1=true at h
    have H := usefulInitial _ _ h
    have K : (Outer.left (step w b).1,(step w b).2)∈advance (.left w) (bit b) := by
      cases b <;> simp [advance,glue,bit,H]
    exact .cons K (ih _ h)

theorem lastSeenAppend (b : Bool) (ls rs : List Bool) :
    lastSeen b (ls++rs)=lastSeen (lastSeen b ls) rs := List.foldl_append

/-- All accepted symbolic paths can now be constructed directly
from the actual outer split, with the right scan and the virtual
bank grouped independently of the numeric table. -/
theorem wholeBody (v x : Bool) (ds ell : List Bool)
    (nonempty : ds≠[]) (last : lastSeen v ds=false)
    (endOk : (run .start ((virtuals ds++virtual x)++ell++List.replicate 12 false)).1=.copy) :
    ∃ (s : Outer) (w fin : List Nat),
      Path (.datum 1 v .start) (bits (grouped ds)++[2,bit x]++bits ell) w s ∧
      finish s=some fin ∧
      w++fin=(run .start ((virtuals ds++virtual x)++ell++List.replicate 12 false)).2 := by
  let a := run .start (virtuals ds)
  let b := run a.1 (virtual x)
  let c := run b.1 ell
  have F : (run c.1 (List.replicate 12 false)).1=.copy := by
    simpa only [runAppend] using endOk
  have Hc : useful c.1=true := usefulInitial _ _ (by rw [F]; rfl)
  have Hb : useful b.1=true := usefulInitial _ _ Hc
  have Ha : useful a.1=true := usefulInitial _ _ Hb
  have D := pairsFromFirst ds v .start nonempty Ha
  rw [last] at D
  have P := (D.append (anchorPath a.1)).append (headPath x a.1 Hb)
  have Q := P.append (leftPath b.1 ell Hc)
  refine ⟨.left c.1,a.2++b.2++c.2,(run c.1 (List.replicate 12 false)).2,?_,?_,?_⟩
  · simpa only [List.append_nil,List.append_assoc,List.singleton_append,a,b,c] using Q
  · change (if (run c.1 (List.replicate 12 false)).1=.copy then _ else none)=_
    exact ite_eq_left F
  · simp only [runAppend,List.append_assoc,a,b,c]

theorem wholePath (v x : Bool) (ds ts ell : List Bool)
    (nonempty : ds≠[]) (last : lastSeen v ds=false)
    (endOk : (run .start ((virtuals ds++virtual x)++ell++List.replicate 12 false)).1=.copy) :
    ∃ (s : Outer) (w fin : List Nat),
      Path .far (bits ts.reverse++[0,bit v,1]++bits (grouped ds)++[2,bit x]++bits ell) w s ∧
      finish s=some fin ∧
      w++fin=bits ts.reverse++[0]++
        (run .start ((virtuals ds++virtual x)++ell++List.replicate 12 false)).2 := by
  obtain ⟨s,w,fin,D,F,V⟩ := wholeBody v x ds ell nonempty last endOk
  exact ⟨s,_,fin,by simpa only [List.append_assoc] using
    ((farPath ts.reverse).append (enterPath v)).append D,F,by simp [List.append_assoc,V]⟩

theorem shortImplicit : Path (.starter 1 false .start) [1] [] (.datum 1 false .start) :=
  Path.cons (s:=.starter 1 false .start) (b:=1) (w:=[]) (by decide) (.nil _)

theorem longImplicit : Path (.datum 0 false .start) [1,1] [] (.datum 1 true .start) :=
  Path.cons (s:=.datum 0 false .start) (b:=1) (t:=.starter 1 true .start) (w:=[]) (by decide)
    (Path.cons (b:=1) (w:=[]) (by decide) (.nil _))

#print axioms wholePath
end BB6.F368.SymbolicPath
