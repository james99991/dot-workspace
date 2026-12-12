import F368ClassifiedEpisode

/- Preserve the absorbing halt state in the finite transducer.
The accepting paths point at stopping inputs rather than successful
outputs. No transition-table extraction is trusted here. -/
namespace BB6.F368.StopRecognizer
open BB6.F368.SymbolicOuter (Outer virtual)
open BB6.F368.SymbolicPath (virtuals grouped lastSeen)
open BB6.F368.BufferedWire
open BB6.F368.CanonicalPath
open BB6.F368.ClassifiedEpisode
open BB6.F368.TwoSweep
open BB6.F368.RightLanguage (Lang)
open BB6.F368.PhysicalPath (normalizedDatum encodedRightInput)

def useful (s : State) : Bool :=
  match s with
  | .bad => false
  | _ => true

def glue (v : State × List Nat) (s : State → Outer) : List (Outer × List Nat) :=
  if useful v.1 then [(s v.1,v.2)] else []

def advance : Outer → Nat → List (Outer × List Nat)
  | .far, 0 => [(.far,[0]),(.datum 0 false .start,[0])]
  | .far, 1 => [(.far,[1])]
  | .datum n last w, 2 => if n=2 ∧ last=false then [(.head w,[])] else []
  | .datum n _ w, b =>
    if b<2 then
      let v := b=1
      let payload : Bool := decide v
      let rd := if n=0 then (w,[]) else run w (virtual payload)
      glue rd (.starter (min (n+1) 2) payload)
    else []
  | .starter n last w, 1 => [(.datum n last w,[])]
  | .head w, b => if b<2 then glue (run w (virtual (b==1))) .left else []
  | .left w, b => if b<2 then glue (step w (b==1)) .left else []
  | _,_ => []

def stopping : Outer → Bool
  | .left w => (run w (List.replicate 12 false)).1 == .halt
  | _ => false

inductive Path : Outer → List Nat → List Nat → Outer → Prop
  | nil (s : Outer) : Path s [] [] s
  | cons {s t u : Outer} {b : Nat} {w ins outs : List Nat} :
      (t,w)∈advance s b → Path t ins outs u → Path s (b::ins) (w++outs) u

theorem Path.append {s t u : Outer} {ins outs more further : List Nat}
    (H : Path s ins outs t) (K : Path t more further u) :
    Path s (ins++more) (outs++further) u := by
  induction H with
  | nil => exact K
  | cons E _ ih => simpa only [List.cons_append,List.append_assoc] using Path.cons E (ih K)

private theorem badRun (w : List Bool) : run .bad w=(.bad,[]) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change ((run .bad w).1,[]++(run .bad w).2) = _
    rw [ih]; rfl

theorem usefulInitial (w : State) (bs : List Bool) (h : useful (run w bs).1=true) :
    useful w=true := by
  cases w <;> first | rfl | simp [badRun,useful] at h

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

theorem wholeStopBody (v x : Bool) (ds ell : List Bool)
    (nonempty : ds≠[]) (last : lastSeen v ds=false)
    (endStop : (run .start ((virtuals ds++virtual x)++ell++List.replicate 12 false)).1=.halt) :
    ∃ (s : Outer) (w : List Nat),
      Path (.datum 1 v .start) (bits (grouped ds)++[2,bit x]++bits ell) w s ∧
      stopping s=true := by
  let a := run .start (virtuals ds)
  let b := run a.1 (virtual x)
  let c := run b.1 ell
  have F : (run c.1 (List.replicate 12 false)).1=.halt := by
    simpa only [runAppend] using endStop
  have Hc : useful c.1=true := usefulInitial _ _ (by rw [F]; rfl)
  have Hb : useful b.1=true := usefulInitial _ _ Hc
  have Ha : useful a.1=true := usefulInitial _ _ Hb
  have D := pairsFromFirst ds v .start nonempty Ha
  rw [last] at D
  have P := (D.append (anchorPath a.1)).append (headPath x a.1 Hb)
  have Q := P.append (leftPath b.1 ell Hc)
  refine ⟨.left c.1,a.2++b.2++c.2,?_,?_⟩
  · simpa only [List.append_nil,List.append_assoc,List.singleton_append,a,b,c] using Q
  · change ((run c.1 (List.replicate 12 false)).1 == .halt)=true
    rw [F]; rfl

theorem shortImplicit : Path (.starter 1 false .start) [1] [] (.datum 1 false .start) :=
  Path.cons (s:=.starter 1 false .start) (b:=1) (w:=[]) (by decide) (.nil _)

theorem longImplicit : Path (.datum 0 false .start) [1,1] [] (.datum 1 true .start) :=
  Path.cons (s:=.datum 0 false .start) (b:=1) (t:=.starter 1 true .start) (w:=[]) (by decide)
    (Path.cons (b:=1) (w:=[]) (by decide) (.nil _))

def recognizesStop (u : List Nat) : Prop :=
  ∃ (i : Root) (s : Outer) (w : List Nat), Path i.state u w s ∧ stopping s=true

theorem recognizesClassifiedStop (v x : Bool) (vs ts ell : List Bool)
    (pr : Prefix101 (pre (inputRight vs v ts) zeroSide))
    (halt : bankState x ell vs=.halt) :
    recognizesStop (encode x ell (inputRight vs v ts)) := by
  rw [inputSide] at pr
  obtain ⟨nonempty,last⟩ := normalizedDatum _ _ _ pr
  unfold bankState BB6.F368.ReverseSweep.bank at halt
  have H := wholeStopBody v x vs.reverse ell (by simpa using nonempty) last halt
  obtain ⟨s,w,D,F⟩ := H
  cases ts with
  | nil =>
    have I : encode x ell (inputRight vs v []) =
        (if v then [1,1] else [1])++bits (grouped vs.reverse)++[2,bit x]++bits ell := by
      cases v <;> simp [encode,inputRight,grouped,BB6.F368.ReverseSweep.reversePairs,
        BB6.F368.ReverseSweep.reverseEncoding,bits,bit,List.append_assoc]
    cases v
    · refine ⟨.data0,s,[]++w,?_,F⟩
      rw [I]; simpa only [Root.state,ite_false,Bool.false_eq_true,List.append_assoc,List.nil_append]
        using shortImplicit.append D
    · refine ⟨.delimiter0,s,[]++w,?_,F⟩
      rw [I]; simpa only [Root.state,ite_true,List.append_assoc,List.nil_append]
        using longImplicit.append D
  | cons t ts =>
    refine ⟨.explicit,s,(bits (t::ts).reverse++[0])++w,?_,F⟩
    rw [inputRight,encodedRightInput]
    simpa only [Root.state,List.append_assoc] using
      ((farPath (t::ts).reverse).append (enterPath v)).append D

open BB6.F368.AuthenticAllowed
open BB6.F368.CodeWords

def TrailStop : Prop :=
  ∃ (m : Nat) (x v : Bool) (ell vs ts : List Bool),
    AnchorTrail m (a x (pre ell zeroSide) (pre (inputRight vs v ts) zeroSide)) ∧
    accepted x ell (inputRight vs v ts) ∧
    bankState x ell vs=.halt

private theorem nextOrWitness {m : Nat} {c : Zip} (H : AnchorTrail m c) :
    TrailStop ∨ ∃ n d, 0<n ∧ zrun n c=some d ∧ Anchor d := by
  obtain ⟨x,ell,rho,E,A,pr,lang⟩ := trailAnchored H
  subst c
  obtain ⟨vs,v,ts,rfl⟩ := canonicalInputSplit rho (acceptedCanonicalRight A) pr lang
  rcases classifiedPhysicalPaths x v ell vs ts pr lang with stop|ret
  · exact Or.inl ⟨m,x,v,ell,vs,ts,H,A,stop.1⟩
  · obtain ⟨_,n,h,lo,ro,N,Z,S,langOut,prOut⟩ := ret
    obtain ⟨i,j,u,U,AU⟩ := wordsClosed S (encodeAlpha _ _ _) (encodeAlpha _ _ _) A
    obtain ⟨lc,rc,E,L,R⟩ := removePadding h lo ro i j u U (acceptedHasHead AU)
    rw [E] at AU
    refine Or.inr ⟨n,_,N,Z,h,lc,rc,?_,AU,prOut,langOut⟩
    rw [L,R]

private def blank := readRaw BB6.F368.RawFour.blank

private theorem unboundedTrail (no : ¬ TrailStop) (m : Nat) :
    ∃ t c, m≤t ∧ AnchorTrail m c ∧ zrun t blank=some c := by
  induction m with
  | zero => exact ⟨7,_,by decide,.seed,blankSeven⟩
  | succ m ih =>
    obtain ⟨t,c,T,C,Z⟩ := ih
    rcases nextOrWitness C with w|⟨n,d,N,W,D⟩
    · exact False.elim (no w)
    · exact ⟨t+n,d,by omega,.next C D N W,by rw [zrunAdd,Z,Option.bind_some]; exact W⟩

theorem blankHaltIffTrailStop :
    (∃ n J K, zrun n blank=some (d1 J K)) ↔ TrailStop := by
  constructor
  · rintro ⟨n,J,K,Z⟩
    by_cases h : TrailStop
    · exact h
    · exfalso
      obtain ⟨t,c,T,_,W⟩ := unboundedTrail h (n+1)
      obtain ⟨k,E⟩ : ∃ k, t=n+(k+1) := ⟨t-n-1,by omega⟩
      rw [E,zrunAdd,Z,Option.bind_some] at W
      change none=some c at W
      contradiction
  · rintro ⟨m,x,v,ell,vs,ts,H,_,B⟩
    obtain ⟨_,_,_,_,_,P,L⟩ := trailAnchored H
    rcases classifiedPhysicalPaths x v ell vs ts P L with ⟨_,n,J,K,_,Z⟩|ret
    · obtain ⟨t,T⟩ := trailRooted H
      exact ⟨t+n,J,K,by unfold blank; rw [zrunAdd,T,Option.bind_some]; exact Z⟩
    · exact False.elim (by rw [B] at ret; exact State.noConfusion ret.1)

theorem noBlankHaltOfGuard
    (avoid : ∀ (m : Nat) (x : Bool) (ell rho : List Bool),
      AnchorTrail m (a x (pre ell zeroSide) (pre rho zeroSide)) →
      accepted x ell rho → ¬ recognizesStop (encode x ell rho)) :
    ¬ ∃ n J K, zrun n blank=some (d1 J K) := by
  intro halt
  obtain ⟨m,x,v,ell,vs,ts,H,A,B⟩ := blankHaltIffTrailStop.mp halt
  have P := (trailAnchored H)
  obtain ⟨_,_,_,_,_,pr,_⟩ := P
  exact avoid _ _ _ _ H A (recognizesClassifiedStop v x vs ts ell pr B)

#print axioms blankHaltIffTrailStop
#print axioms noBlankHaltOfGuard

#print axioms recognizesClassifiedStop
end BB6.F368.StopRecognizer
