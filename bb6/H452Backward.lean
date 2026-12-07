import Lean

/- A separately auditable literal H452 backward-domain checker.
   Tapes are indexed relative to the head; unspecified pattern cells are
   completely unrestricted.  No finite-support assumption is needed. -/
namespace BB6.H452.Backward

inductive Mode where
  | A | B | C | D | E | F
  deriving DecidableEq, BEq, Repr

def allModes : List Mode := [.A,.B,.C,.D,.E,.F]

def instruction : Mode → Bool → Option (Bool × Int × Mode)
  | .A, false => some (true, 1, .B)
  | .A, true  => some (false, -1, .F)
  | .B, false => some (true, -1, .C)
  | .B, true  => some (false, 1, .C)
  | .C, false => some (true, 1, .A)
  | .C, true  => some (true, -1, .D)
  | .D, false => some (false, 1, .B)
  | .D, true  => some (false, -1, .E)
  | .E, false => some (true, -1, .C)
  | .E, true  => some (false, -1, .B)
  | .F, false => none
  | .F, true  => some (true, -1, .A)

structure Cfg where
  mode : Mode
  tape : Int → Bool

def moved (d : Int) (write : Bool) (tape : Int → Bool) : Int → Bool :=
  fun i => if i+d=0 then write else tape (i+d)

def step (s : Cfg) : Option Cfg :=
  (instruction s.mode (s.tape 0)).map fun (w,d,q) => ⟨q,moved d w s.tape⟩

def blank : Cfg := ⟨.A,fun _ => false⟩

inductive Reach : Cfg → Prop
  | initial : Reach blank
  | next {s t : Cfg} : Reach s → step s = some t → Reach t

structure Pat where
  mode : Mode
  cells : List (Int × Bool)
  deriving DecidableEq, Repr

def patternHolds (p : Pat) (s : Cfg) : Prop :=
  s.mode = p.mode ∧ ∀ x ∈ p.cells, s.tape x.1 = x.2

def compatible (p : Pat) (d : Int) (w : Bool) : Bool :=
  p.cells.all fun x => if x.1 = -d then x.2 == w else true

def shifted (p : Pat) (d : Int) : List (Int × Bool) :=
  p.cells.filterMap fun x => if x.1 = -d then none else some (x.1+d,x.2)

def backEntry (p : Pat) (q : Mode) (b : Bool) : Option Pat :=
  match instruction q b with
  | none => none
  | some (w,d,v) =>
    if v = p.mode ∧ compatible p d w = true then
      some ⟨q,(0,b)::shifted p d⟩
    else none

def back (p : Pat) : List Pat :=
  allModes.flatMap fun q => [false,true].filterMap (backEntry p q)

theorem backSound {s t : Cfg} {p : Pat}
    (hs : step s = some t) (hm : patternHolds p t) :
    ∃ r ∈ back p, patternHolds r s := by
  rcases s with ⟨q,T⟩
  cases hi : instruction q (T 0) with
  | none => simp [step,hi] at hs
  | some v =>
    obtain ⟨w,d,z⟩ := v
    simp only [step,hi,Option.map_some,Option.some.injEq] at hs
    subst t
    have hz : z = p.mode := hm.1
    have hc : compatible p d w = true := by
      apply List.all_eq_true.mpr
      intro x hx
      by_cases hh : x.1 = -d
      · have ht := hm.2 x hx
        have h0 : x.1+d=0 := by omega
        have hval : w = x.2 := by simpa [moved,h0] using ht
        simp [hh,hval]
      · simp [hh]
    have hback : backEntry p q (T 0) = some ⟨q,(0,T 0)::shifted p d⟩ := by
      simp [backEntry,hi,hz,hc]
    refine ⟨⟨q,(0,T 0)::shifted p d⟩, ?_, rfl, ?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨q, ?_, ?_⟩
      · cases q <;> simp [allModes]
      · apply List.mem_filterMap.mpr
        exact ⟨T 0, by cases T 0 <;> simp, hback⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · rfl
      · change x ∈ shifted p d at hx
        obtain ⟨y,hy,hyx⟩ := List.mem_filterMap.mp hx
        by_cases hh : y.1 = -d
        · simp [hh] at hyx
        · simp only [hh,ite_false,Option.some.injEq] at hyx
          subst x
          have h0 : y.1+d ≠ 0 := by omega
          simpa [moved,h0] using hm.2 y hy

def ball : Nat → Pat → List Pat
  | 0, p => [p]
  | n+1, p => p :: (back p).flatMap (ball n)

def rejectsBlank (p : Pat) : Bool :=
  decide (p.mode ≠ .A) || p.cells.any (fun x => x.2)

def certificateOK (S : List Pat) : Bool :=
  S.all fun p => rejectsBlank p && (back p).all fun r => decide (r ∈ S)

private theorem blankNotMatched {p : Pat} (hb : rejectsBlank p = true) :
    ¬ patternHolds p blank := by
  intro hm
  have hq : p.mode = .A := hm.1.symm
  have ha : p.cells.any (fun x => x.2) = true := by simpa [rejectsBlank,hq] using hb
  obtain ⟨x,hx,hval⟩ := List.any_eq_true.mp ha
  have hh : false = x.2 := hm.2 x hx
  simp [← hh] at hval

theorem certificateSound (S : List Pat) (hc : certificateOK S = true)
    {s : Cfg} (hr : Reach s) : ∀ p ∈ S, ¬ patternHolds p s := by
  have hg (p : Pat) (hp : p ∈ S) :
      rejectsBlank p = true ∧ (back p).all (fun r => decide (r ∈ S)) = true := by
    have hh := List.all_eq_true.mp hc p hp
    simpa only [Bool.and_eq_true] using hh
  induction hr with
  | initial =>
    intro p hp
    exact blankNotMatched (hg p hp).1
  | next hs ht ih =>
    intro p hp hm
    obtain ⟨r,hback,hmr⟩ := backSound ht hm
    have he := List.all_eq_true.mp (hg p hp).2 r hback
    have hr : r ∈ S := of_decide_eq_true he
    exact ih r hr hmr

private theorem targetInBall (k : Nat) (p : Pat) : p ∈ ball k p := by
  cases k <;> simp [ball]

/-- Every completion of this sparse C pattern has a finite backward
certificate disjoint from the blank seed. In particular it excludes
the previously verified 164-step prepared halting tape. -/
def basinPattern : Pat := ⟨.C,[(0,false),(3,false),(8,false),(-1,true)]⟩

theorem basinCertificate : certificateOK (ball 8 basinPattern) = true := by decide

theorem basinNotReachable {s : Cfg} (hr : Reach s) : ¬ patternHolds basinPattern s :=
  certificateSound _ basinCertificate hr _ (targetInBall 8 _)

def zeroFourPattern : Pat := ⟨.C,[(0,false),(4,false),(-1,true)]⟩

theorem zeroFourCertificate : certificateOK (ball 4 zeroFourPattern) = true := by decide

theorem zeroFourNotReachable {s : Cfg} (hr : Reach s) : ¬ patternHolds zeroFourPattern s :=
  certificateSound _ zeroFourCertificate hr _ (targetInBall 4 _)

def oneSixPattern : Pat := ⟨.C,[(0,false),(3,false),(6,true),(-1,true)]⟩

theorem oneSixCertificate : certificateOK (ball 8 oneSixPattern) = true := by decide

theorem oneSixNotReachable {s : Cfg} (hr : Reach s) : ¬ patternHolds oneSixPattern s :=
  certificateSound _ oneSixCertificate hr _ (targetInBall 8 _)

#print axioms backSound
#print axioms basinNotReachable
#print axioms zeroFourNotReachable
#print axioms oneSixNotReachable

def LeftBlank (t : Int → Bool) : Prop := ∀ i < 0, t i = false

def LeftOne (t : Int → Bool) : Prop := t (-1) = true ∧ ∀ i < -1, t i = false

/-- An unbounded backward-closed domain. Its C branch contains a whole
family with a blank left half and a positive run of at least three. -/
def Escape (s : Cfg) : Prop :=
  match s.mode with
  | .A => LeftBlank s.tape ∧ s.tape 0 = false ∧ s.tape 1 = false ∧ s.tape 2 = true
  | .B => (LeftBlank s.tape ∧ s.tape 0 = true ∧ s.tape 1 = true ∧ s.tape 2 = true) ∨
          (LeftOne s.tape ∧ s.tape 0 = false ∧ s.tape 1 = true)
  | .C => LeftBlank s.tape ∧ s.tape 0 = true ∧ s.tape 1 = true ∧ s.tape 2 = true
  | .D => LeftBlank s.tape ∧ s.tape 0 = false ∧ s.tape 1 = true ∧ s.tape 2 = true ∧ s.tape 3 = true
  | .E => s.tape 1 = true
  | .F => False

private theorem pastRightBlank {T : Int → Bool} {w : Bool}
    (h : LeftBlank (moved 1 w T)) : LeftBlank T := by
  intro i hi
  have ht := h (i-1) (by omega)
  have he : i-1+1=i := by omega
  have hn : i ≠ 0 := by omega
  simpa [moved,he,hn] using ht

private theorem pastRightOne {T : Int → Bool} {w : Bool}
    (h : LeftOne (moved 1 w T)) : LeftBlank T := by
  intro i hi
  have ht := h.2 (i-1) (by omega)
  have he : i-1+1=i := by omega
  have hn : i ≠ 0 := by omega
  simpa [moved,he,hn] using ht

private theorem pastLeftFar {T : Int → Bool} {w : Bool}
    (h : LeftBlank (moved (-1) w T)) : ∀ i < -1, T i = false := by
  intro i hi
  have ht := h (i+1) (by omega)
  have he : i+1+(-1)=i := by omega
  have hn : i ≠ 0 := by omega
  simpa [moved,he,hn] using ht

private theorem pastLeftBlank {T : Int → Bool} {w : Bool}
    (h : LeftBlank (moved (-1) w T)) (h0 : T (-1) = false) : LeftBlank T := by
  intro i hi
  by_cases he : i = -1
  · simpa [he] using h0
  · exact pastLeftFar h i (by omega)

theorem escapeBack {s t : Cfg} (hs : step s = some t) (h : Escape t) : Escape s := by
  rcases s with ⟨q,T⟩
  cases q <;> cases hb : T 0 <;>
    simp only [step,hb,instruction,Option.map_some,Option.some.injEq,Option.map_none] at hs
  case F.false => cases hs
  all_goals subst t
  case A.false =>
    rcases h with hp | hp
    · have hbad := hp.1 (-1) (by decide)
      simp [moved] at hbad
    · exact ⟨pastRightOne hp.1,hb,hp.2.1,hp.2.2⟩
  case A.true => exact h.elim
  case B.false =>
    exact Or.inr ⟨⟨h.2.1,pastLeftFar h.1⟩,hb,h.2.2.2⟩
  case B.true =>
    exact Or.inl ⟨pastRightBlank h.1,hb,h.2.1,h.2.2.1⟩
  case C.false =>
    have hbad := h.1 (-1) (by decide)
    simp [moved] at hbad
  case C.true =>
    exact ⟨pastLeftBlank h.1 h.2.1,hb,h.2.2.2.1,h.2.2.2.2⟩
  case D.false =>
    rcases h with hp | hp
    · exact ⟨pastRightBlank hp.1,hb,hp.2.1,hp.2.2.1,hp.2.2.2⟩
    · have hbad := hp.1.1
      simp [moved] at hbad
  case D.true =>
    change moved (-1) false T 1 = true at h
    simp [moved] at h
  case E.false =>
    exact h.2.2.2
  case E.true =>
    rcases h with hp | hp
    · have hbad := hp.2.2.1
      simp [moved] at hbad
    · have hbad := hp.2.2
      simp [moved] at hbad
  case F.true =>
    have hbad := h.2.2.1
    simp [moved] at hbad

theorem escapeNotReachable {s : Cfg} (hr : Reach s) : ¬ Escape s := by
  induction hr with
  | initial => simp [Escape,blank]
  | next hs ht ih =>
    intro h
    exact ih (escapeBack ht h)

theorem cBlankLeftAndThreeOnesUnreachable {t : Int → Bool}
    (hr : Reach ⟨.C,t⟩) (hl : LeftBlank t)
    (h0 : t 0 = true) (h1 : t 1 = true) (h2 : t 2 = true) : False :=
  escapeNotReachable hr ⟨hl,h0,h1,h2⟩

#print axioms escapeBack
#print axioms cBlankLeftAndThreeOnesUnreachable


/- Exact finite-support certificates may stop in the already verified
   Escape domain instead of unrolling its infinite backward orbit. -/
structure ExactPat where
  mode : Mode
  ones : List Int
  deriving DecidableEq, Repr

def exactHolds (p : ExactPat) (s : Cfg) : Prop :=
  s.mode = p.mode ∧ ∀ i : Int, s.tape i = decide (i ∈ p.ones)

def exactShift (p : ExactPat) (d : Int) : List Int :=
  p.ones.filterMap fun i => if i = -d then none else some (i+d)

private theorem exactShiftMem (p : ExactPat) (d i : Int) :
    i ∈ exactShift p d ↔ i ≠ 0 ∧ i-d ∈ p.ones := by
  constructor
  · intro hm
    obtain ⟨x,hx,h⟩ := List.mem_filterMap.mp hm
    by_cases hz : x = -d
    · simp [hz] at h
    · simp only [hz,ite_false,Option.some.injEq] at h
      have hh : x = i-d := by omega
      exact ⟨by omega,hh ▸ hx⟩
  · rintro ⟨hi,hp⟩
    refine List.mem_filterMap.mpr ⟨i-d,hp,?_⟩
    have hh : i-d ≠ -d := by omega
    simp [hh]

def exactEntry (p : ExactPat) (q : Mode) (b : Bool) : Option ExactPat :=
  match instruction q b with
  | none => none
  | some (w,d,v) =>
    if v = p.mode ∧ w = decide (-d ∈ p.ones) then
      some ⟨q,(if b then [0] else []) ++ exactShift p d⟩
    else none

def exactBack (p : ExactPat) : List ExactPat :=
  allModes.flatMap fun q => [false,true].filterMap (exactEntry p q)

theorem exactBackSound {s t : Cfg} {p : ExactPat}
    (hs : step s = some t) (hm : exactHolds p t) :
    ∃ r ∈ exactBack p, exactHolds r s := by
  rcases s with ⟨q,T⟩
  cases hi : instruction q (T 0) with
  | none => simp [step,hi] at hs
  | some v =>
    obtain ⟨w,d,z⟩ := v
    simp only [step,hi,Option.map_some,Option.some.injEq] at hs
    subst t
    have hz : z = p.mode := hm.1
    have hw : w = decide (-d ∈ p.ones) := by
      have hh := hm.2 (-d)
      have hd : -d+d=0 := by omega
      simpa [moved,hd] using hh
    let r : ExactPat := ⟨q,(if T 0 then [0] else []) ++ exactShift p d⟩
    have hback : exactEntry p q (T 0) = some r := by
      simp [exactEntry,hi,hz,hw,r]
    refine ⟨r,?_,rfl,?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨q, ?_, ?_⟩
      · cases q <;> simp [allModes]
      · apply List.mem_filterMap.mpr
        exact ⟨T 0, by cases T 0 <;> simp, hback⟩
    · intro i
      change T i = decide (i ∈ (if T 0 then [0] else []) ++ exactShift p d)
      by_cases h0 : i = 0
      · subst i
        by_cases hb : T 0 = true
        · simp [hb,exactShiftMem]
        · have hf : T 0 = false := by cases ht : T 0 <;> simp_all
          simp [hf,exactShiftMem]
      · have hval : T i = decide (i-d ∈ p.ones) := by
          have hh := hm.2 (i-d)
          simpa [moved,h0] using hh
        by_cases hb : T 0 = true <;> simp [hb,h0,exactShiftMem,hval]

def exactEscape (p : ExactPat) : Bool :=
  decide (p.mode = .C ∧ 0 ∈ p.ones ∧ 1 ∈ p.ones ∧ 2 ∈ p.ones) &&
    p.ones.all fun i => decide (0 ≤ i)

private theorem exactEscapeSound {p : ExactPat} {s : Cfg}
    (he : exactEscape p = true) (hh : exactHolds p s) : Escape s := by
  have he' : decide (p.mode = .C ∧ 0 ∈ p.ones ∧ 1 ∈ p.ones ∧ 2 ∈ p.ones) = true ∧
      (p.ones.all fun i => decide (0 ≤ i)) = true := by
    simpa only [exactEscape,Bool.and_eq_true] using he
  obtain ⟨hq,h0,h1,h2⟩ := of_decide_eq_true he'.1
  rcases s with ⟨q,T⟩
  have hs : q = .C := hh.1.trans hq
  subst q
  refine ⟨?_,by simpa [h0] using hh.2 0,by simpa [h1] using hh.2 1,by simpa [h2] using hh.2 2⟩
  intro i hi
  have hn : i ∉ p.ones := by
    intro hm
    have hh' : 0 ≤ i := of_decide_eq_true (List.all_eq_true.mp he'.2 i hm)
    omega
  simpa [hn] using hh.2 i

def exactBall : Nat → ExactPat → List ExactPat
  | 0, p => [p]
  | n+1, p => p :: if exactEscape p then [] else (exactBack p).flatMap (exactBall n)

def exactCertOK (S : List ExactPat) : Bool :=
  S.all fun p => decide (p.mode ≠ .A ∨ p.ones ≠ []) &&
    (exactEscape p || (exactBack p).all fun r => decide (r ∈ S))

theorem exactCertificateSound (S : List ExactPat) (hc : exactCertOK S = true)
    {s : Cfg} (hr : Reach s) : ∀ p ∈ S, ¬ exactHolds p s := by
  have hg (p : ExactPat) (hp : p ∈ S) :
      decide (p.mode ≠ .A ∨ p.ones ≠ []) = true ∧
        (exactEscape p || (exactBack p).all (fun r => decide (r ∈ S))) = true := by
    have hh := List.all_eq_true.mp hc p hp
    simpa only [Bool.and_eq_true] using hh
  induction hr with
  | initial =>
    intro p hp hh
    have hq : p.mode = .A := hh.1.symm
    rcases (of_decide_eq_true (hg p hp).1 : p.mode ≠ .A ∨ p.ones ≠ []) with hq' | hw
    · exact hq' hq
    · cases hlist : p.ones with
      | nil => exact hw hlist
      | cons x xs =>
        have hx : false = decide (x ∈ p.ones) := hh.2 x
        simp [hlist] at hx
  | next hs ht ih =>
    intro p hp hm
    by_cases he : exactEscape p = true
    · exact escapeNotReachable (Reach.next hs ht) (exactEscapeSound he hm)
    · obtain ⟨r,hback,hmr⟩ := exactBackSound ht hm
      have hc' : (exactBack p).all (fun r => decide (r ∈ S)) = true := by
        simpa [he] using (hg p hp).2
      have hmem : r ∈ S := of_decide_eq_true (List.all_eq_true.mp hc' r hback)
      exact ih r hmem hmr

private theorem targetInExactBall (k : Nat) (p : ExactPat) : p ∈ exactBall k p := by
  cases k <;> simp [exactBall]

/-- The noninductive C-return fixture with right O1 W1 and no further
tape support leads backward to the infinite Escape domain. -/
def exactReturnFixture : ExactPat := ⟨.C,[-7,-5,-4,-2,-1,1,3,4]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exactReturnFixtureCertificate : exactCertOK (exactBall 35 exactReturnFixture) = true := by
  decide +kernel

theorem exactReturnFixtureUnreachable {s : Cfg} (hr : Reach s) :
    ¬ exactHolds exactReturnFixture s :=
  exactCertificateSound _ exactReturnFixtureCertificate hr _ (targetInExactBall 35 _)

#print axioms exactBackSound
#print axioms exactReturnFixtureUnreachable

end BB6.H452.Backward
