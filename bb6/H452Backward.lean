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

/- Literal sufficient halting stencils, independent of the counted model.
   No hypothesis about unmentioned tape cells, counters, support, or guards. -/
def ticks : Nat → Cfg → Option Cfg
  | 0, s => some s
  | n+1, s => (step s).bind (ticks n)

def HaltsAt (n : Nat) (s : Cfg) : Prop :=
  ∃ t, ticks n s = some t ∧ step t = none

private theorem prefixHalt {r s : Cfg} {n : Nat}
    (hs : step r = some s) (h : HaltsAt n s) : HaltsAt (n+1) r := by
  obtain ⟨t,ht,hn⟩ := h
  exact ⟨t,by simpa only [ticks,hs,Option.bind_some] using ht,hn⟩

private theorem unchangedLeft (T : Int → Bool) (w : Bool) (i : Int) (hi : i ≤ 0) :
    moved (-1) w T i = T (i-1) := by
  have hn : i + (-1) ≠ 0 := by omega
  simp [moved,hn,Int.sub_eq_add_neg]

private theorem leftRead (T : Int → Bool) (w : Bool) :
    moved (-1) w T 0 = T (-1) := by
  simp [moved]

private theorem fEvenLiteral (j : Nat) (T : Int → Bool)
    (ones : ∀ i : Nat, i < 2*j → T (-(i : Int)) = true)
    (stop : T (-((2*j : Nat) : Int)) = false) : HaltsAt (2*j) ⟨.F,T⟩ := by
  induction j generalizing T with
  | zero =>
    change T 0 = false at stop
    exact ⟨_,rfl,by simp [step,stop,instruction]⟩
  | succ j ih =>
    have h0 := ones 0 (by omega)
    have h1 := ones 1 (by omega)
    change T 0 = true at h0
    change T (-1) = true at h1
    let U := moved (-1) true T
    let V := moved (-1) false U
    have hu : U 0 = true := by simpa [U,leftRead] using h1
    have hF : step ⟨.F,T⟩ = some ⟨.A,U⟩ := by simp [step,h0,instruction,U]
    have hA : step ⟨.A,U⟩ = some ⟨.F,V⟩ := by simp [step,hu,instruction,V]
    have shift (i : Nat) : V (-(i : Int)) = T (-((i+2 : Nat) : Int)) := by
      unfold V U
      rw [unchangedLeft _ _ _ (by omega),unchangedLeft _ _ _ (by omega)]
      congr 1 <;> omega
    have hv (i : Nat) (hi : i < 2*j) : V (-(i : Int)) = true := by
      rw [shift]
      exact ones (i+2) (by omega)
    have hz : V (-((2*j : Nat) : Int)) = false := by
      rw [shift]
      have he : 2*j+2 = 2*(j+1) := by omega
      rw [he]
      exact stop
    have h := prefixHalt hF (prefixHalt hA (ih V hv hz))
    have he : 2*j+1+1 = 2*(j+1) := by omega
    simpa only [he] using h

/-- At primitive C, a zero followed on the left by an odd run of ones and
then zero is fatal whenever the immediate right cell is one. -/
theorem cOddLiteralHalts (j : Nat) (T : Int → Bool) (h0 : T 0 = false)
    (right : T 1 = true)
    (ones : ∀ i : Nat, 1 ≤ i → i ≤ 2*j+1 → T (-(i : Int)) = true)
    (stop : T (-((2*j+2 : Nat) : Int)) = false) :
    HaltsAt (2*j+4) ⟨.C,T⟩ := by
  let U := moved 1 true T
  let V := moved (-1) false U
  have hsC : step ⟨.C,T⟩ = some ⟨.A,U⟩ := by simp [step,instruction,h0,U]
  have hU : U 0 = true := by simpa [U,moved] using right
  have hsA : step ⟨.A,U⟩ = some ⟨.F,V⟩ := by simp [step,instruction,hU,V]
  have vz : V 0 = true := by simp [V,U,moved]
  have vp (i : Int) (hi : i < 0) : V i = T i := by
    have h1 : i + (-1) ≠ 0 := by omega
    have hn : i ≠ 0 := by omega
    have h3 : i + (-1) + 1 = i := by omega
    simp [V,U,moved,h1,hn,h3]
  have hn (i : Nat) (hi : i < 2*(j+1)) : V (-(i : Int)) = true := by
    by_cases hz : i = 0
    · simpa [hz] using vz
    · rw [vp _ (by omega)]
      exact ones i (by omega) (by omega)
  have he : 2*(j+1) = 2*j+2 := by omega
  have hf : V (-((2*(j+1) : Nat) : Int)) = false := by
    rw [vp _ (by omega),he]
    exact stop
  have h := prefixHalt hsC (prefixHalt hsA (fEvenLiteral (j+1) V hn hf))
  have hk : 2*(j+1)+1+1 = 2*j+4 := by omega
  simpa only [hk] using h

private theorem cShortLiteral (T : Int → Bool) (h0 : T 0 = false)
    (h1 : T 1 = true) (hm1 : T (-1) = true) (hm2 : T (-2) = false) :
    HaltsAt 4 ⟨.C,T⟩ :=
  cOddLiteralHalts 0 T h0 h1 (by
    intro i hi hj
    have he : i = 1 := by omega
    subst i
    exact hm1) hm2

/-- The C-left binary prefix 1110010 halts outright, without any condition
on the entire right half. The first four steps reach the short C stencil. -/
theorem cTripleLiteralHalts (T : Int → Bool)
    (h0 : T 0 = true) (h1 : T (-1) = true) (h2 : T (-2) = true)
    (h3 : T (-3) = false) (h4 : T (-4) = false)
    (h5 : T (-5) = true) (h6 : T (-6) = false) : HaltsAt 8 ⟨.C,T⟩ := by
  let U := moved (-1) true T
  let V := moved (-1) false U
  let W := moved (-1) false V
  let X := moved (-1) true W
  have hU : U 0 = true := by simpa [U,moved] using h1
  have hV : V 0 = true := by simpa [V,U,moved] using h2
  have hW : W 0 = false := by simpa [W,V,U,moved] using h3
  have hX0 : X 0 = false := by simpa [X,W,V,U,moved] using h4
  have hX1 : X 1 = true := by simp [X,moved]
  have hXm1 : X (-1) = true := by simpa [X,W,V,U,moved] using h5
  have hXm2 : X (-2) = false := by simpa [X,W,V,U,moved] using h6
  have hsC : step ⟨.C,T⟩ = some ⟨.D,U⟩ := by simp [step,instruction,h0,U]
  have hsD : step ⟨.D,U⟩ = some ⟨.E,V⟩ := by simp [step,instruction,hU,V]
  have hsE : step ⟨.E,V⟩ = some ⟨.B,W⟩ := by simp [step,instruction,hV,W]
  have hsB : step ⟨.B,W⟩ = some ⟨.C,X⟩ := by simp [step,instruction,hW,X]
  exact prefixHalt hsC (prefixHalt hsD (prefixHalt hsE (prefixHalt hsB (cShortLiteral X hX0 hX1 hXm1 hXm2))))

theorem eZeroLiteralHalts (T : Int → Bool)
    (h0 : T 0 = false) (h1 : T (-1) = false)
    (h2 : T (-2) = true) (h3 : T (-3) = false) : HaltsAt 5 ⟨.E,T⟩ := by
  let U := moved (-1) true T
  have hsE : step ⟨.E,T⟩ = some ⟨.C,U⟩ := by simp [step,instruction,h0,U]
  apply prefixHalt hsE
  exact cShortLiteral U (by simpa [U,moved] using h1) (by simp [U,moved])
    (by simpa [U,moved] using h2) (by simpa [U,moved] using h3)

theorem eOneLiteralHalts (T : Int → Bool)
    (h0 : T 0 = true) (h1 : T (-1) = false) (h2 : T (-2) = false)
    (h3 : T (-3) = true) (h4 : T (-4) = false) : HaltsAt 6 ⟨.E,T⟩ := by
  let U := moved (-1) false T
  let V := moved (-1) true U
  have hU : U 0 = false := by simpa [U,moved] using h1
  have hsE : step ⟨.E,T⟩ = some ⟨.B,U⟩ := by simp [step,instruction,h0,U]
  have hsB : step ⟨.B,U⟩ = some ⟨.C,V⟩ := by simp [step,instruction,hU,V]
  apply prefixHalt hsE
  apply prefixHalt hsB
  exact cShortLiteral V (by simpa [V,U,moved] using h2) (by simp [V,moved])
    (by simpa [V,U,moved] using h3) (by simpa [V,U,moved] using h4)

#print axioms cOddLiteralHalts
#print axioms cTripleLiteralHalts
#print axioms eZeroLiteralHalts
#print axioms eOneLiteralHalts

/-- A single literal cylinder family replaces all five macro hazards:
zero under C, one immediately right, and an odd left run of ones. -/
def OddCSite (s : Cfg) : Prop :=
  s.mode = .C ∧ s.tape 0 = false ∧ s.tape 1 = true ∧
  ∃ j : Nat, (∀ i : Nat, 1 ≤ i → i ≤ 2*j+1 → s.tape (-(i : Int)) = true) ∧
    s.tape (-((2*j+2 : Nat) : Int)) = false

private def EvenFRun (T : Int → Bool) : Prop :=
  ∃ j : Nat, (∀ i : Nat, i < 2*j → T (-(i : Int)) = true) ∧
    T (-((2*j : Nat) : Int)) = false

private def safeModes (s : Cfg) : Prop :=
  (s.mode = .F → ¬ EvenFRun s.tape) ∧
  (s.mode = .A → s.tape 0 = true → ¬ EvenFRun (moved (-1) false s.tape))

private theorem cA_NoEven (T : Int → Bool) (hc : T 0 = false)
    (hno : ¬ OddCSite ⟨.C,T⟩) (hr : moved 1 true T 0 = true) :
    ¬ EvenFRun (moved (-1) false (moved 1 true T)) := by
  intro hev
  let V := moved (-1) false (moved 1 true T)
  change EvenFRun V at hev
  have v0 : V 0 = true := by simp [V,moved]
  have vp (i : Int) (hi : i < 0) : V i = T i := by
    have h1 : i + (-1) ≠ 0 := by omega
    have hn : i ≠ 0 := by omega
    have h3 : i + (-1) + 1 = i := by omega
    simp [V,moved,h1,hn,h3]
  obtain ⟨j,hones,hstop⟩ := hev
  cases j with
  | zero => change V 0 = false at hstop; simp [v0] at hstop
  | succ j =>
    have hright : T 1 = true := by simpa [moved] using hr
    apply hno
    refine ⟨rfl,hc,hright,j,?_,?_⟩
    · intro i hi hj
      change T (-(i : Int)) = true
      rw [← vp _ (by omega)]
      exact hones i (by omega)
    · change T (-((2*j+2 : Nat) : Int)) = false
      rw [← vp _ (by omega)]
      have he : 2*j+2 = 2*(j+1) := by omega
      rwa [he]

private theorem fA_NoEven (T : Int → Bool)
    (hf : T 0 = true) (hno : ¬ EvenFRun T) (ha : moved (-1) true T 0 = true) :
    ¬ EvenFRun (moved (-1) false (moved (-1) true T)) := by
  intro hev
  let V := moved (-1) false (moved (-1) true T)
  change EvenFRun V at hev
  have h1 : T (-1) = true := by simpa only [leftRead] using ha
  have shift (i : Nat) : V (-(i : Int)) = T (-((i+2 : Nat) : Int)) := by
    unfold V
    rw [unchangedLeft _ _ _ (by omega),unchangedLeft _ _ _ (by omega)]
    congr 1 <;> omega
  obtain ⟨j,ho,hz⟩ := hev
  apply hno
  refine ⟨j+1,?_,?_⟩
  · intro i hi
    rcases i with _ | _ | i
    · exact hf
    · exact h1
    · have h := ho i (by omega)
      rw [shift] at h
      exact h
  · rw [shift] at hz
    have he : 2*(j+1) = 2*j+2 := by omega
    rwa [he]

private theorem safeModeStep {s t : Cfg} (hi : safeModes s) (hno : ¬ OddCSite s)
    (hs : step s = some t) : safeModes t := by
  rcases s with ⟨q,T⟩
  cases q <;> cases hb : T 0 <;>
    simp only [step,hb,instruction,Option.map_some,Option.some.injEq,Option.map_none] at hs
  case F.false => cases hs
  all_goals subst t
  all_goals constructor
  all_goals intro he
  all_goals try contradiction
  case A.true.left => exact hi.2 rfl hb
  case C.false.right => exact cA_NoEven T hb hno
  case F.true.right => exact fA_NoEven T hb (hi.1 rfl)

private theorem ticks_reachable {n : Nat} {s t : Cfg}
    (hr : Reach s) (ht : ticks n s = some t) : Reach t := by
  induction n generalizing s with
  | zero =>
    simp only [ticks,Option.some.injEq] at ht
    subst s
    exact hr
  | succ n ih =>
    cases hs : step s with
    | none => simp [ticks,hs] at ht
    | some u =>
      apply ih (.next hr hs)
      simpa only [ticks,hs,Option.bind_some] using ht

theorem literal_halt_iff_reachable_odd_c :
    (∃ s, Reach s ∧ step s = none) ↔ ∃ s, Reach s ∧ OddCSite s := by
  constructor
  · rintro ⟨s,hr,ht⟩
    apply Classical.byContradiction
    intro hn
    have hno : ∀ t, Reach t → ¬ OddCSite t := fun t hrt hc => hn ⟨t,hrt,hc⟩
    have safety (t : Cfg) (hrt : Reach t) : safeModes t := by
      induction hrt with
      | initial => simp [safeModes,blank]
      | next hprev hstep ih => exact safeModeStep ih (hno _ hprev) hstep
    have hs := safety s hr
    rcases s with ⟨q,T⟩
    cases q <;> cases hb : T 0 <;> simp [step,instruction,hb] at ht
    apply hs.1 rfl
    refine ⟨0,?_,hb⟩
    intro i hi
    omega
  · rintro ⟨⟨q,T⟩,hr,hq,h0,h1,j,ho,hz⟩
    change q = .C at hq
    subst q
    obtain ⟨t,ht,hn⟩ := cOddLiteralHalts j T h0 h1 ho hz
    exact ⟨t,ticks_reachable hr ht,hn⟩

#print axioms literal_halt_iff_reachable_odd_c

/-- Exact one-step pullback for the entire odd-C family; the right tape of
the B/E predecessor is completely unconstrained. -/
def OddCPre (s : Cfg) : Prop :=
  (s.mode = .B ∨ s.mode = .E) ∧ s.tape 0 = false ∧ s.tape (-1) = false ∧
  ∃ j : Nat, (∀ i : Nat, 1 ≤ i → i ≤ 2*j+1 →
    s.tape (-((i+1 : Nat) : Int)) = true) ∧
    s.tape (-((2*j+3 : Nat) : Int)) = false

private theorem oddShiftOne (T : Int → Bool) (i : Nat) :
    moved (-1) true T (-(i : Int)) = T (-((i+1 : Nat) : Int)) := by
  rw [unchangedLeft _ _ _ (by omega)]
  congr 1 <;> omega

private theorem oddC_afterLeft (T : Int → Bool) :
    OddCSite ⟨.C,moved (-1) true T⟩ ↔
      T (-1) = false ∧ ∃ j : Nat,
        (∀ i : Nat, 1 ≤ i → i ≤ 2*j+1 → T (-((i+1 : Nat) : Int)) = true) ∧
        T (-((2*j+3 : Nat) : Int)) = false := by
  unfold OddCSite
  simp only [true_and,leftRead]
  have hr : moved (-1) true T 1 = true := by simp [moved]
  simp only [hr,true_and,oddShiftOne]

theorem oddCExactPreimage (s : Cfg) :
    (∃ t, step s = some t ∧ OddCSite t) ↔ OddCPre s := by
  constructor
  · rintro ⟨t,hs,hc⟩
    rcases s with ⟨q,T⟩
    cases q <;> cases hb : T 0 <;>
      simp only [step,hb,instruction,Option.map_some,Option.some.injEq,Option.map_none] at hs
    case F.false => cases hs
    all_goals subst t
    all_goals try (cases hc.1; done)
    case B.false =>
      rcases (oddC_afterLeft T).mp hc with ⟨hl,j,hj,hz⟩
      exact ⟨Or.inl rfl,hb,hl,j,hj,hz⟩
    case B.true =>
      obtain ⟨_,_,_,j,hj,_⟩ := hc
      have hh := hj 1 (by omega) (by omega)
      simp [moved] at hh
    case E.false =>
      rcases (oddC_afterLeft T).mp hc with ⟨hl,j,hj,hz⟩
      exact ⟨Or.inr rfl,hb,hl,j,hj,hz⟩
  · rcases s with ⟨q,T⟩
    rintro ⟨(hq | hq),h0,h1,j,hj,hz⟩
    all_goals
      change q = _ at hq
      subst q
      try change T 0 = false at h0
      refine ⟨⟨.C,moved (-1) true T⟩,?_,(oddC_afterLeft T).mpr ⟨h1,j,hj,hz⟩⟩
      simp [step,instruction,h0]

theorem literal_halt_iff_reachable_pre :
    (∃ s, Reach s ∧ step s = none) ↔ ∃ s, Reach s ∧ OddCPre s := by
  rw [literal_halt_iff_reachable_odd_c]
  constructor
  · rintro ⟨t,hr,ht⟩
    cases hr with
    | initial => cases ht.1
    | next hprev hstep => exact ⟨_,hprev,(oddCExactPreimage _).mp ⟨t,hstep,ht⟩⟩
  · rintro ⟨s,hr,ht⟩
    obtain ⟨t,hs,hh⟩ := (oddCExactPreimage s).mpr ht
    exact ⟨t,.next hr hs,hh⟩

#print axioms oddCExactPreimage
#print axioms literal_halt_iff_reachable_pre

/-- A fixed prefix followed by an odd run of ones and a terminating zero.
No cell to the right of the head is constrained. -/
def LeftPrefixOdd (read : Nat → Bool) : List Bool → Prop
  | [] => ∃ j : Nat, (∀ i < 2*j+1, read i = true) ∧ read (2*j+1) = false
  | b::bs => read 0 = b ∧ LeftPrefixOdd (fun i => read (i+1)) bs

def readsLeft (T : Int → Bool) (i : Nat) : Bool := T (-(i : Int))

private theorem pre_headWord (q : Mode) (T : Int → Bool) :
    OddCPre ⟨q,T⟩ ↔ (q = .B ∨ q = .E) ∧ LeftPrefixOdd (readsLeft T) [false,false] := by
  unfold OddCPre
  simp only [LeftPrefixOdd,readsLeft]
  constructor
  · rintro ⟨hm,h0,h1,j,ho,hz⟩
    refine ⟨hm,h0,h1,j,?_,?_⟩
    · intro i hi
      have hh := ho (i+1) (by omega) (by omega)
      exact hh
    · have h : 2*j+1+1+1 = 2*j+3 := by omega
      rwa [h]
  · rintro ⟨hm,h0,h1,j,ho,hz⟩
    refine ⟨hm,h0,h1,j,?_,?_⟩
    · intro i hi hj
      cases i with
      | zero => omega
      | succ i => exact ho i (by omega)
    · have h : 2*j+3 = 2*j+1+1+1 := by omega
      rwa [h]

private theorem leftWord_step (T : Int → Bool) (w b : Bool) (ps : List Bool)
    (hb : T 0 = b) :
    LeftPrefixOdd (readsLeft (moved (-1) w T)) ps ↔
      LeftPrefixOdd (readsLeft T) (b::ps) := by
  have he : readsLeft (moved (-1) w T) = fun i => readsLeft T (i+1) := by
    funext i
    unfold readsLeft
    rw [unchangedLeft _ _ _ (by omega)]
    congr 1 <;> omega
  rw [LeftPrefixOdd,he]
  simp [readsLeft,hb]

private theorem reachedD {T : Int → Bool} (hr : Reach ⟨.D,T⟩) :
    ∃ U, Reach ⟨.C,U⟩ ∧ U 0 = true ∧ T = moved (-1) true U := by
  cases hr with
  | next hp hs =>
    rename_i s
    rcases s with ⟨q,U⟩
    cases q <;> cases hb : U 0 <;>
      simp [step,instruction,hb] at hs
    exact ⟨U,hp,hb,hs.symm⟩

private theorem reachedE {T : Int → Bool} (hr : Reach ⟨.E,T⟩) :
    ∃ U, Reach ⟨.D,U⟩ ∧ U 0 = true ∧ T = moved (-1) false U := by
  cases hr with
  | next hp hs =>
    rename_i s
    rcases s with ⟨q,U⟩
    cases q <;> cases hb : U 0 <;>
      simp [step,instruction,hb] at hs
    exact ⟨U,hp,hb,hs.symm⟩

private theorem reachedBZeroPair {T : Int → Bool} (hr : Reach ⟨.B,T⟩)
    (h0 : T 0 = false) (h1 : T (-1) = false) :
    ∃ U, Reach ⟨.E,U⟩ ∧ U 0 = true ∧ T = moved (-1) false U := by
  cases hr with
  | next hp hs =>
    rename_i s
    rcases s with ⟨q,U⟩
    cases q <;> cases hb : U 0 <;>
      simp [step,instruction,hb] at hs
    case A.false =>
      have he := hs
      rw [← he] at h1
      simp [moved] at h1
    case D.false =>
      have he := hs
      rw [← he] at h0
      obtain ⟨V,_,_,rfl⟩ := reachedD hp
      simp [moved] at h0
    case E.true => exact ⟨U,hp,hb,hs.symm⟩

theorem reachedOddPre_hasEarlierC {s : Cfg} (hr : Reach s) (hp : OddCPre s) :
    ∃ T, Reach ⟨.C,T⟩ ∧
      (LeftPrefixOdd (readsLeft T) [true,true,false,false] ∨
       LeftPrefixOdd (readsLeft T) [true,true,true,false,false]) := by
  rcases s with ⟨q,T⟩
  obtain ⟨hq,hword⟩ := (pre_headWord q T).mp hp
  rcases hq with rfl | rfl
  · obtain ⟨E0,hE,he,rfl⟩ := reachedBZeroPair hr hp.2.1 hp.2.2.1
    have eWord := (leftWord_step E0 false true [false,false] he).mp hword
    obtain ⟨D0,hD,hd,rfl⟩ := reachedE hE
    have dWord := (leftWord_step D0 false true [true,false,false] hd).mp eWord
    obtain ⟨C0,hC,hc,rfl⟩ := reachedD hD
    exact ⟨C0,hC,Or.inr ((leftWord_step C0 true true [true,true,false,false] hc).mp dWord)⟩
  · obtain ⟨D0,hD,hd,rfl⟩ := reachedE hr
    have dWord := (leftWord_step D0 false true [false,false] hd).mp hword
    obtain ⟨C0,hC,hc,rfl⟩ := reachedD hD
    exact ⟨C0,hC,Or.inl ((leftWord_step C0 true true [true,false,false] hc).mp dWord)⟩

#print axioms reachedOddPre_hasEarlierC

private theorem followLeftWord {q r : Mode} {b w : Bool} {T : Int → Bool} {ps : List Bool}
    (hi : instruction q b = some (w,-1,r)) (hr : Reach ⟨q,T⟩)
    (hw : LeftPrefixOdd (readsLeft T) (b::ps)) :
    ∃ U, Reach ⟨r,U⟩ ∧ LeftPrefixOdd (readsLeft U) ps := by
  have hb : T 0 = b := hw.1
  let U := moved (-1) w T
  have hs : step ⟨q,T⟩ = some ⟨r,U⟩ := by simp [step,hb,hi,U]
  exact ⟨U,.next hr hs,(leftWord_step T w b ps hb).mpr hw⟩

theorem literal_halt_iff_reachable_c_pair :
    (∃ s, Reach s ∧ step s = none) ↔
      ∃ T, Reach ⟨.C,T⟩ ∧
        (LeftPrefixOdd (readsLeft T) [true,true,false,false] ∨
         LeftPrefixOdd (readsLeft T) [true,true,true,false,false]) := by
  rw [literal_halt_iff_reachable_pre]
  constructor
  · rintro ⟨s,hr,hp⟩
    exact reachedOddPre_hasEarlierC hr hp
  · rintro ⟨T,hr,hw | hw⟩
    · obtain ⟨U,hu,h⟩ := followLeftWord (q:=.C) (r:=.D) (w:=true) rfl hr hw
      obtain ⟨V,hv,h'⟩ := followLeftWord (q:=.D) (r:=.E) (w:=false) rfl hu h
      exact ⟨⟨.E,V⟩,hv,(pre_headWord .E V).mpr ⟨Or.inr rfl,h'⟩⟩
    · obtain ⟨U,hu,h⟩ := followLeftWord (q:=.C) (r:=.D) (w:=true) rfl hr hw
      obtain ⟨V,hv,h'⟩ := followLeftWord (q:=.D) (r:=.E) (w:=false) rfl hu h
      obtain ⟨W,hw',h''⟩ := followLeftWord (q:=.E) (r:=.B) (w:=false) rfl hv h'
      exact ⟨⟨.B,W⟩,hw',(pre_headWord .B W).mpr ⟨Or.inl rfl,h''⟩⟩

#print axioms literal_halt_iff_reachable_c_pair


/- Sparse literal replay and an obstruction to independent left/right
   languages, even when indexed by a short exact head neighborhood. -/
def exactCfg (p : ExactPat) : Cfg := ⟨p.mode,fun i => decide (i ∈ p.ones)⟩

def exactForward (p : ExactPat) : Option ExactPat :=
  (instruction p.mode (decide (0 ∈ p.ones))).map fun (w,d,q) =>
    ⟨q,(if w then [-d] else []) ++
      (p.ones.filterMap fun i => if i = 0 then none else some (i-d))⟩

private theorem forwardListMem (p : ExactPat) (d i : Int) :
    i ∈ (p.ones.filterMap fun x => if x = 0 then none else some (x-d)) ↔
      i+d ≠ 0 ∧ i+d ∈ p.ones := by
  constructor
  · intro hm
    obtain ⟨x,hx,h⟩ := List.mem_filterMap.mp hm
    by_cases hz : x = 0
    · simp [hz] at h
    · simp only [hz,ite_false,Option.some.injEq] at h
      have hh : x = i+d := by omega
      exact ⟨hh ▸ hz,hh ▸ hx⟩
  · rintro ⟨hi,hp⟩
    refine List.mem_filterMap.mpr ⟨i+d,hp,?_⟩
    have hh : i+d-d=i := by omega
    simp [hi,hh]

theorem exactForward_correct (p : ExactPat) :
    (exactForward p).map exactCfg = step (exactCfg p) := by
  generalize he : instruction p.mode (decide (0 ∈ p.ones)) = e
  cases e with
  | none => simp [exactForward,step,exactCfg,he]
  | some e =>
    obtain ⟨w,d,q⟩ := e
    simp only [exactForward,step,exactCfg,he,Option.map_some,Option.some.injEq,
      Cfg.mk.injEq, true_and]
    funext i
    by_cases hi : i+d = 0
    · have h : i = -d := by omega
      have hn : i ∈ [-d] := by simp [h]
      cases w <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, List.nil_append, List.mem_append,
          forwardListMem, moved, hi, hn] <;> simp [hi]
    · have h : i ≠ -d := by omega
      have hn : i ∉ [-d] := by simpa only [List.mem_singleton] using h
      cases w <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, List.nil_append, List.mem_append,
          forwardListMem, moved, hi, hn] <;> simp [hi]

def exactTicks : Nat → ExactPat → Option ExactPat
  | 0, p => some p
  | n+1, p => (exactForward p).bind (exactTicks n)

theorem exactTicks_correct (n : Nat) (p : ExactPat) :
    (exactTicks n p).map exactCfg = ticks n (exactCfg p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have h := exactForward_correct p
    cases he : exactForward p with
    | none => simpa [exactTicks,ticks,he] using congrArg (fun x => x.bind (ticks n)) h
    | some q =>
      simp only [he,Option.map_some] at h
      simp [exactTicks,ticks,he,← h,ih]

theorem exactReplayReach {n : Nat} {p : ExactPat}
    (h : exactTicks n ⟨.A,[]⟩ = some p) : Reach (exactCfg p) := by
  apply ticks_reachable (n:=n) Reach.initial
  have hc := exactTicks_correct n ⟨.A,[]⟩
  have hb : exactCfg ⟨.A,[]⟩ = blank := by simp [exactCfg,blank]
  simpa [h,hb] using hc.symm

theorem exactReplayHalt {n : Nat} {p t : ExactPat}
    (ht : exactTicks n p = some t) (hn : exactForward t = none) :
    HaltsAt n (exactCfg p) := by
  refine ⟨exactCfg t, ?_, ?_⟩
  · simpa [ht] using (exactTicks_correct n p).symm
  · simpa [hn] using (exactForward_correct t).symm

def splice (s t : Cfg) : Cfg :=
  ⟨s.mode, fun i => if i < 0 then s.tape i else t.tape i⟩

def SharesWindow (r : Nat) (s t : Cfg) : Prop :=
  s.mode = t.mode ∧ ∀ i : Int, -(r : Int) ≤ i → i < (r : Int) → s.tape i = t.tape i

def noHaltAt (P : Cfg → Prop) : Prop :=
  ∀ s, P s → step s ≠ none

def forwardClosed (P : Cfg → Prop) : Prop :=
  ∀ s t, P s → step s = some t → P t

private theorem closedUnderTicks {P : Cfg → Prop} (hc : forwardClosed P)
    {n : Nat} {s t : Cfg} (hp : P s) (ht : ticks n s = some t) : P t := by
  induction n generalizing s with
  | zero =>
    simp [ticks] at ht
    exact ht ▸ hp
  | succ n ih =>
    cases hs : step s with
    | none => simp [ticks,hs] at ht
    | some v => exact ih (hc s v hp hs) (by simpa [ticks,hs] using ht)

theorem safeInvariant_noHaltsAt {P : Cfg → Prop} (hc : forwardClosed P)
    (hs : noHaltAt P) {s : Cfg} (hp : P s) {n : Nat} (ht : HaltsAt n s) : False := by
  obtain ⟨t,htt,hn⟩ := ht
  exact hs t (closedUnderTicks hc hp htt) hn

def exactSplice (p q : ExactPat) : ExactPat :=
  ⟨p.mode,p.ones.filter (fun i => decide (i < 0)) ++
    q.ones.filter (fun i => decide (0 ≤ i))⟩

theorem exactSplice_correct (p q : ExactPat) :
    exactCfg (exactSplice p q) = splice (exactCfg p) (exactCfg q) := by
  simp only [exactCfg,exactSplice,splice,Cfg.mk.injEq,true_and]
  funext i
  by_cases hi : i < 0
  · have hh : ¬ 0 ≤ i := by omega
    simp [hi,hh]
  · have hh : 0 ≤ i := by omega
    simp [hi,hh]

def spliceAt20 : ExactPat := ⟨.A,[-1,-3,1,2]⟩
def spliceAt78 : ExactPat := ⟨.A,[1,-1,3,4,6,7,8,9]⟩
def spliceStart : ExactPat := exactSplice spliceAt20 spliceAt78
def spliceEnd : ExactPat := ⟨.F,[2,5,6,8,9,11,12,13,14,16,17,18,19]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem splice_origins_and_halt :
    Reach (exactCfg spliceAt20) ∧ Reach (exactCfg spliceAt78) ∧
    SharesWindow 2 (exactCfg spliceAt20) (exactCfg spliceAt78) ∧
    HaltsAt 108 (splice (exactCfg spliceAt20) (exactCfg spliceAt78)) := by
  refine ⟨exactReplayReach (n:=20) (by decide +kernel),
    exactReplayReach (n:=78) (by decide +kernel), ?_, ?_⟩
  · refine ⟨rfl,?_⟩
    intro i hlo hhi
    have hh : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 := by omega
    rcases hh with rfl | rfl | rfl | rfl <;> decide
  · rw [← exactSplice_correct]
    exact exactReplayHalt (t:=spliceEnd) (by decide +kernel) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exactSpliceCertificate : exactCertOK (exactBall 35 spliceStart) = true := by
  decide +kernel

/-- This spliced example is not an authentic halt: the unbounded escape cut
and a finite exact predecessor certificate prove non-reachability. -/
theorem spliced_tape_is_unreachable :
    ¬ Reach (splice (exactCfg spliceAt20) (exactCfg spliceAt78)) := by
  rw [← exactSplice_correct]
  intro hr
  apply exactCertificateSound _ exactSpliceCertificate hr _ (targetInExactBall 35 spliceStart)
  exact ⟨rfl, fun _ => rfl⟩

/-- No safe forward invariant containing blank can allow independent
recombination of its two halves after conditioning only on mode and the
window [-2,1]. This statement covers arbitrary half languages, not merely
regular ones. It does not exclude richer coupled invariants. -/
theorem no_safe_two_cell_splice_invariant
    (P : Cfg → Prop)
    (hb : P blank) (hc : forwardClosed P) (hs : noHaltAt P)
    (hj : ∀ s t, P s → P t → SharesWindow 2 s t → P (splice s t)) : False := by
  have inv : ∀ s, Reach s → P s := by
    intro s hr
    induction hr with
    | initial => exact hb
    | next _ ht ih => exact hc _ _ ih ht
  obtain ⟨hp,hq,hw,hh⟩ := splice_origins_and_halt
  exact safeInvariant_noHaltsAt hc hs (hj _ _ (inv _ hp) (inv _ hq) hw) hh

#print axioms splice_origins_and_halt
#print axioms spliced_tape_is_unreachable
#print axioms no_safe_two_cell_splice_invariant
end BB6.H452.Backward
