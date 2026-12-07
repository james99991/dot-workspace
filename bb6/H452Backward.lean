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
    refine ⟨_, ?_, rfl, ?_⟩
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
  have hg (p : Pat) (hp : p ∈ S) :=
    Bool.and_eq_true.mp (List.all_eq_true.mp hc p hp)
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
end BB6.H452.Backward
