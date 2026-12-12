import H452DirectionalStar

namespace BB6.H452.MaximalSweep
open BB6.H452.Backward
open BB6.H452.GatePreimage
open BB6.H452.DirectionalStar
open BB6.H452.GateCalendar (ticksAdd)

/-- true means right, false means left. -/
def direction (d : Bool) : Int := if d then 1 else -1

structure Scan where
  mode : Mode
  input : List Bool
  output : List Bool
  rest : List Bool

def scan (d : Bool) (q : Mode) : List Bool → Scan
  | [] => ⟨q,[],[],[]⟩
  | b::bs =>
    match instruction q b with
    | some (w,a,t) =>
      if a=direction d then
        let z := scan d t bs
        ⟨z.mode,b::z.input,w::z.output,z.rest⟩
      else ⟨q,[],[],b::bs⟩
    | none => ⟨q,[],[],b::bs⟩

theorem certified (d : Bool) (q : Mode) (s : List Bool) :
    let a := scan d q s
    s=a.input++a.rest ∧ Burst (direction d) q a.input a.output a.mode := by
  induction s generalizing q with
  | nil => exact ⟨rfl,Burst.none _⟩
  | cons b s ih =>
    cases E : instruction q b with
    | none => simp [scan,E]; exact Burst.none _
    | some u =>
      obtain ⟨w,a,t⟩ := u
      by_cases D : a=direction d
      · subst a
        simp only [scan,E]
        obtain ⟨H,B⟩ := ih t
        exact ⟨congrArg (List.cons b) H,Burst.more E B⟩
      · simp [scan,E,D]; exact Burst.none _

theorem parked (d : Bool) (q : Mode) (s : List Bool)
    (R : (scan d q s).rest≠[]) :
    ∀ w t, instruction (scan d q s).mode (read0 (scan d q s).rest 0) ≠
      some (w,direction d,t) := by
  induction s generalizing q with
  | nil => exact False.elim (R rfl)
  | cons b s ih =>
    cases E : instruction q b with
    | none => simp [scan,E,read0]
    | some u =>
      obtain ⟨w,a,t⟩ := u
      by_cases D : a=direction d
      · subst a
        simp only [scan,E] at R ⊢
        exact ih t R
      · intro w' t' H
        simp only [scan,E,D,ite_false,read0] at H
        exact D (congrArg (fun z : Bool × Int × Mode => z.2.1) (Option.some.inj H))

def pad : List Bool := [false,false,false]

theorem zerosStop (d : Bool) (q : Mode) :
    (scan d q pad).rest≠[] := by
  cases d <;> cases q <;> decide

/-- Neither direction can consume three consecutive exterior
blanks once the end of the actual finite tape has been passed. -/
theorem finiteRest (d : Bool) (q : Mode) (s : List Bool) :
    (scan d q (s++pad)).rest≠[] := by
  induction s generalizing q with
  | nil => exact zerosStop d q
  | cons b s ih =>
    cases E : instruction q b with
    | none => simp [scan,E]
    | some u =>
      obtain ⟨w,a,t⟩ := u
      by_cases D : a=direction d
      · simpa only [scan,List.cons_append,E,D,if_pos] using ih t
      · simp [scan,E,D]

private theorem padRead (s : List Bool) (i : Nat) :
    read0 (s++pad) i=read0 s i := by
  induction s generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i => cases i <;> rfl
  | cons b s ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem leftPad (q : Mode) (x : Word) :
    literal q (leftEntry (x.head::(x.left++pad)) x.right)=literal q x := by
  change literal q ⟨x.head,x.left++pad,x.right⟩=literal q x
  apply congrArg (Cfg.mk q)
  funext i
  cases i with
  | ofNat i => cases i <;> rfl
  | negSucc i => exact padRead x.left i

private theorem rightPad (q : Mode) (x : Word) :
    literal q (rightEntry (x.head::(x.right++pad)) x.left)=literal q x := by
  change literal q ⟨x.head,x.left,x.right++pad⟩=literal q x
  apply congrArg (Cfg.mk q)
  funext i
  cases i with
  | negSucc i => rfl
  | ofNat i =>
    cases i with
    | zero => rfl
    | succ i => exact padRead x.right i

def sweep (d : Bool) (q : Mode) (x : Word) : Scan :=
  scan d q (x.head::((if d then x.right else x.left)++pad))

def finish (d : Bool) (q : Mode) (x : Word) : Word :=
  let z := sweep d q x
  if d then rightEntry z.rest (z.output.reverse++x.left)
  else leftEntry z.rest (z.output.reverse++x.right)

theorem exactSweep (d : Bool) (q : Mode) (x : Word) :
    ticks (sweep d q x).input.length (literal q x)=
       some (literal (sweep d q x).mode (finish d q x)) := by
  cases d
  · obtain ⟨E,B⟩ := certified false q (x.head::(x.left++pad))
    have R := leftBurst B (sweep false q x).rest x.right
    change x.head::(x.left++pad)=((sweep false q x).input++(sweep false q x).rest) at E
    change ticks (sweep false q x).input.length
      (literal q (leftEntry ((sweep false q x).input++(sweep false q x).rest) x.right)) =
      some (literal (sweep false q x).mode (finish false q x)) at R
    rw [←E,leftPad] at R
    exact R
  · obtain ⟨E,B⟩ := certified true q (x.head::(x.right++pad))
    have R := rightBurst B (sweep true q x).rest x.left
    change x.head::(x.right++pad)=((sweep true q x).input++(sweep true q x).rest) at E
    change ticks (sweep true q x).input.length
      (literal q (rightEntry ((sweep true q x).input++(sweep true q x).rest) x.left)) =
      some (literal (sweep true q x).mode (finish true q x)) at R
    rw [←E,rightPad] at R
    exact R

theorem sweepParked (d : Bool) (q : Mode) (x : Word) :
    ∀ w t, instruction (sweep d q x).mode (finish d q x).head ≠
        some (w,direction d,t) := by
  have H := finiteRest d q (x.head::(if d then x.right else x.left))
  have J := parked d q (x.head::((if d then x.right else x.left)++pad)) H
  cases d <;> exact J

theorem sweepPositive {d : Bool} {q : Mode} {x : Word}
    (H : ∃ w t, instruction q x.head=some (w,direction d,t)) :
      0<(sweep d q x).input.length := by
  obtain ⟨w,t,E⟩ := H
  simp [sweep,scan,E]

private theorem choose {q : Mode} {b : Bool} (H : instruction q b≠none) :
    ∃ (d w : Bool) (t : Mode), instruction q b=some (w,direction d,t) := by
  cases q <;> cases b <;> simp_all [instruction,direction] <;> decide

theorem alternatesOrStops (d : Bool) (q : Mode) (x : Word) :
    instruction (sweep d q x).mode (finish d q x).head=none ∨
      ∃ w next, instruction (sweep d q x).mode (finish d q x).head=
          some (w,direction (!d),next) := by
  by_cases Z : instruction (sweep d q x).mode (finish d q x).head=none
  · exact Or.inl Z
  · obtain ⟨e,w,t,E⟩ := choose Z
    have H : e≠d := by
      intro Eq
      subst e
      exact sweepParked d q x w t E
    have K : e= !d := by cases e <;> cases d <;> simp_all
    rw [K] at E
    exact Or.inr ⟨w,t,E⟩

theorem zerosLeftCharge (q : Mode) : (scan false q pad).input.length≤1 := by
  cases q <;> decide

theorem zerosRightCharge (q : Mode) : (scan true q pad).input.length≤2 := by
  cases q <;> decide

theorem scanCharge (d : Bool) (q : Mode) (s : List Bool) :
    (scan d q (s++pad)).input.length≤s.length+(if d then 2 else 1) := by
  induction s generalizing q with
  | nil => cases d <;> first | exact zerosLeftCharge q | exact zerosRightCharge q
  | cons b s ih =>
    cases E : instruction q b with
    | none => simp [scan,E]
    | some u =>
      obtain ⟨w,a,t⟩ := u
      by_cases D : a=direction d
      · have R := ih t
        simp only [List.cons_append,scan,E,D,ite_true,List.length_cons]
        omega
      · simp [scan,E,D]

structure Certificate (P : Mode → Word → Prop) where
  seed : P .A ⟨false,[],[]⟩
  excludesStop : ∀ q x, P q x → instruction q x.head≠none
  returns : ∀ d q x, P q x →
    (∃ w t, instruction q x.head=some (w,direction d,t)) →
    P (sweep d q x).mode (finish d q x)

/-- A family need only close on completed directional passes.
It need not contain the intermediate tapes inside either pass. -/
theorem nonhaltOfSweepCertificate {P : Mode → Word → Prop} (c : Certificate P)
    (n : Nat) : ∃ t, ticks n blank=some t := by
  have main (k : Nat) (q : Mode) (x : Word) (V : P q x) :
      ∃ t, ticks k (literal q x)=some t := by
    induction k using Nat.strongRecOn generalizing q x with
    | ind k ih =>
      obtain ⟨d,w,t,H⟩ := choose (c.excludesStop q x V)
      let s := sweep d q x
      have N : 0<s.input.length := sweepPositive ⟨w,t,H⟩
      have E := exactSweep d q x
      by_cases short : k<s.input.length
      · rw [show (sweep d q x).input.length=k+(s.input.length-k) by change s.input.length=_; omega,
          ticksAdd] at E
        cases X : ticks k (literal q x) with
        | none => simp [X] at E
        | some u => exact ⟨u,rfl⟩
      · have R := c.returns d q x V ⟨w,t,H⟩
        obtain ⟨y,Y⟩ := ih (k-s.input.length) (by omega) s.mode (finish d q x) R
        refine ⟨y,?_⟩
        rw [show k=(sweep d q x).input.length+(k-s.input.length) by change k=s.input.length+_; omega,
          ticksAdd,E,Option.bind_some]
        exact Y
  have E : literal .A ⟨false,[],[]⟩=blank := by
    apply congrArg (Cfg.mk .A)
    funext i
    cases i with
    | ofNat i => cases i <;> rfl
    | negSucc i => rfl
  rw [←E]
  exact main n .A ⟨false,[],[]⟩ c.seed

#print axioms exactSweep
#print axioms sweepParked
#print axioms alternatesOrStops
#print axioms scanCharge
#print axioms nonhaltOfSweepCertificate
end BB6.H452.MaximalSweep
