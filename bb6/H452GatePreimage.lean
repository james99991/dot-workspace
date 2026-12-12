import H452Backward

/- Exact literal transduction on head-relative tape words. No bounds
   on left, right, head window or automaton state set. -/
namespace BB6.H452.GatePreimage
open BB6.H452.Backward (Mode Cfg moved instruction Reach blank OddCPre literal_halt_iff_reachable_pre)

inductive Sym where
  | bit (b : Bool)
  | mark

structure Word where
  head : Bool
  left : List Bool
  right : List Bool

def read0 : List Bool → Nat → Bool
  | [],_ => false
  | b::_,0 => b
  | _::s,n+1 => read0 s n

def tail0 : List Bool → List Bool
  | [] => []
  | _::xs => xs

def rightMove (w : Bool) (x : Word) : Word :=
  ⟨read0 x.right 0,w::x.left,tail0 x.right⟩
def leftMove (w : Bool) (x : Word) : Word :=
  ⟨read0 x.left 0,tail0 x.left,w::x.right⟩

def cells (x : Word) : Int → Bool
  | .ofNat 0 => x.head
  | .ofNat (n+1) => read0 x.right n
  | .negSucc n => read0 x.left n

def literal (q : Mode) (x : Word) : Cfg := ⟨q,cells x⟩

private theorem readTail0 (s : List Bool) (i : Nat) :
    read0 (tail0 s) i=read0 s (i+1) := by cases s <;> rfl

theorem cellsRight (w : Bool) (x : Word) :
    cells (rightMove w x)=moved 1 w (cells x) := by
  funext i
  cases i with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      exact readTail0 _ _
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      have E : Int.negSucc (n+1)+1=Int.negSucc n := by omega
      simp only [moved,E,show Int.negSucc n≠0 by omega,ite_false]
      rfl

theorem cellsLeft (w : Bool) (x : Word) :
    cells (leftMove w x)=moved (-1) w (cells x) := by
  funext i
  cases i with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        have E : ((n+1+1 : Nat):Int)+(-1)=((n+1 : Nat):Int) := by omega
        change read0 x.right n =
          (if ((n+1+1 : Nat):Int)+(-1)=0 then w else cells x (((n+1+1 : Nat):Int)+(-1)))
        rw [E,ite_eq_right (by omega : ((n+1 : Nat):Int)≠0)]
        rfl
  | negSucc n =>
    have E : Int.negSucc n+(-1)=Int.negSucc (n+1) := by omega
    simp only [moved,E,show Int.negSucc (n+1)≠0 by omega,ite_false]
    exact readTail0 _ _

structure Reader (S : Type) where
  seed : S
  tick : S → Sym → S
  final : S → Bool

def encode (x : Word) : List Sym :=
  x.right.reverse.map Sym.bit ++ .mark :: .bit x.head :: x.left.map Sym.bit

def accepts (d : Reader S) (x : Word) : Bool :=
  d.final ((encode x).foldl d.tick d.seed)

inductive Work (S : Type)
  | before (s : S) (last : Option Bool)
  | expected (s : S)
  | needLeft (s : S)
  | copy (s : S)
  | reject

def liftTick (d : Reader S) (incoming w : Bool) (right : Bool) :
    Work S → Sym → Work S
  | .before s last,.bit b =>
    if right then .before (last.elim s (fun a => d.tick s (.bit a))) (some b)
    else .before (d.tick s (.bit b)) none
  | .before s last,.mark =>
    if right then .expected (d.tick (d.tick (d.tick s .mark) (.bit (last.getD false))) (.bit w))
    else .expected (d.tick (d.tick s (.bit w)) .mark)
  | .expected s,.bit b =>
    if b=incoming then (if right then .copy s else .needLeft s) else .reject
  | .needLeft s,.bit b => .copy (d.tick s (.bit b))
  | .copy s,.bit b => .copy (d.tick s (.bit b))
  | _,_ => .reject

def preReader (d : Reader S) (incoming w : Bool) (right : Bool) : Reader (Work S) :=
  ⟨.before d.seed none,liftTick d incoming w right,fun
      | .copy s => d.final s
      | .needLeft s => d.final (d.tick s (.bit false))
      | _ => false⟩

private theorem afterCopy (d : Reader S) (incoming w right : Bool) (L : List Bool) (s : S) :
    (L.map Sym.bit).foldl (liftTick d incoming w right) (.copy s) =
      .copy ((L.map Sym.bit).foldl d.tick s) := by
  induction L generalizing s with
  | nil => rfl
  | cons b L ih => exact ih _

private theorem consumeRight (d : Reader S) (incoming w : Bool) (R : List Bool) (s : S) :
    (R.reverse.map Sym.bit).foldl (liftTick d incoming w true) (.before s none) =
      .before (((tail0 R).reverse.map Sym.bit).foldl d.tick s) (R.head?) := by
  induction R with
  | nil => rfl
  | cons b R ih =>
    rw [List.reverse_cons,List.map_append,List.foldl_append,ih]
    cases R with
    | nil => rfl
    | cons v R =>
      simp [tail0,liftTick,List.foldl_append]

private theorem consumeLeft (d : Reader S) (incoming w : Bool) (xs : List Bool) (s : S) :
    (xs.map Sym.bit).foldl (liftTick d incoming w false) (.before s none) =
      .before ((xs.map Sym.bit).foldl d.tick s) none := by
  induction xs generalizing s with
  | nil => rfl
  | cons b xs ih => exact ih _

private theorem headDefault (xs : List Bool) : xs.head?.getD false=read0 xs 0 := by
  cases xs <;> rfl

private theorem staysRejected (d : Reader S) (incoming w right : Bool) (xs : List Sym) :
    xs.foldl (liftTick d incoming w right) .reject=.reject := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> exact ih

theorem preRightExact (d : Reader S) (incoming w : Bool) (x : Word) :
    accepts (preReader d incoming w true) x =
      (decide (x.head=incoming) && accepts d (rightMove w x)) := by
  unfold accepts encode preReader
  rw [List.foldl_append,consumeRight]
  by_cases C : x.head=incoming
  · simp [liftTick,C,headDefault,afterCopy,rightMove,List.foldl_append]
  · simp [liftTick,C,staysRejected]

theorem preLeftExact (d : Reader S) (incoming w : Bool) (x : Word) :
    accepts (preReader d incoming w false) x =
      (decide (x.head=incoming) && accepts d (leftMove w x)) := by
  unfold accepts encode preReader
  rw [List.foldl_append,consumeLeft]
  by_cases C : x.head=incoming
  · cases x with
    | mk x L R =>
      change x=incoming at C
      subst x
      cases L <;> simp [liftTick,afterCopy,leftMove,List.reverse_cons,List.map_append,List.foldl_append,read0,tail0]
  · simp [liftTick,C,staysRejected]

theorem preRightLiteral (d : Reader S) (x : Word) (q t : Mode) (r w : Bool)
    (instr : instruction q r=some (w,1,t)) :
    accepts (preReader d r w true) x=true ↔
      x.head=r ∧ BB6.H452.Backward.step (literal q x)=some (literal t (rightMove w x)) ∧
        accepts d (rightMove w x)=true := by
  rw [preRightExact,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hr,ha⟩
    refine ⟨hr,?_,ha⟩
    change (instruction q x.head).map _=some _
    rw [hr,instr]
    simp [literal,cellsRight]
  · rintro ⟨a,_,b⟩; exact ⟨a,b⟩

theorem preLeftLiteral (d : Reader S) (x : Word) (q t : Mode) (r w : Bool)
    (instr : instruction q r=some (w,-1,t)) :
    accepts (preReader d r w false) x=true ↔
      x.head=r ∧ BB6.H452.Backward.step (literal q x)=some (literal t (leftMove w x)) ∧
        accepts d (leftMove w x)=true := by
  rw [preLeftExact,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hr,ha⟩
    refine ⟨hr,?_,ha⟩
    change (instruction q x.head).map _=some _
    rw [hr,instr]
    simp [literal,cellsLeft]
  · rintro ⟨a,_,b⟩; exact ⟨a,b⟩

private theorem instructionDirection {q t : Mode} {b w : Bool} {d : Int}
    (h : instruction q b=some (w,d,t)) : d=1 ∨ d=(-1) := by
  cases q <;> cases b <;> simp [instruction] at h <;> omega

/-- A relation on two reader state sets is a finite language inclusion
certificate when it contains their joint start, is closed under the
same symbol, and proves acceptance implication at each related pair. -/
theorem readerInclusion {S T : Type} (D : Reader S) (E : Reader T)
    (rel : S → T → Prop) (root : rel D.seed E.seed)
    (follow : ∀ s t, rel s t → ∀ a, rel (D.tick s a) (E.tick t a))
    (safe : ∀ s t, rel s t → D.final s=true → E.final t=true) (x : Word)
    (h : accepts D x=true) : accepts E x=true := by
  have H (w : List Sym) (s : S) (t : T) (hr : rel s t) :
      rel (w.foldl D.tick s) (w.foldl E.tick t) := by
    induction w generalizing s t with
    | nil => exact hr
    | cons a w ih => exact ih _ _ (follow _ _ hr a)
  exact safe _ _ (H (encode x) _ _ root) h

/-- Sufficient backward certificate. The optional smaller domain
must be proved to include all authentic reachable tape words. No
such closed family is asserted by this interface. -/
structure BackwardCertificate {S : Type} (bad : Mode → Reader S)
    (allowed : Mode → Word → Prop) : Prop where
  blankReject : accepts (bad .A) ⟨false,[],[]⟩=false
  guardSound : ∀ q x, Reach (literal q x) → allowed q x
  coversGate : ∀ q x, OddCPre (literal q x) → accepts (bad q) x=true
  backward : ∀ q t x b w right,
    instruction q b=some (w,(if right then 1 else -1),t) →
    allowed q x → accepts (preReader (bad t) b w right) x=true →
    accepts (bad q) x=true

theorem certificateRejectsReach {S : Type} {bad : Mode → Reader S}
    {allowed : Mode → Word → Prop} (G : BackwardCertificate bad allowed)
    {s : Cfg} (h : Reach s) :
    ∃ q x, s=literal q x ∧ accepts (bad q) x=false := by
  induction h with
  | initial =>
    have E : literal .A ⟨false,[],[]⟩=blank := by
      unfold literal blank
      congr 1
      funext i
      cases i with
      | ofNat n => cases n <;> rfl
      | negSucc n => rfl
    exact ⟨.A,⟨false,[],[]⟩,E.symm,G.blankReject⟩
  | @next s t hs ht ih =>
    obtain ⟨q,x,rfl,notHere⟩ := ih
    have H := G.guardSound q x hs
    cases act : instruction q x.head with
    | none =>
      change (instruction q x.head).map _=some t at ht
      rw [act] at ht
      cases ht
    | some a =>
      obtain ⟨w,d,q'⟩ := a
      change (instruction q x.head).map _=some t at ht
      rw [act] at ht
      rcases instructionDirection act with rfl|rfl
      · change some ⟨q',moved 1 w (cells x)⟩=some t at ht
        rw [←cellsRight] at ht
        have E : t=literal q' (rightMove w x) := (Option.some.inj ht).symm
        refine ⟨q',rightMove w x,E,?_⟩
        cases b : accepts (bad q') (rightMove w x)
        · rfl
        · have C : accepts (preReader (bad q') x.head w true) x=true := by
            rw [preRightExact,b]; simp
          have F := G.backward q q' x x.head w true act H C
          rw [notHere] at F
          cases F
      · change some ⟨q',moved (-1) w (cells x)⟩=some t at ht
        rw [←cellsLeft] at ht
        have E : t=literal q' (leftMove w x) := (Option.some.inj ht).symm
        refine ⟨q',leftMove w x,E,?_⟩
        cases b : accepts (bad q') (leftMove w x)
        · rfl
        · have C : accepts (preReader (bad q') x.head w false) x=true := by
            rw [preLeftExact,b]; simp
          have F := G.backward q q' x x.head w false act H C
          rw [notHere] at F
          cases F

theorem nonhaltOfBackwardCertificate {S : Type} {bad : Mode → Reader S}
    {allowed : Mode → Word → Prop} (G : BackwardCertificate bad allowed) :
    ¬ ∃ s, Reach s ∧ BB6.H452.Backward.step s=none := by
  intro halt
  obtain ⟨s,h,gate⟩ := literal_halt_iff_reachable_pre.mp halt
  obtain ⟨q,x,rfl,negative⟩ := certificateRejectsReach G h
  have positive := G.coversGate q x gate
  rw [negative] at positive
  cases positive

#print axioms nonhaltOfBackwardCertificate
#print axioms preRightLiteral
#print axioms preLeftLiteral
end BB6.H452.GatePreimage
