import F368RawFourTrigger

namespace BB6.F368.TwoSweep
open BB6.F368.RawFour (State action)

abbrev Side := Nat → Bool

def push (b : Bool) (s : Side) : Side
  | 0 => b
  | n+1 => s n

def pop (s : Side) : Side := fun n => s (n+1)
def pre (bits : List Bool) (s : Side) : Side := bits.foldr push s

structure Zip where
  q : State
  bit : Bool
  l : Side
  r : Side

def tick (c : Zip) : Option Zip :=
  (action c.q c.bit).map fun (q,w,d) =>
    if d=1 then ⟨q,c.r 0,push w c.l,pop c.r⟩
    else ⟨q,c.l 0,pop c.l,push w c.r⟩

def zrun : Nat → Zip → Option Zip
  | 0,c => some c
  | n+1,c => (tick c).bind (zrun n)

theorem zrunAdd (m n : Nat) (c : Zip) :
    zrun (m+n) c=(zrun m c).bind (zrun n) := by
  induction m generalizing c with
  | zero => simp [zrun]
  | succ m ih =>
    rw [Nat.succ_add,zrun,zrun]
    cases h : tick c with
    | none => rfl
    | some a => exact ih a

def readRaw (c : BB6.F368.RawFour.Cfg) : Zip :=
  ⟨c.q,c.tape c.head,
    fun n => c.tape (c.head-(n:Int)-1),
    fun n => c.tape (c.head+(n:Int)+1)⟩

private theorem rightRefines (q : State) (w : Bool) (c : BB6.F368.RawFour.Cfg) :
    readRaw ⟨q,c.head+1,BB6.F368.RawFour.write c.tape c.head w⟩ =
      ⟨q,(readRaw c).r 0,push w (readRaw c).l,pop (readRaw c).r⟩ := by
  unfold readRaw
  rw [Zip.mk.injEq]
  refine ⟨rfl,?_,?_,?_⟩
  · simp [BB6.F368.RawFour.write,show c.head+1≠c.head by omega]
  · funext n
    cases n with
    | zero => simp [BB6.F368.RawFour.write,push]
    | succ n =>
      have h : c.head+1-((n+1:Nat):Int)-1=c.head-(n:Int)-1 := by omega
      simp only [h,push,BB6.F368.RawFour.write,ite_eq_right (by omega : c.head-(n:Int)-1≠c.head)]
  · funext n
    have h : c.head+1+(n:Int)+1=c.head+((n+1:Nat):Int)+1 := by omega
    simp only [h,pop,BB6.F368.RawFour.write,ite_eq_right (by omega : c.head+((n+1:Nat):Int)+1≠c.head)]

private theorem leftRefines (q : State) (w : Bool) (c : BB6.F368.RawFour.Cfg) :
    readRaw ⟨q,c.head+(-1),BB6.F368.RawFour.write c.tape c.head w⟩ =
      ⟨q,(readRaw c).l 0,pop (readRaw c).l,push w (readRaw c).r⟩ := by
  unfold readRaw
  rw [Zip.mk.injEq]
  refine ⟨rfl,?_,?_,?_⟩
  · simp [BB6.F368.RawFour.write,Int.sub_eq_add_neg,show c.head+(-1)≠c.head by omega]
  · funext n
    have h : c.head+(-1)-(n:Int)-1=c.head-((n+1:Nat):Int)-1 := by omega
    simp only [h,pop,BB6.F368.RawFour.write,ite_eq_right (by omega : c.head-((n+1:Nat):Int)-1≠c.head)]
  · funext n
    cases n with
    | zero => simp [BB6.F368.RawFour.write,push,show c.head+(-1)+1=c.head by omega]
    | succ n =>
      have h : c.head+(-1)+((n+1:Nat):Int)+1=c.head+(n:Int)+1 := by omega
      simp only [h,push,BB6.F368.RawFour.write,ite_eq_right (by omega : c.head+(n:Int)+1≠c.head)]

/-- The zipper evaluator is not another Turing semantics: it is
exactly the existing literal integer-indexed evaluator in
head-relative coordinates, on every tape. -/
theorem tickRefines (c : BB6.F368.RawFour.Cfg) :
    tick (readRaw c)=(BB6.F368.RawFour.step c).map readRaw := by
  unfold tick BB6.F368.RawFour.step
  rw [show (readRaw c).q=c.q by rfl, show (readRaw c).bit=c.tape c.head by rfl]
  cases hstep : action c.q (c.tape c.head) with
  | none => rfl
  | some p =>
    obtain ⟨q,w,delta⟩ := p
    have H : delta=1 ∨ delta= -1 := by
      cases hq : c.q <;> cases hs : c.tape c.head <;> simp_all [action]
    rcases H with rfl|rfl
    · simp only [Option.map_some,ite_true,rightRefines]
    · simp only [Option.map_some,ite_eq_right (by decide : (-1:Int)≠1),leftRefines]

theorem zrunRefines (n : Nat) (c : BB6.F368.RawFour.Cfg) :
    zrun n (readRaw c)=(BB6.F368.RawFour.run n c).map readRaw := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [zrun,BB6.F368.RawFour.run,tickRefines]
    cases h : BB6.F368.RawFour.step c with
    | none => rfl
    | some d => exact ih d

def a (x : Bool) (L R : Side) : Zip := ⟨.a,x,L,R⟩
def d0 (L R : Side) : Zip := ⟨.d,false,L,R⟩
def d1 (L R : Side) : Zip := ⟨.d,true,L,R⟩

theorem rightPair (x v : Bool) (L R : Side) :
    zrun 2 (a x L (pre [true,v] R))=some (a v (pre [false,!x] L) R) := by
  cases x <;> cases v <;> rfl

theorem rightZero (x : Bool) (L R : Side) :
    zrun (if x then 2 else 4) (a x L (push false R))=
      some (d0 L (push false R)) := by
  cases x <;> rfl

theorem left010 (L R : Side) :
    zrun 3 (d0 (pre [false,true,false] L) R)=some (d0 L (pre [true,false,true] R)) := rfl

theorem left10 (b : Bool) (L R : Side) :
    zrun (if b then 5 else 7) (d0 (pre [true,false,b] L) R)=
      some (d0 L (pre [false,true,true] R)) := by
  cases b <;> rfl

theorem left011 (L R : Side) :
    zrun 3 (d0 (pre [false,true,true] L) R)=
      some (d1 L (pre [true,false,true] R)) := rfl

theorem left00 (b : Bool) (L R : Side) :
    zrun 3 (d0 (pre [false,false,b] L) R)=some (a b L (pre [true,false,true] R)) := rfl

theorem left11 (L R : Side) :
    zrun 3 (d0 (pre [true,true] L) R)=some (a true (push false L) (push true R)) := rfl

theorem threePairs (b : Bool) (L R : Side) :
    zrun (if b then 8 else 10) (d0 (pre [false,true,false,true,false,b] L) R)=
      some (d0 L (pre [false,true,true,true,false,true] R)) := by
  cases b <;> rfl

theorem firstPairExit (b c : Bool) (L R : Side) :
    zrun 3 (d0 (pre [false,false,false,b,false,c] L) R)=
      some (a false (pre [b,false,c] L) (pre [true,false,true] R)) := rfl

theorem secondPairExit (b : Bool) (L R : Side) :
    zrun 6 (d0 (pre [false,true,false,false,false,b] L) R)=
      some (a b L (pre [true,false,true,true,false,true] R)) := rfl

theorem bConnector (L R : Side) :
    zrun 7 (a true (push false L) (pre [true,true,false,true] R))=
      some (a false L (pre [true,false,true,false,true] R)) := rfl

def zeroSide : Side := fun _ => false
theorem blankSeven :
    zrun 7 (readRaw BB6.F368.RawFour.blank)=
      some (a false zeroSide (pre [true,false,true] zeroSide)) := by
  have Z : push false zeroSide=zeroSide := by funext n; cases n <;> rfl
  change some (a false zeroSide (pre [true,false,true] (push false zeroSide))) = _
  rw [Z]

def bank (cs : List Bool) (L : Side) : Side :=
  cs.foldr (fun b s => pre [false,true,false,true,false,b] s) L

def drops (cs : List Bool) (R : Side) : Side :=
  cs.foldl (fun s _ => pre [false,true,true,true,false,true] s) R

def dropClock : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 8 else 10)+dropClock bs

theorem manyThreePairs (cs : List Bool) (L R : Side) :
    zrun (dropClock cs) (d0 (bank cs L) R)=some (d0 L (drops cs R)) := by
  induction cs generalizing R with
  | nil => rfl
  | cons b bs ih =>
    rw [dropClock,zrunAdd]
    change (zrun _ (d0 (pre [false,true,false,true,false,b] (bank bs L)) R)).bind _ = _
    rw [threePairs,Option.bind_some,ih]
    rfl

/-- A common exact outer return: shift one alternating pair from the
old left to just past the fixed right prefix, preserving both tails. -/
theorem alternatingPop (L R : Side) :
    zrun 12 (a true (pre [false,true] L) (pre [true,false,true,true,false] R))=
      some (a true L (pre [true,false,true,true,false,true,false] R)) := rfl

def alternating : Nat → Side → Side
  | 0,L => L
  | n+1,L => pre [false,true] (alternating n L)

theorem alternatingReturns (n : Nat) (L R : Side) :
    zrun (12*n) (a true (alternating n L) (pre [true,false,true,true,false] R))=
      some (a true L (pre [true,false,true,true] (alternating n (push false R)))) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (12*n) 12,zrunAdd]
    change (zrun 12 (a true (pre [false,true] (alternating n L))
      (pre [true,false,true,true,false] R))).bind _ = _
    rw [alternatingPop,Option.bind_some]
    have Q : pre [true,false,true,true,false,true,false] R =
        pre [true,false,true,true,false] (pre [true,false] R) := rfl
    rw [Q,ih]
    have E (m : Nat) (s : Side) : alternating m (pre [false,true] s)=
        pre [false,true] (alternating m s) := by
      induction m with
      | zero => rfl
      | succ m ih => rw [alternating,alternating,ih]
    exact congrArg (fun s => some (a true L (pre [true,false,true,true] s))) (E n (push false R))

def tail3 (s : Side) : Side := fun n => s (n+3)

/-- E = (010|100|101)*011, read from the left head outward. -/
inductive Gate : Side → Prop
  | stop {s : Side} : s 0=false → s 1=true → s 2=true → Gate s
  | more {s : Side} : ((s 0=false ∧ s 1=true ∧ s 2=false) ∨ (s 0=true ∧ s 1=false)) →
      Gate (tail3 s) → Gate s

/-- A fused left sweep ends on the first D1 or genuine A return. -/
inductive LeftSweep : Side → Side → Nat → Zip → Prop
  | hit (L R) : LeftSweep (pre [false,true,true] L) R 3 (d1 L (pre [true,false,true] R))
  | returnF (b) (L R) : LeftSweep (pre [false,false,b] L) R 3 (a b L (pre [true,false,true] R))
  | returnB (L R) : LeftSweep (pre [true,true] L) R 3 (a true (push false L) (push true R))
  | consume010 {L R n c} : LeftSweep L (pre [true,false,true] R) n c →
      LeftSweep (pre [false,true,false] L) R (3+n) c
  | consume10 {L R n c} (b : Bool) : LeftSweep L (pre [false,true,true] R) n c →
      LeftSweep (pre [true,false,b] L) R ((if b then 5 else 7)+n) c

theorem leftSweepSound {L R n c} (h : LeftSweep L R n c) :
    zrun n (d0 L R)=some c := by
  induction h with
  | hit => exact left011 _ _
  | returnF => exact left00 _ _ _
  | returnB => exact left11 _ _
  | consume010 _ ih => rw [zrunAdd,left010,Option.bind_some,ih]
  | consume10 b _ ih => rw [zrunAdd,left10,Option.bind_some,ih]

theorem gate00 (b : Bool) (L : Side) : ¬ Gate (pre [false,false,b] L) := by
  intro h
  cases h with
  | stop _ h _ => contradiction
  | more h _ => simp [pre,push] at h

theorem gate11 (L : Side) : ¬ Gate (pre [true,true] L) := by
  intro h
  cases h with
  | stop h _ _ => contradiction
  | more h _ => simp [pre,push] at h

theorem gate010 (L : Side) : Gate (pre [false,true,false] L) ↔ Gate L := by
  constructor
  · intro h
    cases h with
    | stop _ _ h => contradiction
    | more _ h => exact h
  · intro h
    exact .more (.inl ⟨rfl,rfl,rfl⟩) h

theorem gate10 (b : Bool) (L : Side) : Gate (pre [true,false,b] L) ↔ Gate L := by
  constructor
  · intro h
    cases h with
    | stop h _ _ => contradiction
    | more _ h => exact h
  · intro h
    exact .more (.inr ⟨rfl,rfl⟩) h

theorem leftSweepGateExact {L R n c} (h : LeftSweep L R n c) :
    Gate L ↔ c.q=.d ∧ c.bit=true := by
  induction h with
  | hit =>
    constructor
    · intro _
      exact ⟨rfl,rfl⟩
    · intro _
      exact .stop rfl rfl rfl
  | returnF b L R =>
    constructor
    · intro h
      exact False.elim (gate00 b L h)
    · intro h
      cases h.1
  | returnB L R =>
    constructor
    · intro h
      exact False.elim (gate11 L h)
    · intro h
      cases h.1
  | consume010 _ ih => exact (gate010 _).trans ih
  | consume10 b _ ih => exact (gate10 b _).trans ih

theorem onePairRemainder (b : Bool) (L : Side) :
    Gate (pre [false,b] L) ↔ b=true ∧ (L 0=true ∨ Gate (pop L)) := by
  have E : L=push (L 0) (pop L) := by funext n; cases n <;> rfl
  cases b with
  | false =>
    constructor
    · intro h
      have h' : Gate (pre [false,false,L 0] (pop L)) := by
        have J := congrArg (pre [false,false]) E
        change pre [false,false] L=pre [false,false,L 0] (pop L) at J
        exact J ▸ h
      exact False.elim (gate00 (L 0) _ h')
    · rintro ⟨h,_⟩
      contradiction
  | true =>
    cases h : L 0 with
    | false =>
      have H : Gate (pre [false,true] L) ↔ Gate (pop L) := by
        have J := congrArg (pre [false,true]) E
        rw [h] at J
        change pre [false,true] L=pre [false,true,false] (pop L) at J
        rw [J]
        exact gate010 _
      simpa only [h, Bool.false_eq_true, false_or, true_and] using H
    | true =>
      constructor
      · intro _
        exact ⟨rfl,Or.inl rfl⟩
      · intro _
        exact .stop rfl rfl h

theorem twoPairRemainder (b c : Bool) (L : Side) :
    Gate (pre [false,b,false,c] L) ↔ b=true ∧ Gate (push c L) := by
  cases b with
  | false =>
    constructor
    · intro h
      exact False.elim (gate00 false (push c L) h)
    · rintro ⟨h,_⟩
      contradiction
  | true =>
    change Gate (pre [false,true,false] (push c L)) ↔ true=true ∧ Gate (push c L)
    simp only [true_and]
    exact gate010 _

def Prefix101 (R : Side) : Prop := ∃ T, R=pre [true,false,true] T

def Ready (R : Side) : Prop := Prefix101 R ∨ ∃ T, R=pre [false,true,true] T

/-- If the left sweep starts on a pushed pair, every nonhalting
result can be normalized to A with the same right-prefix family.
A possible final B1 is absorbed by the seven-move connector. -/
theorem leftSweepNormalizes {L R n c} (h : LeftSweep L R n c)
    (entry : L 0=false ∨ Ready R) (ha : c.q=.a) :
    ∃ k x L' R', zrun k c=some (a x L' (pre [true,false,true] R')) := by
  induction h with
  | hit => cases ha
  | returnF => exact ⟨0,_,_,_,rfl⟩
  | returnB L R =>
    rcases entry with hl|hr
    · contradiction
    · rcases hr with ⟨T,hT⟩|⟨T,hT⟩
      · subst R
        exact ⟨7,false,L,pre [false,true] T,bConnector L T⟩
      · subst R
        exact ⟨0,true,push false L,push true T,rfl⟩
  | consume010 _ ih =>
    exact ih (Or.inr (Or.inl ⟨_,rfl⟩)) ha
  | consume10 _ _ ih =>
    exact ih (Or.inr (Or.inr ⟨_,rfl⟩)) ha

def tail2 (s : Side) : Side := fun n => s (n+2)

theorem split1 (s : Side) : s=push (s 0) (pop s) := by
  funext i
  cases i <;> rfl

theorem split2 (s : Side) : s=pre [s 0,s 1] (tail2 s) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases i <;> rfl

theorem split3 (s : Side) : s=pre [s 0,s 1,s 2] (tail3 s) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl

def FiniteSide (s : Side) : Prop := ∃ n : Nat, ∀ i≥n, s i=false

private theorem finitePush (b : Bool) {s : Side} (h : FiniteSide s) :
    FiniteSide (push b s) := by
  obtain ⟨n,h⟩ := h
  refine ⟨n+1,?_⟩
  intro i hi
  cases i with
  | zero => omega
  | succ k => exact h k (by omega)

inductive RightSweep : Bool → Side → Side → Nat → Side → Side → Prop
  | stop (x L R) : RightSweep x L (push false R) (if x then 2 else 4) L (push false R)
  | eat {x v L R n P Q} : RightSweep v (pre [false,!x] L) R n P Q →
      RightSweep x L (pre [true,v] R) (2+n) P Q

theorem rightSweepSound {x L R n P Q} (h : RightSweep x L R n P Q) :
    zrun n (a x L R)=some (d0 P Q) := by
  induction h with
  | stop => exact rightZero _ _ _
  | eat _ ih => rw [zrunAdd,rightPair,Option.bind_some,ih]

theorem rightSweepProperties {x L R n P Q} (h : RightSweep x L R n P Q)
    (hL : FiniteSide L) (hp : L 0=false ∨ R 0=true) : FiniteSide P ∧ P 0=false ∧ 0<n := by
  induction h with
  | stop x L R =>
    refine ⟨hL,?_,?_⟩
    · rcases hp with h|h
      · exact h
      · contradiction
    · cases x <;> decide
  | eat _ ih =>
    have H := ih (finitePush _ (finitePush _ hL)) (Or.inl rfl)
    exact ⟨H.1,H.2.1,by omega⟩

private theorem rightTotalBound (m : Nat) (x : Bool) (L R : Side)
    (f : ∀ i≥m, R i=false) : ∃ n P Q, RightSweep x L R n P Q := by
  induction m generalizing x L R with
  | zero =>
    have h : R 0=false := f 0 (by omega)
    have E := split1 R
    rw [h] at E
    rw [E]
    exact ⟨_,_,_,.stop _ _ _⟩
  | succ m ih =>
    cases h : R 0 with
    | false =>
      have E := split1 R
      rw [h] at E
      rw [E]
      exact ⟨_,_,_,.stop _ _ _⟩
    | true =>
      have E := split2 R
      rw [h] at E
      obtain ⟨n,P,Q,hh⟩ := ih (R 1) (pre [false,!x] L) (tail2 R) (by
        intro i hi
        exact f (i+2) (by omega))
      rw [E]
      exact ⟨2+n,P,Q,.eat hh⟩

private theorem leftTotalBound (m : Nat) (L R : Side) (f : ∀ i≥m, L i=false) :
    ∃ n c, LeftSweep L R n c := by
  induction m generalizing L R with
  | zero =>
    have E : L=zeroSide := by funext i; exact f i (by omega)
    subst L
    have H : zeroSide=pre [false,false,false] zeroSide := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i => cases i <;> rfl
    rw [H]
    exact ⟨_,_,.returnF _ _ _⟩
  | succ m ih =>
    have E := split3 L
    cases h0:L 0 <;> cases h1:L 1 <;> cases h2:L 2 <;> rw [h0,h1,h2] at E <;> rw [E]
    · exact ⟨_,_,.returnF _ _ _⟩
    · exact ⟨_,_,.returnF _ _ _⟩
    · obtain ⟨n,c,h⟩ := ih (tail3 L) (pre [true,false,true] R) (by intro i hi; exact f (i+3) (by omega))
      exact ⟨_,_,.consume010 h⟩
    · exact ⟨_,_,.hit _ _⟩
    · obtain ⟨n,c,h⟩ := ih (tail3 L) (pre [false,true,true] R) (by intro i hi; exact f (i+3) (by omega))
      exact ⟨_,_,.consume10 false h⟩
    · obtain ⟨n,c,h⟩ := ih (tail3 L) (pre [false,true,true] R) (by intro i hi; exact f (i+3) (by omega))
      exact ⟨_,_,.consume10 true h⟩
    · exact ⟨_,_,.returnB (push false (tail3 L)) R⟩
    · exact ⟨_,_,.returnB (push true (tail3 L)) R⟩

private theorem leftSweepState {L R n c} (h : LeftSweep L R n c) :
    (c.q=.d ∧ c.bit=true) ∨ c.q=.a := by
  induction h with
  | hit => exact Or.inl ⟨rfl,rfl⟩
  | returnF => exact Or.inr rfl
  | returnB => exact Or.inr rfl
  | consume010 _ ih => exact ih
  | consume10 _ _ ih => exact ih

/-- On every finite tape with the outer right prefix, the two sweeps
make a positive-time transition either to D1 or back into the A
right-prefix family. The real blank entry is blankSeven. This is
not an invariant excluding the D1 alternative. -/
theorem outerTotal (x : Bool) (L R : Side) (hL : FiniteSide L) (hR : FiniteSide R)
    (hp : Prefix101 R) : ∃ n c, 0<n ∧ zrun n (a x L R)=some c ∧
      ((c.q=.d ∧ c.bit=true) ∨ (c.q=.a ∧ Prefix101 c.r)) := by
  obtain ⟨m,hm⟩ := hR
  obtain ⟨n,P,Q,hs⟩ := rightTotalBound m x L R hm
  have H := rightSweepSound hs
  have hp0 : R 0=true := by obtain ⟨T,rfl⟩ := hp; rfl
  obtain ⟨hP,hzero,hpos⟩ := rightSweepProperties hs hL (Or.inr hp0)
  obtain ⟨m',hF⟩ := hP
  obtain ⟨k,c,hc⟩ := leftTotalBound m' P Q hF
  have K := leftSweepSound hc
  rcases leftSweepState hc with hd|ha
  · exact ⟨n+k,c,by omega,by rw [zrunAdd,H,Option.bind_some,K],Or.inl hd⟩
  · obtain ⟨j,y,L',R',hr⟩ := leftSweepNormalizes hc (Or.inl hzero) ha
    refine ⟨n+k+j,a y L' (pre [true,false,true] R'),by omega,?_,Or.inr ⟨rfl,R',rfl⟩⟩
    rw [zrunAdd,zrunAdd,H,Option.bind_some,K,Option.bind_some,hr]

/-- Each complete 11b group is two safe packets, so removing
arbitrarily many groups preserves the remaining halt test. -/
theorem groupDoesNotChangeGate (cs : List Bool) (L : Side) :
    Gate (bank cs L) ↔ Gate L := by
  induction cs with
  | nil => rfl
  | cons b bs ih =>
    change Gate (pre [false,true,false] (pre [true,false,b] (bank bs L))) ↔ Gate L
    rw [gate010,gate10,ih]

/-- At a two-pair residual the right prefix 101 forced the last
two pushed second bits to be 1 then the complement of the old head. -/
theorem bankTwoRemainder (cs : List Bool) (x : Bool) (L : Side) :
    Gate (bank cs (pre [false,true,false,!x] L)) ↔ Gate (push (!x) L) := by
  rw [groupDoesNotChangeGate,twoPairRemainder]
  simp

/-- This prepared state passes the tempting negated-head guard, yet
the normalized return changes its truth value and the next sweep
stops. Both streams are padded by zeros. -/
def counterL : Side := pre [false,false,false,true,false,true,true] zeroSide
def counterR : Side := pre [true,false,true,true,false,true,false] zeroSide
def counterL' : Side := pre [false,true,false,true,true] zeroSide
def counterR' : Side := pre [true,false,true,true,false,true,false,true,false] zeroSide

theorem preparedGuardCounterexample :
    ¬ Gate (push false counterL) ∧ Gate (push true counterL') ∧
    zrun 12 (a true counterL counterR)=some (a false counterL' counterR') ∧
    ∃ c, zrun 17 (a false counterL' counterR')=some c ∧ c.q=.d ∧ c.bit=true := by
  refine ⟨?_,?_,?_,?_⟩
  · exact gate00 false (pre [false,true,false,true,true] zeroSide)
  · apply Gate.more (.inr ⟨rfl,rfl⟩)
    exact .stop rfl rfl rfl
  · rfl
  · exact ⟨_,rfl,rfl,rfl⟩

theorem preAppend (u v : List Bool) (R : Side) :
    pre (u++v) R=pre u (pre v R) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    change push b (pre (u++v) R)=push b (pre u (pre v R))
    rw [ih]

def rightWords : List Bool → List Bool
  | [] => []
  | v::vs => true :: v :: rightWords vs

def deposition (x : Bool) : List Bool → List Bool
  | [] => []
  | v::vs => deposition v vs ++ [false,!x]

theorem rightSweepBankSpec {x L R n P Q} (h : RightSweep x L R n P Q) :
    ∃ vs T, R=pre (rightWords vs) (push false T) ∧
        P=pre (deposition x vs) L ∧ Q=push false T := by
  induction h with
  | stop x L R => exact ⟨[],R,rfl,rfl,rfl⟩
  | @eat x v L R n P Q h ih =>
    obtain ⟨vs,T,hR,hP,hQ⟩ := ih
    refine ⟨v::vs,T,?_,?_,hQ⟩
    · change pre [true,v] R = pre [true,v] (pre (rightWords vs) (push false T))
      rw [hR]
    · rw [hP,deposition,preAppend]

/-- At every normalized right prefix the first two pairs are 10
and 1v, which fix the last two deposited pairs to 01 and 0(!x). -/
theorem normalizedBankSuffix {x L R n P Q} (h : RightSweep x L R n P Q)
    (hp : Prefix101 R) :
    ∃ middle, P=pre (middle++[false,true,false,!x]) L := by
  obtain ⟨vs,T,hR,hP,hQ⟩ := rightSweepBankSpec h
  obtain ⟨Z,hZ⟩ := hp
  cases vs with
  | nil =>
    have H := congrFun (hR.symm.trans hZ) 0
    contradiction
  | cons v vs =>
    have H : v=false := congrFun (hR.symm.trans hZ) 1
    subst v
    cases vs with
    | nil =>
      have H := congrFun (hR.symm.trans hZ) 2
      contradiction
    | cons v vs =>
      refine ⟨deposition v vs,?_⟩
      rw [hP]
      simp only [deposition,List.append_assoc,List.cons_append,List.nil_append]
      rfl

private theorem finitePop {s : Side} (h : FiniteSide s) : FiniteSide (pop s) := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,fun i hi => h (i+1) (by omega)⟩

private theorem finiteTick {a b : Zip} (hL : FiniteSide a.l) (hR : FiniteSide a.r)
    (h : tick a=some b) : FiniteSide b.l ∧ FiniteSide b.r := by
  unfold tick at h
  cases hs : action a.q a.bit with
  | none => simp [hs] at h
  | some p =>
    obtain ⟨q,w,d⟩ := p
    by_cases hd : d=1
    · simp [hs,hd] at h
      rw [← h]
      exact ⟨finitePush _ hL,finitePop hR⟩
    · simp [hs,hd] at h
      rw [← h]
      exact ⟨finitePop hL,finitePush _ hR⟩

theorem finiteRuns {n : Nat} {a b : Zip} (hL : FiniteSide a.l) (hR : FiniteSide a.r)
    (h : zrun n a=some b) : FiniteSide b.l ∧ FiniteSide b.r := by
  induction n generalizing a with
  | zero =>
    simp [zrun] at h
    subst b
    exact ⟨hL,hR⟩
  | succ n ih =>
    rw [zrun] at h
    cases hs : tick a with
    | none => simp [hs] at h
    | some c =>
      simp only [hs,Option.bind_some] at h
      have H := finiteTick hL hR hs
      exact ih H.1 H.2 h

theorem outerTotalFinite (x : Bool) (L R : Side) (hL : FiniteSide L) (hR : FiniteSide R)
    (hp : Prefix101 R) : ∃ n c, 0<n ∧ zrun n (a x L R)=some c ∧
      ((c.q=.d ∧ c.bit=true) ∨ (c.q=.a ∧ Prefix101 c.r)) ∧ FiniteSide c.l ∧ FiniteSide c.r := by
  obtain ⟨n,c,hn,hr,hc⟩ := outerTotal x L R hL hR hp
  exact ⟨n,c,hn,hr,hc,finiteRuns hL hR hr⟩

#print axioms tickRefines
#print axioms zrunRefines
#print axioms rightPair
#print axioms left10
#print axioms blankSeven
#print axioms manyThreePairs
#print axioms alternatingReturns
#print axioms leftSweepSound
#print axioms leftSweepGateExact
#print axioms onePairRemainder
#print axioms twoPairRemainder
#print axioms leftSweepNormalizes
#print axioms outerTotal
#print axioms outerTotalFinite
#print axioms bankTwoRemainder
#print axioms preparedGuardCounterexample
#print axioms normalizedBankSuffix
end BB6.F368.TwoSweep
