import Lean

namespace BB6.F368.RawFour
inductive State | a | b | c | d | e | f deriving DecidableEq

def action : State → Bool → Option (State × Bool × Int)
  | .a, false => some (.b,true,1)
  | .a, true => some (.c,false,1)
  | .b, false => some (.a,false,-1)
  | .b, true => some (.a,false,1)
  | .c, false => some (.d,false,-1)
  | .c, true => some (.a,false,1)
  | .d, false => some (.e,true,-1)
  | .d, true => none
  | .e, false => some (.f,false,-1)
  | .e, true => some (.b,true,-1)
  | .f, false => some (.a,true,-1)
  | .f, true => some (.d,true,-1)

structure Cfg where
  q : State
  head : Int
  tape : Int → Bool

def write (tape : Int → Bool) (at_ : Int) (w : Bool) : Int → Bool :=
  fun i => if i=at_ then w else tape i

def step (c : Cfg) : Option Cfg :=
  (action c.q (c.tape c.head)).map fun (q,w,d) => ⟨q,c.head+d,write c.tape c.head w⟩

private theorem inspect {c n : Cfg} (h : step c=some n) :
    ∃ w d, action c.q (c.tape c.head)=some (n.q,w,d) ∧
      n.head=c.head+d ∧ n.tape=write c.tape c.head w := by
  cases hp : action c.q (c.tape c.head) with
  | none => simp [step,hp] at h
  | some p =>
    obtain ⟨q,w,d⟩ := p
    have H : (⟨q,c.head+d,write c.tape c.head w⟩:Cfg)=n := by simpa [step,hp] using h
    subst n
    exact ⟨w,d,rfl,rfl,rfl⟩

private theorem intoD {q s w d} (h : action q s=some (.d,w,d)) :
    d= -1 ∧ ((q=.c ∧ s=false ∧ w=false) ∨ (q=.f ∧ s=true ∧ w=true)) := by
  cases q <;> cases s <;> simp_all [action]

private theorem intoC {q s w d} (h : action q s=some (.c,w,d)) :
    q=.a ∧ s=true ∧ w=false ∧ d=1 := by
  cases q <;> cases s <;> simp_all [action]

private theorem intoE {q s w d} (h : action q s=some (.e,w,d)) :
    q=.d ∧ s=false ∧ w=true ∧ d= -1 := by
  cases q <;> cases s <;> simp_all [action]

private theorem intoF {q s w d} (h : action q s=some (.f,w,d)) :
    q=.e ∧ s=false ∧ w=false ∧ d= -1 := by
  cases q <;> cases s <;> simp_all [action]

def Trigger (c : Cfg) : Prop :=
  ((c.q=.c ∧ c.tape c.head=false) ∨ (c.q=.f ∧ c.tape c.head=true)) ∧
  c.tape (c.head-1)=false ∧ c.tape (c.head-2)=false ∧
  c.tape (c.head-3)=true ∧ c.tape (c.head-4)=true

/-- At any D1 stop preceded by four defined moves, exactly four moves
earlier the head saw a C0 or F1 with 0011 immediately to its left.
The proof reads no cells further away and assumes no encoding. -/
theorem fourBeforeDOne {a b c d e : Cfg}
    (h1 : step a=some b) (h2 : step b=some c)
    (h3 : step c=some d) (h4 : step d=some e)
    (hq : e.q=.d) (hr : e.tape e.head=true) : Trigger a := by
  obtain ⟨w4,u4,H4,E4,T4⟩ := inspect h4
  rw [hq] at H4
  obtain ⟨d4, hc4|hf4⟩ := intoD H4
  · obtain ⟨w3,u3,H3,E3,T3⟩ := inspect h3
    rw [hc4.1] at H3
    obtain ⟨_,_,rw3,dd3⟩ := intoC H3
    have eq : e.head=c.head := by omega
    have ne : c.head≠d.head := by omega
    rw [eq,T4,T3,write,ite_eq_right ne,write,ite_eq_left rfl,rw3] at hr
    contradiction
  · obtain ⟨w3,u3,H3,E3,T3⟩ := inspect h3
    rw [hf4.1] at H3
    obtain ⟨q3,s3,_,d3⟩ := intoF H3
    obtain ⟨w2,u2,H2,E2,T2⟩ := inspect h2
    rw [q3] at H2
    obtain ⟨q2,s2,_,d2⟩ := intoE H2
    obtain ⟨w1,u1,H1,E1,T1⟩ := inspect h1
    rw [q2] at H1
    obtain ⟨d1, hp⟩ := intoD H1
    refine ⟨?_,?_,?_,?_,?_⟩
    · rcases hp with h|h
      · exact Or.inl ⟨h.1,h.2.1⟩
      · exact Or.inr ⟨h.1,h.2.1⟩
    · have eq : b.head=a.head-1 := by omega
      rw [T1,eq,write,ite_eq_right (by omega)] at s2
      exact s2
    · have eq : c.head=a.head-2 := by omega
      rw [T2,T1,eq,write,ite_eq_right (by omega),write,ite_eq_right (by omega)] at s3
      exact s3
    · have s4 := hf4.2.1
      have eq : d.head=a.head-3 := by omega
      rw [T3,T2,T1,eq,write,ite_eq_right (by omega),write,ite_eq_right (by omega),
        write,ite_eq_right (by omega)] at s4
      exact s4
    · have eq : e.head=a.head-4 := by omega
      rw [T4,T3,T2,T1,eq,write,ite_eq_right (by omega),write,ite_eq_right (by omega),
        write,ite_eq_right (by omega),write,ite_eq_right (by omega)] at hr
      exact hr

theorem triggerGivesDOne (a : Cfg) (h : Trigger a) :
    ∃ b c d e, step a=some b ∧ step b=some c ∧
      step c=some d ∧ step d=some e ∧ e.q=.d ∧ e.tape e.head=true := by
  let w := a.tape a.head
  let b : Cfg := ⟨.d,a.head-1,write a.tape a.head w⟩
  let c : Cfg := ⟨.e,a.head-2,write b.tape b.head true⟩
  let d : Cfg := ⟨.f,a.head-3,write c.tape c.head false⟩
  let e : Cfg := ⟨.d,a.head-4,write d.tape d.head true⟩
  obtain ⟨states,s1,s2,s3,s4⟩ := h
  have ha : action a.q (a.tape a.head)=some (.d,w,-1) := by
    rcases states with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [w,h1,h2,action]
  refine ⟨b,c,d,e,?_,?_,?_,?_,rfl,?_⟩
  · simp [b,step,ha,Int.sub_eq_add_neg]
  · have hb : b.tape b.head=false := by
      change write a.tape a.head w (a.head-1)=false
      rwa [write,ite_eq_right (by omega)]
    have hc : b.head+(-1)=a.head-2 := by dsimp [b]; omega
    simp [c,step,hb,show b.q=.d from rfl,action,hc]
  · have hc : c.tape c.head=false := by
      change write (write a.tape a.head w) (a.head-1) true (a.head-2)=false
      rwa [write,ite_eq_right (by omega),write,ite_eq_right (by omega)]
    have hd : c.head+(-1)=a.head-3 := by dsimp [c]; omega
    simp [d,step,hc,show c.q=.e from rfl,action,hd]
  · have hd : d.tape d.head=true := by
      change write (write (write a.tape a.head w) (a.head-1) true)
        (a.head-2) false (a.head-3)=true
      rwa [write,ite_eq_right (by omega),write,ite_eq_right (by omega),write,ite_eq_right (by omega)]
    have he : d.head+(-1)=a.head-4 := by dsimp [d]; omega
    simp [e,step,hd,show d.q=.f from rfl,action,he]
  · change write (write (write (write a.tape a.head w) (a.head-1) true)
        (a.head-2) false) (a.head-3) true (a.head-4)=true
    rwa [write,ite_eq_right (by omega),write,ite_eq_right (by omega),write,ite_eq_right (by omega),
      write,ite_eq_right (by omega)]

def blank : Cfg := ⟨.a,0,fun _ => false⟩

def run : Nat → Cfg → Option Cfg
  | 0, c => some c
  | n+1, c => (step c).bind (run n)

private theorem runAdd (m n : Nat) (c : Cfg) :
    run (m+n) c=(run m c).bind (run n) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add,run,run]
    cases h : step c with
    | none => rfl
    | some d => exact ih d

private theorem runFourSplit {c e : Cfg} (h : run 4 c=some e) :
    ∃ c1 c2 c3, step c=some c1 ∧ step c1=some c2 ∧
      step c2=some c3 ∧ step c3=some e := by
  simp only [run] at h
  cases h1 : step c with
  | none => simp [h1] at h
  | some c1 =>
    simp only [h1,Option.bind_some] at h
    cases h2 : step c1 with
    | none => simp [h2] at h
    | some c2 =>
      simp only [h2,Option.bind_some] at h
      cases h3 : step c2 with
      | none => simp [h3] at h
      | some c3 =>
        simp only [h3,Option.bind_some] at h
        cases h4 : step c3 with
        | none => simp [h4] at h
        | some c4 =>
          simp only [h4,Option.bind_some,Option.some.injEq] at h
          subst c4
          exact ⟨c1,c2,c3,rfl,h2,h3,h4⟩

private theorem noDOneSmall {n : Nat} {e : Cfg} (hn : n<4)
    (h : run n blank=some e) : e.q≠.d := by
  have H : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases H with rfl|rfl|rfl|rfl <;>
    simp [run,blank,step,action,write] at h <;> subst e <;> decide

/-- On the exact blank orbit, halting is equivalent to ever seeing
the five-cell Trigger. This is a gate reduction, not a verdict. -/
theorem blankDOneIffTrigger :
    (∃ n e, run n blank=some e ∧ e.q=.d ∧ e.tape e.head=true) ↔
      ∃ n e, run n blank=some e ∧ Trigger e := by
  constructor
  · rintro ⟨n,e,h,hq,hr⟩
    have H : 4≤n := by
      by_cases ht : 4≤n
      · exact ht
      · exact False.elim (noDOneSmall (by omega) h hq)
    have hn : n=n-4+4 := by omega
    rw [hn,runAdd] at h
    cases hPre : run (n-4) blank with
    | none => simp [hPre] at h
    | some st =>
      simp only [hPre,Option.bind_some] at h
      obtain ⟨b,c,d,h1,h2,h3,h4⟩ := runFourSplit h
      exact ⟨n-4,st,hPre,fourBeforeDOne h1 h2 h3 h4 hq hr⟩
  · rintro ⟨n,s,hs,h⟩
    obtain ⟨b,c,d,e,h1,h2,h3,h4,hq,hr⟩ := triggerGivesDOne s h
    refine ⟨n+4,e,?_,hq,hr⟩
    rw [runAdd,hs,Option.bind_some]
    simp only [run,h1,h2,h3,h4,Option.bind_some]

/-- Starting at a D head, a leftward sweep consumes k copies of
001, followed by the undefined read of 1. -/
def Tail (tape : Int → Bool) (x : Int) : Nat → Prop
  | 0 => tape x=true
  | k+1 => tape x=false ∧ tape (x-1)=false ∧ tape (x-2)=true ∧ Tail tape (x-3) k

private theorem tailWriteRight (t : Int → Bool) (x y : Int) (z : Bool)
    (hy : x<y) (k : Nat) : Tail (write t y z) x k ↔ Tail t x k := by
  induction k generalizing x with
  | zero => simp [Tail,write,show x≠y by omega]
  | succ k ih =>
    simp only [Tail,write,ite_eq_right (show x≠y by omega),
      ite_eq_right (show x-1≠y by omega),ite_eq_right (show x-2≠y by omega),
      ih (x-3) (by omega)]

def OneSidedGate (c : Cfg) : Prop :=
  c.q=.c ∧ c.tape c.head=false ∧ ∃ k, Tail c.tape (c.head-1) k

private theorem runThreeSplit {c e : Cfg} (h : run 3 c=some e) :
    ∃ b d, step c=some b ∧ step b=some d ∧ step d=some e := by
  simp only [run] at h
  cases h1 : step c with
  | none => simp [h1] at h
  | some b =>
    simp only [h1,Option.bind_some] at h
    cases h2 : step b with
    | none => simp [h2] at h
    | some d =>
      simp only [h2,Option.bind_some] at h
      cases h3 : step d with
      | none => simp [h3] at h
      | some e' =>
        simp only [h3,Option.bind_some,Option.some.injEq] at h
        subst e'
        exact ⟨b,d,rfl,h2,h3⟩

private theorem recoverGate (n : Nat) {d : Cfg} {k : Nat}
    (hr : run n blank=some d) (hd : d.q=.d) (ht : Tail d.tape d.head k) :
    ∃ m c, run m blank=some c ∧ OneSidedGate c := by
  induction n using Nat.strongRecOn generalizing d k with
  | ind n ih =>
    have H : 3≤n := by
      by_cases hn : 3≤n
      · exact hn
      · exact False.elim (noDOneSmall (by omega) hr hd)
    have Hn : n=n-3+3 := by omega
    rw [Hn,runAdd] at hr
    cases hPre : run (n-3) blank with
    | none => simp [hPre] at hr
    | some a =>
      simp only [hPre,Option.bind_some] at hr
      obtain ⟨b,c,h1,h2,h3⟩ := runThreeSplit hr
      obtain ⟨w3,u3,H3,E3,T3⟩ := inspect h3
      rw [hd] at H3
      obtain ⟨d3,hC|hF⟩ := intoD H3
      · have hc : d.head=c.head-1 := by omega
        rw [hc,T3,tailWriteRight _ _ _ _ (by omega)] at ht
        refine ⟨n-3+2,c,?_,hC.1,hC.2.1,k,ht⟩
        rw [runAdd,hPre,Option.bind_some]
        simp only [run,h1,h2,Option.bind_some]
      · obtain ⟨w2,u2,H2,E2,T2⟩ := inspect h2
        rw [hF.1] at H2
        obtain ⟨q2,s2,_,d2⟩ := intoF H2
        obtain ⟨w1,u1,H1,E1,T1⟩ := inspect h1
        rw [q2] at H1
        obtain ⟨q1,s1,_,d1⟩ := intoE H1
        have hB : b.head=a.head-1 := by omega
        have hC : c.head=a.head-2 := by omega
        have hD : d.head=a.head-3 := by omega
        rw [hD,T3,T2,T1,tailWriteRight _ _ _ _ (by omega),
          tailWriteRight _ _ _ _ (by omega),tailWriteRight _ _ _ _ (by omega)] at ht
        rw [T1,hB,write,ite_eq_right (by omega)] at s2
        have s3 := hF.2.1
        rw [T2,T1,hC,write,ite_eq_right (by omega),write,ite_eq_right (by omega)] at s3
        exact ih (n-3) (by omega) (k:=k+1) hPre q1 ⟨s1,s2,s3,ht⟩

private theorem sweepHalts (k : Nat) {c : Cfg}
    (hq : c.q=.d) (ht : Tail c.tape c.head k) :
    ∃ n e, run n c=some e ∧ e.q=.d ∧ e.tape e.head=true := by
  induction k generalizing c with
  | zero => exact ⟨0,c,rfl,hq,ht⟩
  | succ k ih =>
    let b : Cfg := ⟨.e,c.head-1,write c.tape c.head true⟩
    let d : Cfg := ⟨.f,c.head-2,write b.tape b.head false⟩
    let e : Cfg := ⟨.d,c.head-3,write d.tape d.head true⟩
    obtain ⟨s1,s2,s3,hs⟩ := ht
    have h1 : step c=some b := by simp [step,b,action,hq,s1,Int.sub_eq_add_neg]
    have h2 : step b=some d := by
      have hb : b.tape b.head=false := by
        change write c.tape c.head true (c.head-1)=false
        rwa [write,ite_eq_right (by omega)]
      have hh : b.head+(-1)=c.head-2 := by dsimp [b]; omega
      simp [step,d,hb,show b.q=.e from rfl,action,hh]
    have h3 : step d=some e := by
      have hd : d.tape d.head=true := by
        change write (write c.tape c.head true) (c.head-1) false (c.head-2)=true
        rwa [write,ite_eq_right (by omega),write,ite_eq_right (by omega)]
      have hh : d.head+(-1)=c.head-3 := by dsimp [d]; omega
      simp [step,e,hd,show d.q=.f from rfl,action,hh]
    have htail : Tail e.tape e.head k := by
      change Tail (write (write (write c.tape c.head true) (c.head-1) false)
        (c.head-2) true) (c.head-3) k
      rwa [tailWriteRight _ _ _ _ (by omega),tailWriteRight _ _ _ _ (by omega),
        tailWriteRight _ _ _ _ (by omega)]
    obtain ⟨n,g,hr,hq,hread⟩ := ih (c:=e) rfl htail
    have hrun : run (3+n) c=some g := by
      rw [runAdd]
      simp only [run,h1,h2,h3,Option.bind_some,hr]
    exact ⟨3+n,g,hrun,hq,hread⟩

/-- The blank run halts iff it enters C0 with left prefix (001)^k 1,
read outward from the head, for some natural k. The entire right
tape and everything past this prefix on the left are irrelevant. -/
theorem blankDOneIffOneSidedGate :
    (∃ n c, run n blank=some c ∧ c.q=.d ∧ c.tape c.head=true) ↔
      ∃ n c, run n blank=some c ∧ OneSidedGate c := by
  constructor
  · rintro ⟨n,c,hr,hq,ht⟩
    exact recoverGate n hr hq (k:=0) ht
  · rintro ⟨n,c,hr,hq,hs,k,ht⟩
    let d : Cfg := ⟨.d,c.head-1,write c.tape c.head false⟩
    have hstep : step c=some d := by simp [step,d,action,hq,hs,Int.sub_eq_add_neg]
    have htail : Tail d.tape d.head k := by
      change Tail (write c.tape c.head false) (c.head-1) k
      rwa [tailWriteRight _ _ _ _ (by omega)]
    obtain ⟨m,e,hs,hq,ht⟩ := sweepHalts k (c:=d) rfl htail
    refine ⟨n+(1+m),e,?_,hq,ht⟩
    rw [runAdd,hr,Option.bind_some,Nat.add_comm 1 m]
    simpa only [run,hstep,Option.bind_some] using hs

private theorem reachedCLeftZero {n : Nat} {c : Cfg}
    (hr : run n blank=some c) (hc : c.q=.c) : c.tape (c.head-1)=false := by
  cases n with
  | zero =>
    simp [run] at hr
    subst c
    contradiction
  | succ n =>
    rw [show n+1=n+(1:Nat) by rfl,runAdd] at hr
    cases hp : run n blank with
    | none => simp [hp] at hr
    | some a =>
      simp only [hp,Option.bind_some,run] at hr
      have hh : step a=some c := by cases h : step a <;> simpa [h] using hr
      obtain ⟨w,d,H,E,T⟩ := inspect hh
      rw [hc] at H
      obtain ⟨_,_,rw0,dd⟩ := intoC H
      have eq : c.head-1=a.head := by omega
      simp [T,eq,write,rw0]

theorem blankDOneIffPositiveGate :
    (∃ n c, run n blank=some c ∧ c.q=.d ∧ c.tape c.head=true) ↔
      ∃ n c k, run n blank=some c ∧ c.q=.c ∧ c.tape c.head=false ∧
        0<k ∧ Tail c.tape (c.head-1) k := by
  rw [blankDOneIffOneSidedGate]
  constructor
  · rintro ⟨n,c,hr,hc,hs,k,ht⟩
    have H := reachedCLeftZero hr hc
    cases k with
    | zero => simp [Tail,H] at ht
    | succ k => exact ⟨n,c,k+1,hr,hc,hs,by omega,ht⟩
  · rintro ⟨n,c,k,hr,hc,hs,_,ht⟩
    exact ⟨n,c,hr,hc,hs,k,ht⟩

#print axioms fourBeforeDOne
#print axioms triggerGivesDOne
#print axioms blankDOneIffTrigger
#print axioms blankDOneIffOneSidedGate
#print axioms blankDOneIffPositiveGate
end BB6.F368.RawFour
