import H452MaximalSweep

namespace BB6.H452.TurnProvenance
open BB6.H452.Backward
open BB6.H452.GatePreimage
open BB6.H452.DirectionalStar
open BB6.H452.MaximalSweep

private theorem recent {d : Int} {q t : Mode} {i o : List Bool}
    (B : Burst d q i o t) (N : 0<i.length) :
    ∃ p b w r, instruction p b=some (w,d,t) ∧ o.reverse=w::r := by
  induction B with
  | none => simp at N
  | @more q s t b w i o E B ih =>
    by_cases U : i=[]
    · subst i
      cases B
      exact ⟨q,b,w,[],E,rfl⟩
    · have J : 0<i.length := List.length_pos_iff.mpr U
      obtain ⟨p,c,v,r,G,H⟩ := ih J
      refine ⟨p,c,v,r++[w],G,?_⟩
      rw [List.reverse_cons,H]
      rfl

/-- At the endpoint of a positive pass, the adjacent cell on the
side just left behind is exactly the write of the last instruction. -/
def Landing (d : Bool) (q : Mode) (x : Word) : Prop :=
  ∃ (previous : Mode) (b w : Bool),
    instruction previous b=some (w,direction d,q) ∧
      read0 (if d then x.left else x.right) 0=w

def BeforeTurn (d : Bool) (q : Mode) (x : Word) : Prop :=
  (∃ w t, instruction q x.head=some (w,direction d,t)) ∧ Landing (!d) q x

theorem sweepLanding {d : Bool} {q : Mode} {x : Word}
    (N : 0<(sweep d q x).input.length) :
    Landing d (sweep d q x).mode (finish d q x) := by
  have B : Burst (direction d) q (sweep d q x).input (sweep d q x).output (sweep d q x).mode :=
    (certified d q (x.head::((if d then x.right else x.left)++pad))).2
  obtain ⟨p,b,w,r,E,H⟩ := recent B N
  refine ⟨p,b,w,E,?_⟩
  cases d
  · change read0 ((sweep false q x).output.reverse++x.right) 0=w
    rw [H]; rfl
  · change read0 ((sweep true q x).output.reverse++x.left) 0=w
    rw [H]; rfl

theorem nextTurn {d : Bool} {q : Mode} {x : Word}
    (H : ∃ w t, instruction q x.head=some (w,direction d,t)) :
      instruction (sweep d q x).mode (finish d q x).head=none ∨
      BeforeTurn (!d) (sweep d q x).mode (finish d q x) := by
  rcases alternatesOrStops d q x with P|P
  · exact Or.inl P
  · refine Or.inr ⟨P,?_⟩
    have B := sweepLanding (sweepPositive H)
    cases d <;> exact B

/-- Exact, finite classification of the predecessor-bit condition
at genuine moves opposite to the immediately preceding sweep. -/
theorem turnsLeft (q : Mode) (x : Word) :
    BeforeTurn false q x ↔
      (q=.A ∧ x.head=true ∧ read0 x.left 0=true) ∨
      (q=.B ∧ x.head=false) ∨
      (q=.C ∧ x.head=true ∧ read0 x.left 0=false) := by
  constructor
  · rintro ⟨⟨w,t,H⟩,p,b,v,E,V⟩
    cases q <;> cases b <;> cases p <;> cases hx : x.head <;>
      simp_all [instruction,direction]
  · rintro (⟨rfl,B,V⟩|⟨rfl,B⟩|⟨rfl,B,V⟩)
    · exact ⟨⟨false,.F,by rw [B]; rfl⟩,.C,false,true,rfl,V⟩
    · refine ⟨⟨true,.C,by rw [B]; rfl⟩,?_⟩
      cases C : read0 x.left 0
      · exact ⟨.D,false,false,rfl,C⟩
      · exact ⟨.A,false,true,rfl,C⟩
    · exact ⟨⟨true,.D,by rw [B]; rfl⟩,.B,true,false,rfl,V⟩

theorem turnsRight (q : Mode) (x : Word) :
    BeforeTurn true q x ↔
      (q=.A ∧ x.head=false ∧ read0 x.right 0=true) ∨
      (q=.B ∧ x.head=true ∧ read0 x.right 0=false) ∨
      (q=.C ∧ x.head=false ∧ read0 x.right 0=true) ∨
      (q=.D ∧ x.head=false ∧ read0 x.right 0=true) := by
  constructor
  · rintro ⟨⟨w,t,H⟩,p,b,v,E,V⟩
    cases q <;> cases b <;> cases p <;> cases hx : x.head <;>
      simp_all [instruction,direction]
  · rintro (⟨rfl,B,V⟩|⟨rfl,B,V⟩|⟨rfl,B,V⟩|⟨rfl,B,V⟩)
    · exact ⟨⟨true,.B,by rw [B]; rfl⟩,.F,true,true,rfl,V⟩
    · exact ⟨⟨false,.C,by rw [B]; rfl⟩,.E,true,false,rfl,V⟩
    · exact ⟨⟨true,.A,by rw [B]; rfl⟩,.B,false,true,rfl,V⟩
    · exact ⟨⟨false,.B,by rw [B]; rfl⟩,.C,true,true,rfl,V⟩

theorem haltRightZero (x : Word) (H : Landing false .F x) :
    read0 x.right 0=false := by
  obtain ⟨p,b,w,E,V⟩ := H
  cases p <;> cases b <;> simp_all [instruction,direction]

def TurnOrSeed (d : Bool) (q : Mode) (x : Word) : Prop :=
  BeforeTurn d q x ∨ (d=true ∧ q=.A ∧ x=⟨false,[],[]⟩)

private theorem active {d : Bool} {q : Mode} {x : Word}
    (H : TurnOrSeed d q x) :
    ∃ w t, instruction q x.head=some (w,direction d,t) := by
  rcases H with ⟨E,_⟩|⟨rfl,rfl,rfl⟩
  · exact E
  · exact ⟨true,.B,rfl⟩

private theorem uniqueDir {q : Mode} {b : Bool} {d e : Bool}
    (D : ∃ w t, instruction q b=some (w,direction d,t))
    (E : ∃ w t, instruction q b=some (w,direction e,t)) : d=e := by
  obtain ⟨w,t,H⟩ := D
  obtain ⟨u,v,G⟩ := E
  have K := congrArg (fun z : Bool × Int × Mode => z.2.1) (Option.some.inj (H.symm.trans G))
  cases d <;> cases e <;> simp_all [direction]

structure TurnCertificate (P : Bool → Mode → Word → Prop) where
  seed : P true .A ⟨false,[],[]⟩
  complete : ∀ d q x, TurnOrSeed d q x → P d q x →
    instruction (sweep d q x).mode (finish d q x).head≠none ∧
    P (!d) (sweep d q x).mode (finish d q x)

/-- A sufficient inductive nonhalting interface restricted to
genuine turn shapes plus the distinguished initial tape. -/
theorem nonhaltOfTurnCertificate {P : Bool → Mode → Word → Prop} (c : TurnCertificate P)
    (n : Nat) : ∃ t, ticks n blank=some t := by
  let Q : Mode → Word → Prop := fun q x => ∃ d, TurnOrSeed d q x ∧ P d q x
  have cert : Certificate Q := by
    refine ⟨⟨true,Or.inr ⟨rfl,rfl,rfl⟩,c.seed⟩,?_,?_⟩
    · rintro q x ⟨d,S,_⟩ Z
      obtain ⟨w,t,E⟩ := active S
      rw [Z] at E
      contradiction
    · rintro d q x ⟨e,S,V⟩ H
      have K := uniqueDir H (active S)
      subst e
      obtain ⟨A,B⟩ := c.complete d q x S V
      exact ⟨!d,Or.inl ((nextTurn H).resolve_left A),B⟩
  exact nonhaltOfSweepCertificate cert n

#print axioms nonhaltOfTurnCertificate

#print axioms sweepLanding
#print axioms turnsLeft
#print axioms turnsRight
#print axioms haltRightZero
end BB6.H452.TurnProvenance
