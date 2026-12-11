import F368WideGate

namespace BB6.F368.RightEnd
open BB6.F368.TwoSweep
open BB6.F368.ThinGate
open BB6.F368.WideGate (finiteRightSweep)

def End101 (s : Side) : Prop :=
  ∃ w : List Bool, s=pre (w++[true,false,true]) zeroSide

theorem endBase : End101 (P zeroSide) := ⟨[],rfl⟩

theorem endPre (w : List Bool) {s : Side} (h : End101 s) : End101 (pre w s) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨w++u,by rw [List.append_assoc]; exact (preAppend w (u++[true,false,true]) zeroSide).symm⟩

def PossibleEnd (s : Side) : Prop :=
  End101 s ∨ s=pre [false,true] zeroSide ∨ s=push true zeroSide ∨ s=zeroSide

def DelimiterEnd (s : Side) : Prop :=
  End101 s ∨ s=pre [false,true] zeroSide ∨ s=zeroSide

theorem possibleDrop (v : Bool) (R : Side) (h : PossibleEnd (pre [true,v] R)) :
    PossibleEnd R := by
  rcases h with ⟨ws,he⟩|he|he|he
  · have H : R=tail2 (pre (ws++[true,false,true]) zeroSide) := by
      exact congrArg tail2 he
    cases ws with
    | nil => exact Or.inr (Or.inr (Or.inl H))
    | cons b ws =>
      cases ws with
      | nil => exact Or.inr (Or.inl H)
      | cons c ws => exact Or.inl ⟨ws,H⟩
  · have E := congrFun he 0
    contradiction
  · exact Or.inr (Or.inr (Or.inr (congrArg tail2 he)))
  · have E := congrFun he 0
    contradiction

theorem sweepKeepsEnd {x L R n LL RR} (h : RightSweep x L R n LL RR)
    (e : PossibleEnd R) : DelimiterEnd RR := by
  induction h with
  | stop x L R =>
    rcases e with e|e|e|e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · have E := congrFun e 0
      contradiction
    · exact Or.inr (Or.inr e)
  | eat _ ih => exact ih (possibleDrop _ _ e)

theorem prependPRepairs {R : Side} (h : DelimiterEnd R) : End101 (P R) := by
  rcases h with h|rfl|rfl
  · exact endPre [true,false,true] h
  · exact ⟨[true,false],rfl⟩
  · exact endBase

theorem leftKeepsEnd {L R n c} (h : LeftSweep L R n c)
    (e : (L 0=false ∧ DelimiterEnd R) ∨ (Ready R ∧ End101 R)) :
    (c.q=.d ∧ c.bit=true) ∨
    (∃ j x L' R', zrun j c=some (a x L' (P R')) ∧ End101 (P R')) := by
  induction h with
  | hit => exact Or.inl ⟨rfl,rfl⟩
  | returnF b L R =>
    exact Or.inr ⟨0,b,L,R,rfl,prependPRepairs (e.elim And.right (fun h => Or.inl h.2))⟩
  | returnB L R =>
    rcases e with h|⟨rd,en⟩
    · exact False.elim (Bool.noConfusion h.1)
    · rcases rd with ⟨T,rfl⟩|⟨T,rfl⟩
      · exact Or.inr ⟨7,false,L,pre [false,true] T,bConnector _ _,endPre [true,false] en⟩
      · exact Or.inr ⟨0,true,push false L,push true T,rfl,endPre [true] en⟩
  | consume010 _ ih =>
    exact ih (Or.inr ⟨Or.inl ⟨_,rfl⟩,prependPRepairs (e.elim And.right (fun h => Or.inl h.2))⟩)
  | consume10 b _ ih =>
    rcases e with h|⟨_,en⟩
    · exact False.elim (Bool.noConfusion h.1)
    · exact ih (Or.inr ⟨Or.inr ⟨_,rfl⟩,endPre [false,true,true] en⟩)

theorem outerEndStep {x L R n LL RR m c}
    (hR : RightSweep x L R n LL RR) (hL : LeftSweep LL RR m c)
    (en : End101 R) (pr : Prefix101 R) (fl : FiniteSide L) :
    (∃ k, 0<k ∧ zrun k (a x L R)=some c ∧ c.q=.d ∧ c.bit=true) ∨
    (∃ k y L' R', 0<k ∧ zrun k (a x L R)=some (a y L' (P R')) ∧ End101 (P R')) := by
  have rex := rightSweepSound hR
  have lex := leftSweepSound hL
  have E := sweepKeepsEnd hR (Or.inl en)
  have h0 : R 0=true := by obtain ⟨T,rfl⟩ := pr; rfl
  obtain ⟨_,h0,hn⟩ := rightSweepProperties hR fl (Or.inr h0)
  rcases leftKeepsEnd hL (Or.inl ⟨h0,E⟩) with ⟨q,b⟩|⟨j,y,L',R',jj,en'⟩
  · exact Or.inl ⟨n+m,by omega,by rw [zrunAdd,rex,Option.bind_some]; exact lex,q,b⟩
  · exact Or.inr ⟨n+m+j,y,L',R',by omega,by
      rw [zrunAdd,zrunAdd,rex,Option.bind_some,lex,Option.bind_some]; exact jj,en'⟩

private theorem leftFiniteBound (m : Nat) (L R : Side) (f : ∀ i≥m, L i=false) :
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
    conv in LeftSweep zeroSide _ _ _ => rw [H]
    exact ⟨_,_,.returnF _ _ _⟩
  | succ m ih =>
    have E := split3 L
    cases h0:L 0 <;> cases h1:L 1 <;> cases h2:L 2 <;> rw [h0,h1,h2] at E <;> rw [E]
    · exact ⟨_,_,.returnF _ _ _⟩
    · exact ⟨_,_,.returnF _ _ _⟩
    · obtain ⟨n,c,h⟩ := ih (tail3 L) (P R) (by intro i hi; exact f (i+3) (by omega))
      exact ⟨_,_,.consume010 h⟩
    · exact ⟨_,_,.hit _ _⟩
    · obtain ⟨n,c,h⟩ := ih (tail3 L) (Q R) (by intro i hi; exact f (i+3) (by omega))
      exact ⟨_,_,.consume10 false h⟩
    · obtain ⟨n,c,h⟩ := ih (tail3 L) (Q R) (by intro i hi; exact f (i+3) (by omega))
      exact ⟨_,_,.consume10 true h⟩
    · exact ⟨_,_,.returnB (push false (tail3 L)) R⟩
    · exact ⟨_,_,.returnB (push true (tail3 L)) R⟩

/-- A genuine blank-root invariant on the far right, with an explicit
stop alternative. This does not claim the alternative is impossible. -/
theorem outerEndTotal (x : Bool) (L R : Side) (fl : FiniteSide L)
    (fr : FiniteSide R) (pr : Prefix101 R) (en : End101 R) :
    (∃ k c, 0<k ∧ zrun k (a x L R)=some c ∧ c.q=.d ∧ c.bit=true) ∨
    (∃ k y L' R', 0<k ∧ zrun k (a x L R)=some (a y L' (P R')) ∧
      End101 (P R') ∧ FiniteSide L' ∧ FiniteSide (P R')) := by
  obtain ⟨m,f⟩ := fr
  obtain ⟨n,LL,RR,hR⟩ := finiteRightSweep m x L R f
  have B : R 0=true := by obtain ⟨T,rfl⟩ := pr; rfl
  obtain ⟨⟨j,hj⟩,_,_⟩ := rightSweepProperties hR fl (Or.inr B)
  obtain ⟨m,c,hL⟩ := leftFiniteBound j LL RR hj
  rcases outerEndStep hR hL en pr fl with ⟨k,p,h,H⟩|⟨k,y,L',R',p,h,H⟩
  · exact Or.inl ⟨k,c,p,h,H⟩
  · exact Or.inr ⟨k,y,L',R',p,h,H,finiteRuns fl ⟨_,f⟩ h⟩

#print axioms outerEndTotal
theorem blankEnd101 :
    zrun 7 (readRaw BB6.F368.RawFour.blank)=some (a false zeroSide (P zeroSide)) ∧ End101 (P zeroSide) :=
  ⟨blankSeven,endBase⟩

#print axioms outerEndStep
#print axioms blankEnd101
end BB6.F368.RightEnd
