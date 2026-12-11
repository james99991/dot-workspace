import F321ShortBlocks

namespace BB6.F321.PreparedWords

/-- Identify the actual reset branches rather than just the
new counter d=1 or 2 (a Far branch can also produce these). -/
def IsReset (a d : Nat) : Prop := a=d ∨ (a<d ∧ d≤3*a)

theorem stepKind {a d b e} (h : step a d=some (b,e)) :
    IsReset a d ∨ ∃ k, Edge k a d b e := by
  unfold step at h
  split at h
  · simp only [Option.some.injEq,Prod.mk.injEq] at h
    exact Or.inr ⟨.high,by rename_i g; exact ⟨g,h.1.symm,h.2.symm⟩⟩
  · split at h
    · contradiction
    · split at h
      · exact Or.inl (Or.inl (by assumption))
      · split at h
        · simp only [Option.some.injEq,Prod.mk.injEq] at h
          exact Or.inr ⟨.far,by rename_i g; exact ⟨g,h.1.symm,h.2.symm⟩⟩
        · exact Or.inl (Or.inr ⟨by omega,by omega⟩)

inductive Trail : List Link → Nat → Nat → Nat → Nat → Prop
  | none {a d} : Trail [] a d a d
  | next {k w a d x y b e} : Edge k a d x y → Trail w x y b e →
      Trail (k::w) a d b e

theorem trailSnoc {w a d b e x y k} (t : Trail w a d b e) (h : Edge k b e x y) :
    Trail (w++[k]) a d x y := by
  induction t with
  | none => exact .next h .none
  | next g _ ih => exact .next g (ih h)

theorem trailEnd {w a d b e} (t : Trail w a d b e) (hb : b=e+1) :
    Terminal w a d := by
  induction t with
  | none => rw [hb]; exact .nil
  | next g _ ih => exact .cons g (ih hb)

def HasLastReset (b e : Nat) : Prop :=
  ∃ x y a d w, CounterReach x y ∧ IsReset x y ∧
    step x y=some (a,d) ∧ Trail w a d b e

theorem rootOrLastReset {b e} (r : CounterReach b e) :
    (b=1 ∧ e=1) ∨ HasLastReset b e := by
  induction r with
  | root => exact Or.inl ⟨rfl,rfl⟩
  | @next a d b e h S ih =>
    rcases stepKind S with reset|⟨k,edge⟩
    · exact Or.inr ⟨a,d,b,e,[],h,reset,S,.none⟩
    · rcases ih with ⟨rfl,rfl⟩|⟨x,y,p,q,w,pre,reset,ed,tr⟩
      · cases k <;> simp [Edge,H,F] at edge
      · exact Or.inr ⟨x,y,p,q,w++[k],pre,reset,ed,trailSnoc tr edge⟩

/-- Any authentic stop must follow a reset and at least eleven
consecutive guarded H/F moves after that reset. -/
theorem everyAuthenticStopHasLongSuffix (covered : allCovered 10 []=true)
    {e : Nat} (r : CounterReach (e+1) e) :
    ∃ x y a d w, CounterReach x y ∧ IsReset x y ∧
      step x y=some (a,d) ∧ 11≤w.length ∧ Trail w a d (e+1) e := by
  rcases rootOrLastReset r with ⟨h,g⟩|⟨x,y,a,d,w,rr,rs,st,tr⟩
  · omega
  · have T := trailEnd tr rfl
    have L : 11≤w.length := by
      by_cases sh : w.length≤10
      · obtain ⟨phase,shape⟩ := resetImageShape st rs
        exact False.elim (noShortBlockFromListedReset covered T sh phase shape (.next rr st))
      · omega
    exact ⟨x,y,a,d,w,rr,rs,st,L,tr⟩

#print axioms everyAuthenticStopHasLongSuffix
end BB6.F321.PreparedWords
