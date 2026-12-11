import F368NearSeam

namespace BB6.F368.CleanSeam
open BB6.F368.TwoSweep
open BB6.F368.ThinGate
open BB6.F368.FusedBoundary
open BB6.F368.ShortestRich
open BB6.F368.LeftProvenance (Has11 AdjAt preIndex depositFold depositOrigin)
open BB6.F368.NearSeam (feedAdd shift)
open BB6.F368.FirstExit (FirstCut)
open BB6.F368.RightLanguage (Lang)
open BB6.F368.WideGate (pairDigits)

def Bank (x : Bool) (vs : List Bool) (L : Side) : Side := pre (deposition x vs) L

/-- Only head-zero old-left seams can introduce an adjacency. Before
one is ever introduced there are just two possible alarms: leaving
before the last deposited bit, or D1 upon reading the first old bit. -/
def SeamGuard (x : Bool) (L R : Side) : Prop :=
  ∀ vs D, R=pre (rightWords vs) (push false D) →
    x=false → L 0=true →
    feed ((deposition x vs).length-1) (.start .qp) (Bank x vs L)≠.exit ∧
    feed ((deposition x vs).length+1) (.start .qp) (Bank x vs L)≠.hit

theorem noD1AfterClean (s : Scan) (L : Side) (h : ¬ Has11 L)
    (live : s≠.hit) (pending : s=.zo → L 0=false) (n : Nat) :
    feed n s L≠.hit := by
  induction n generalizing s L with
  | zero => exact live
  | succ n ih =>
    change feed n (readBit s (L 0)) (pop L)≠.hit
    apply ih
    · rintro ⟨i,a,b⟩
      exact h ⟨i+1,a,b⟩
    · cases z : L 0 <;> cases s <;> (try (rename_i m; cases m)) <;>
        simp_all [readBit]
    · intro p
      have b : L 0=true := by
        cases e : L 0
        · rw [e] at p
          cases s <;> (try (rename_i m; cases m)) <;> cases p
        · rfl
      cases z : L 1
      · exact z
      · exact False.elim (h ⟨0,b,z⟩)

private theorem beforeOfLaterNoHit (s : Scan) (L : Side) {m n : Nat}
    (lt : m≤n) (no : feed n s L≠.hit) : feed m s L≠.hit := by
  intro hit
  apply no
  rw [show n=m+(n-m) by omega,feedAdd,hit,feedHit]

private theorem bankScanSafe (x : Bool) (vs : List Bool) :
    PairSafe ((deposition x vs).foldl readBit (.start .qp)) := by
  rw [depositFold]
  exact pairSafeFold _ _ trivial

private theorem bankOneNotPending (vs : List Bool) :
    (deposition true vs).foldl readBit (.start .qp)≠.zo := by
  cases vs with
  | nil => intro a; cases a
  | cons v vs =>
    rw [deposition,List.foldl_append]
    generalize (deposition v vs).foldl readBit (.start .qp)=s
    cases s <;> (try (rename_i m; cases m)) <;> decide

theorem cleanGuardNoBankHit {x : Bool} {L R : Side}
    (clean : ¬Has11 L) (safe : SeamGuard x L R) : ¬BankHit x L R := by
  rintro ⟨vs,D,rr,n,hit⟩
  let w := deposition x vs
  let s := w.foldl readBit (.start .qp)
  have nonhit : s≠.hit := pairSafeNotHit (bankScanSafe x vs)
  suffices clear : ∀ n, feed n (.start .qp) (Bank x vs L)≠.hit by exact clear n hit
  intro n
  by_cases b : w.length≤n
  · have eq : n=w.length+(n-w.length) := by omega
    rw [eq]
    change feed (w.length+(n-w.length)) (.start .qp) (pre w L)≠.hit
    rw [feedPrefix]
    change feed (n-w.length) s L≠.hit
    cases hx : x
    · cases hl : L 0
      · exact noD1AfterClean s L clean nonhit (fun _ => hl) _
      · have guard := (safe vs D rr hx hl).2
        have g : readBit s (L 0)≠.hit := by
          change feed (w.length+1) (.start .qp) (pre w L)≠.hit at guard
          rw [feedPrefix] at guard
          exact guard
        cases j : n-w.length with
        | zero => exact nonhit
        | succ k =>
          change feed k (readBit s (L 0)) (pop L)≠.hit
          refine noD1AfterClean _ _ ?_ g ?_ k
          · rintro ⟨i,a,b⟩; exact clean ⟨i+1,a,b⟩
          · intro _
            cases z : L 1
            · exact z
            · exact False.elim (clean ⟨0,hl,z⟩)
    · have h : s≠.zo := by
        change (deposition x vs).foldl readBit (.start .qp)≠.zo
        rw [hx]
        exact bankOneNotPending vs
      exact noD1AfterClean s L clean nonhit (fun p => False.elim (h p)) _
  · apply beforeOfLaterNoHit _ _ (by omega : n≤w.length)
    change feed w.length (.start .qp) (pre w L)≠.hit
    have H := feedPrefix w (.start .qp) L 0
    rw [Nat.add_zero] at H
    rw [H]
    exact nonhit

theorem cleanGuardNoBirth {x : Bool} {L R U : Side}
    (clean : ¬Has11 L) (safe : SeamGuard x L R) (cut : RawCut x L R U) : ¬Has11 U := by
  obtain ⟨vs,D,T,rr,boot,w,W,hw,e,shape,done,live⟩ := cut
  rintro ⟨j,a,b⟩
  obtain ⟨i,h⟩ : ∃ i, AdjAt W i := by
    rcases shape with rfl|rfl
    · exact ⟨j,a,b⟩
    · cases j with
      | zero => cases a
      | succ j => exact ⟨j,a,b⟩
  have H : AdjAt (Bank x vs L) (w.length+i) := by
    change AdjAt (pre (deposition x vs) L) (w.length+i)
    rw [e]
    exact ⟨by rw [preIndex]; exact h.1,by
      rw [show w.length+i+1=w.length+(i+1) by omega,preIndex]; exact h.2⟩
  rcases depositOrigin x vs L (w.length+i) H with ⟨j,_,adj⟩|⟨eq,hx,hl⟩
  · exact clean ⟨j,adj⟩
  · apply (safe vs D rr hx hl).1
    change feed w.length (.start .qp) (Bank x vs L)=.exit at done
    rw [show (deposition x vs).length-1=w.length+i by omega,feedAdd,done,feedExit]

/-- At a clean qualified boundary satisfying the seam guard, the
machine must make a positive exact return and retain the clean left. -/
theorem cleanGuardReturn (x : Bool) (L R : Side) (tag : LongTag x L R)
    (fl : FiniteSide L) (fr : FiniteSide R) (pr : Prefix101 R) (hr : Lang R)
    (clean : ¬Has11 L) (safe : SeamGuard x L R) :
    ∃ n c, 0<n ∧ zrun n (a x L R)=some c ∧ Qualified c ∧ ¬Has11 c.l ∧ RawCut x L R c.l := by
  rcases qualifiedCutNext x L R tag fl fr pr hr with ⟨_,bad⟩|⟨n,c,p,e,h,cut⟩
  · exact False.elim (cleanGuardNoBankHit clean safe bad)
  · exact ⟨n,c,p,e,h,cleanGuardNoBirth clean safe cut,cut⟩

open BB6.F368.FusedFlatRank (firstRich firstRichAt28)

/-- Sufficient certificate at the real blank-rooted rich seed. The
remaining all-time obligation is a family closed under clean
successful cuts and avoiding the two seam alarms, not a replay cap. -/
structure CleanCertificate (F : Zip → Prop) : Prop where
  seed : F firstRich
  qualified : ∀ c, F c → Qualified c
  clean : ∀ c, F c → ¬Has11 c.l
  avoids : ∀ c, F c → SeamGuard c.bit c.l c.r
  retained : ∀ c d n, F c → 0<n → zrun n c=some d →
    Qualified d → ¬Has11 d.l → RawCut c.bit c.l c.r d.l → F d

theorem blankDefinedOfCleanCertificate (F : Zip → Prop) (h : CleanCertificate F) (n : Nat) :
    ∃ c, BB6.F368.RawFour.run n BB6.F368.RawFour.blank=some c := by
  have next : ∀ c, F c → ∃ k d, 0<k ∧ zrun k c=some d ∧ F d := by
    intro c inF
    have Q := h.qualified c inF
    have tag := qualifiedLong Q
    have ok := h.avoids c inF
    have clean := h.clean c inF
    obtain ⟨exit,hr,fl,fr,_,_⟩ := Q
    have pref := exitPrefix exit
    cases c with
    | mk q x L R =>
      have E : q=.a := (exitTag exit).1
      subst q
      obtain ⟨k,d,p,e,Qd,cD,cut⟩ := cleanGuardReturn x L R tag fl fr pref hr clean ok
      exact ⟨k,d,p,e,h.retained _ _ _ inF p e Qd cD cut⟩
  have Z : ∃ t, zrun n (readRaw BB6.F368.RawFour.blank)=some t := by
    by_cases q : n≤28
    · have h28 := firstRichAt28
      rw [show 28=n+(28-n) by omega,zrunAdd] at h28
      cases h' : zrun n (readRaw BB6.F368.RawFour.blank) with
      | none => simp [h'] at h28
      | some v => exact ⟨v,rfl⟩
    · obtain ⟨v,k⟩ := familyDefined F next h.seed (n-28)
      refine ⟨v,?_⟩
      rw [show n=28+(n-28) by omega,zrunAdd,firstRichAt28,Option.bind_some]
      exact k
  obtain ⟨t,Z⟩ := Z
  rw [zrunRefines] at Z
  cases e : BB6.F368.RawFour.run n BB6.F368.RawFour.blank with
  | none => simp [e] at Z
  | some c => exact ⟨c,rfl⟩

#print axioms blankDefinedOfCleanCertificate
#print axioms cleanGuardNoBankHit
#print axioms cleanGuardNoBirth
#print axioms cleanGuardReturn
end BB6.F368.CleanSeam
