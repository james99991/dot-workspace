import F368CleanBP
import F368PumpedSeam
import F368CleanSeam

/- Literal old-left provenance of the seam halt. A clean
old left cannot produce a boundary with this first-read
halt, even though its actual return may introduce an
interior left pair. -/
namespace BB6.F368.CleanSeamShield
open BB6.F368.TwoSweep
open BB6.F368.ThinGate
open BB6.F368.BufferedStep
open BB6.F368.BufferedWire
open BB6.F368.CanonicalPath
open BB6.F368.CodeWords
open BB6.F368.CleanBP
open BB6.F368.BufferedEpisode
open BB6.F368.ReverseSweep (alignment)
open BB6.F368.PhysicalPath (rightInput rightInputSide splitSnoc normalizedDatum)
open BB6.F368.AuthenticAllowed
open BB6.F368.LeftProvenance (Has11 depositFold)
open BB6.F368.RightLanguage (Lang)
open BB6.F368.WideGate (pairDigits prefixRejectsSeam)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- The buffered classifier halts on the *first old-left read*.
The current left is not required to be clean. The paired bank
itself has not entered the absorbing hit. -/
def FirstOldSeam (c : Zip) : Prop :=
  c.bit=false ∧ c.l 0=true ∧ ∃ vs D,
    c.r=pre (rightWords vs) (push false D) ∧
    (deposition false vs).foldl readBit (.start .qp)=.zo

private theorem fQPDigits {vs : List Bool} {D T : Side}
    (H : P (Q (P T))=pre (rightWords vs) (push false D)) :
    ∃ b rest, vs=false::false::true::b::rest := by
  cases vs with
  | nil => have E := congrFun H 0; contradiction
  | cons a vs =>
    have A : false=a := congrFun H 1
    subst a
    cases vs with
    | nil => have E := congrFun H 2; contradiction
    | cons b vs =>
      have B : false=b := congrFun H 3
      subst b
      cases vs with
      | nil => have E := congrFun H 4; contradiction
      | cons c vs =>
        have C : true=c := congrFun H 5
        subst c
        cases vs with
        | nil => have E := congrFun H 6; contradiction
        | cons d vs => exact ⟨d,vs,rfl⟩

private theorem safeFQP (x : Bool) (L T : Side) :
    ¬ FirstOldSeam (a x L (P (Q (P T)))) := by
  rintro ⟨_,_,vs,D,R,B⟩
  obtain ⟨b,rest,rfl⟩ := fQPDigits R
  rw [depositFold] at B
  have E : pairDigits false (false::false::true::b::rest)=
      pairDigits b rest++[false,true,true,true] := by
    simp only [pairDigits,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  rw [E,List.foldl_append] at B
  exact prefixRejectsSeam (pairSafeFold _ (.start .qp) trivial) B

private theorem safeFQQ (x : Bool) (L T : Side) :
    ¬ FirstOldSeam (a x L (P (Q (Q T)))) := by
  rintro ⟨_,_,vs,D,R,B⟩
  have E : P (Q (Q T))=pre (rightWords [false,false,true]) (push false (pre [true,true] T)) := rfl
  have V := (alignment (R.symm.trans E)).1
  subst vs
  contradiction

theorem shapeNoSeam (x : Bool) (L R : Side) (H : SeamFreeShape (a x L R)) :
    ¬ FirstOldSeam (a x L R) := by
  rcases H with B|B|⟨T,E⟩|⟨T,E⟩
  · intro G
    exact Bool.noConfusion (B.symm.trans G.1)
  · intro G
    exact Bool.noConfusion (B.symm.trans G.2.1)
  · change R=P (Q (P T)) at E
    subst R
    exact safeFQP _ _ _
  · change R=P (Q (Q T)) at E
    subst R
    exact safeFQQ _ _ _

def OldBankHit (x : Bool) (L R : Side) : Prop :=
  ∃ vs D, R=pre (rightWords vs) (push false D) ∧
    Accepts (.start .qp) (pre (deposition x vs) L)

private theorem trueHeadNeverZo (vs : List Bool) :
    (deposition true vs).foldl readBit (.start .qp)≠.zo := by
  cases vs with
  | nil => intro H; cases H
  | cons v vs =>
    rw [deposition,List.foldl_append]
    generalize (deposition v vs).foldl readBit (.start .qp)=s
    cases s <;> (try (rename_i m; cases m)) <;> decide

theorem cleanNoSeamNoBankHit (x : Bool) (L R : Side)
    (clean : ¬ Has11 L) (safe : ¬FirstOldSeam (a x L R)) :
    ¬ OldBankHit x L R := by
  rintro ⟨ds,D,form,n,hit⟩
  let w := deposition x ds
  let s := w.foldl readBit (.start .qp)
  have noHit : s≠.hit := by
    change (deposition x ds).foldl readBit (.start .qp)≠.hit
    rw [depositFold]
    exact pairSafeNotHit (pairSafeFold _ (.start .qp) trivial)
  have next : s=.zo → L 0=false := by
    intro E
    cases x with
    | true => exact False.elim (trueHeadNeverZo ds E)
    | false =>
      cases H : L 0
      · rfl
      · exact False.elim (safe ⟨rfl,H,ds,D,form,E⟩)
  by_cases H : w.length≤n
  · have eq : n=w.length+(n-w.length) := by omega
    change feed n (.start .qp) (pre w L)=.hit at hit
    rw [eq,feedPrefix] at hit
    exact BB6.F368.CleanSeam.noD1AfterClean s L clean noHit next _ hit
  · have hm : w.length=n+(w.length-n) := by omega
    have X : feed (w.length+0) (.start .qp) (pre w L)≠.hit := by
      rw [feedPrefix]
      exact noHit
    apply X
    rw [Nat.add_zero,hm,BB6.F368.NearSeam.feedAdd,hit,feedHit]

/-- This reproduces the certified whole-episode bridge, but its
literal endpoint carries the stronger no-first-old-seam fact
when the input's old left was clean. -/
theorem physicalPathsCleanSource (x v : Bool) (ell vs ts : List Bool)
    (pr : Prefix101 (pre (inputRight vs v ts) zeroSide))
    (hr : Lang (pre (inputRight vs v ts) zeroSide))
    (clean : ¬ Has11 (pre ell zeroSide)) :
    (∃ n J K, 0<n ∧ zrun n (a x (pre ell zeroSide) (pre (inputRight vs v ts) zeroSide))=
      some (d1 J K) ∧ OldBankHit x (pre ell zeroSide) (pre (inputRight vs v ts) zeroSide)) ∨
    (∃ (n : Nat) (h : Bool) (lo ro : List Bool), 0<n ∧
      zrun n (a x (pre ell zeroSide) (pre (inputRight vs v ts) zeroSide))=
        some (a h (pre lo zeroSide) (pre ro zeroSide)) ∧
      sees (encode x ell (inputRight vs v ts)) (encode h lo ro) ∧
      Lang (pre ro zeroSide) ∧ Prefix101 (pre ro zeroSide) ∧
      ¬ FirstOldSeam (a h (pre lo zeroSide) (pre ro zeroSide))) := by
  rw [inputSide] at pr hr
  obtain ⟨vb,ds,T,cs,A,rank,boot,Z,E,Frame⟩ := literalBufferedEpisode x ell
    (pre (rightInput vs v ts) zeroSide) (preFinite _) pr hr
  rw [rightInputSide] at A
  obtain ⟨eq,S⟩ := alignment A
  obtain ⟨dv,vv⟩ := splitSnoc eq
  subst ds
  subst vb
  subst T
  let c := stream .p .e (cs++ell++List.replicate 12 false)
  change zrun (2*(vs.length+1)+(if v then 2 else 4)+3+c.clock)
    (a x (pre ell zeroSide) (pre (rightInput vs v ts) zeroSide))=
    some (c.endpoint zeroSide (push false (pre ts zeroSide))) at Z
  change c.control=.hit ∨ c.control=.exit at E
  change BufferedFrame.Trace.frame c (push false (pre ts zeroSide)) at Frame
  have M : ResultMatch c (BufferedWire.run .start
      (ReverseSweep.bank x vs++ell++List.replicate 12 false)) := by
    rw [boot,List.append_assoc,List.append_assoc,runBoot]
    simpa only [c,List.append_assoc] using runActive .p .e (cs++(ell++List.replicate 12 false))
  have safe := cleanBootSafe x vs cs ell boot (by rw [dropPad]; exact clean)
  have noSeamForm := streamSafe .p .e (cs++ell++List.replicate 12 false)
    (push false (pre ts zeroSide)) trivial safe
  change DoneSafe c (push false (pre ts zeroSide)) at noSeamForm
  have nz : 0<2*(vs.length+1)+(if v then 2 else 4)+3+c.clock := by omega
  rw [←inputSide] at Z
  cases C : c with
  | openRun k t p w =>
    rw [C,Trace.control] at E
    cases t <;> cases p <;> rcases E with H|H <;> contradiction
  | stopRun k l wr =>
    rw [C] at nz Z
    refine Or.inl ⟨_,_,_,nz,Z,vs++[v],pre ts zeroSide,?_,?_⟩
    · rw [inputSide,rightInputSide]
    · rw [ReverseSweep.depositionSnoc]
      let full := ReverseSweep.bank x vs++ell++List.replicate 12 false
      have V : pre full zeroSide=pre (ReverseSweep.bank x vs) (pre ell zeroSide) := by
        dsimp only [full]
        rw [List.append_assoc,preAppend,dropPad]
      refine ⟨full.length,?_⟩
      rw [←V,←Nat.add_zero full.length,feedPrefix]
      change full.foldl readBit (.start .qp)=.hit
      have SC := streamControl .p .e (cs++ell++List.replicate 12 false)
      change c.control=_ at SC
      rw [C] at SC
      -- Spell out the real input prefix once; the initial 010 starts P.
      change (ReverseSweep.bank x vs++ell++List.replicate 12 false).foldl readBit (.start .qp)=.hit
      rw [boot,List.append_assoc,List.append_assoc,List.foldl_append]
      change (cs++(ell++List.replicate 12 false)).foldl readBit (.start .p)=.hit
      simpa only [Trace.control,List.append_assoc,BufferedStep.control,Top.mode] using SC.symm
  | doneRun k h lo wr =>
    rw [C] at M Frame noSeamForm nz Z
    have W : BufferedWire.run .start (ReverseSweep.bank x vs++ell++List.replicate 12 false)=
        (.copy,bits wr++[2,bit h]++bits lo) := M
    have e : ReverseSweep.bank x vs=SymbolicPath.virtuals vs.reverse++SymbolicOuter.virtual x := rfl
    rw [e] at W
    obtain ⟨nonempty,last⟩ := normalizedDatum _ _ _ pr
    refine Or.inr ⟨_,h,lo,outputRight v ts wr,nz,?_,pathsFromBank _ _ _ _ _ _ _ _ nonempty last W,?_,?_,?_⟩
    · rw [outputSide]; exact Z
    · rw [outputSide]; exact Frame.1
    · rw [outputSide]; exact Frame.2
    · rw [outputSide]; exact shapeNoSeam _ _ _ noSeamForm

/-- A successful literal episode starting from a clean allowed
anchor cannot return to a first-old-left-bit stopping anchor.
This is exhaustive over the full seam case, not just a ribbon. -/
theorem nextCleanAnchorNoFirstOldSeam {c : Zip} (H : Anchor c) (clean : ¬Has11 c.l) :
    (∃ n J K, 0<n ∧ zrun n c=some (d1 J K)) ∨
    (∃ n d, 0<n ∧ zrun n c=some d ∧ Anchor d ∧ ¬ FirstOldSeam d) := by
  obtain ⟨x,ell,rho,rfl,A,pr,lang⟩ := H
  obtain ⟨vs,v,ts,rfl⟩ := canonicalInputSplit rho (acceptedCanonicalRight A) pr lang
  rcases physicalPathsCleanSource x v ell vs ts pr lang clean with stop|ret
  · obtain ⟨n,J,K,N,Z,_⟩ := stop
    exact Or.inl ⟨n,J,K,N,Z⟩
  · obtain ⟨n,h,lo,ro,N,Z,S,langOut,prOut,NS⟩ := ret
    obtain ⟨i,j,u,U,AU⟩ := wordsClosed S (encodeAlpha _ _ _) (encodeAlpha _ _ _) A
    obtain ⟨lc,rc,E,L,R⟩ := removePadding h lo ro i j u U (acceptedHasHead AU)
    rw [E] at AU
    refine Or.inr ⟨n,_,N,Z,⟨h,lc,rc,?_,AU,prOut,langOut⟩,NS⟩
    rw [L,R]

/-- A clean allowed boundary already protected against the seam
cannot halt in its next episode. Its next boundary is still
protected against the seam; only the clean-old-left obligation
can be lost at that return. -/
theorem cleanShieldPositiveReturn {c : Zip} (H : Anchor c) (clean : ¬Has11 c.l)
    (shield : ¬FirstOldSeam c) :
    ∃ n d, 0<n ∧ zrun n c=some d ∧ Anchor d ∧ ¬ FirstOldSeam d := by
  obtain ⟨x,ell,rho,rfl,A,pr,lang⟩ := H
  obtain ⟨vs,v,ts,rfl⟩ := canonicalInputSplit rho (acceptedCanonicalRight A) pr lang
  rcases physicalPathsCleanSource x v ell vs ts pr lang clean with stop|ret
  · obtain ⟨_,_,_,_,_,H⟩ := stop
    exact False.elim (cleanNoSeamNoBankHit x _ _ clean shield H)
  · obtain ⟨n,h,lo,ro,N,Z,S,langOut,prOut,NS⟩ := ret
    obtain ⟨i,j,u,U,AU⟩ := wordsClosed S (encodeAlpha _ _ _) (encodeAlpha _ _ _) A
    obtain ⟨lc,rc,E,L,R⟩ := removePadding h lo ro i j u U (acceptedHasHead AU)
    rw [E] at AU
    refine ⟨n,_,N,Z,⟨h,lc,rc,?_,AU,prOut,langOut⟩,NS⟩
    rw [L,R]

#print axioms cleanNoSeamNoBankHit
#print axioms cleanShieldPositiveReturn
#print axioms shapeNoSeam
#print axioms physicalPathsCleanSource
#print axioms nextCleanAnchorNoFirstOldSeam
/-- If the literal blank run ever reaches D1, it has a reachable
allowed anchor with an old-left adjacent pair. The exact seven
primitive moves of the root are included. Thus the outstanding
nonhalting obligation can be stated as excluding the first dirty
anchor, rather than separately excluding every seam stop. -/
theorem haltRequiresReachableDirty
    (hit : ∃ n J K, zrun n (readRaw BB6.F368.RawFour.blank)=some (d1 J K)) :
    ∃ t c, zrun t (readRaw BB6.F368.RawFour.blank)=some c ∧ Anchor c ∧ Has11 c.l := by
  by_cases birth : ∃ t c, zrun t (readRaw BB6.F368.RawFour.blank)=some c ∧ Anchor c ∧ Has11 c.l
  · exact birth
  · exfalso
    let seed := a false zeroSide (P zeroSide)
    let F := fun c : Zip => Anchor c ∧ ¬FirstOldSeam c ∧
      ∃ t, zrun t (readRaw BB6.F368.RawFour.blank)=some c
    have root : F seed := by
      refine ⟨seedAnchor,?_,7,blankSeven⟩
      intro G
      exact Bool.noConfusion G.2.1
    have closed : ∀ c, F c → ∃ k d, 0<k ∧ zrun k c=some d ∧ F d := by
      intro c H
      obtain ⟨A,S,t,T⟩ := H
      have clean : ¬ Has11 c.l := fun D => birth ⟨t,c,T,A,D⟩
      obtain ⟨k,d,kw,Z,B,U⟩ := cleanShieldPositiveReturn A clean S
      exact ⟨k,d,kw,Z,B,U,t+k,by rw [zrunAdd,T,Option.bind_some]; exact Z⟩
    obtain ⟨n,J,K,N⟩ := hit
    obtain ⟨d,D⟩ := BB6.F368.FusedBoundary.familyDefined F closed root (n+1)
    have E : zrun (n+8) (readRaw BB6.F368.RawFour.blank)=some d := by
      rw [show n+8=7+(n+1) by omega,zrunAdd,blankSeven,Option.bind_some]
      exact D
    rw [zrunAdd,N,Option.bind_some] at E
    contradiction

#print axioms haltRequiresReachableDirty
def Shielded (c : Zip) : Prop :=
  Anchor c ∧ ¬Has11 c.l ∧ ¬FirstOldSeam c

inductive CleanTrail : Nat → Zip → Prop
  | seed : CleanTrail 0 (a false zeroSide (P zeroSide))
  | next {m k : Nat} {c d : Zip} :
      CleanTrail m c → 0<k → zrun k c=some d → Shielded d → CleanTrail (m+1) d

theorem cleanTrailShielded {m : Nat} {c : Zip} (H : CleanTrail m c) :
    Shielded c := by
  cases H with
  | seed =>
    refine ⟨seedAnchor,?_,?_⟩
    · rintro ⟨i,H,_⟩
      contradiction
    · intro G
      exact Bool.noConfusion G.2.1
  | next _ _ _ S => exact S

theorem cleanTrailRooted {m : Nat} {c : Zip} (H : CleanTrail m c) :
    ∃ t, m+7≤t ∧ zrun t (readRaw BB6.F368.RawFour.blank)=some c := by
  induction H with
  | seed => exact ⟨7,by decide,blankSeven⟩
  | @next m k c d T kn Z DS ih =>
    obtain ⟨t,A,B⟩ := ih
    exact ⟨t+k,by omega,by rw [zrunAdd,B,Option.bind_some]; exact Z⟩

/-- This witness ends a trail selected from the exact seven-step
blank root: every earlier retained boundary was clean and free
of the seam; the last proved successful episode gives a first
dirty allowed boundary, itself still seam-free. -/
def FirstDirty : Prop :=
  ∃ (m k : Nat) (c d : Zip), CleanTrail m c ∧ 0<k ∧ zrun k c=some d ∧
    Anchor d ∧ ¬FirstOldSeam d ∧ Has11 d.l

theorem cleanTrailOrFirstDirty (m : Nat) :
    FirstDirty ∨ ∃ c, CleanTrail m c := by
  induction m with
  | zero => exact Or.inr ⟨_,CleanTrail.seed⟩
  | succ m ih =>
    rcases ih with H|⟨c,C⟩
    · exact Or.inl H
    · obtain ⟨A,B,S⟩ := cleanTrailShielded C
      obtain ⟨k,d,kw,Z,D,N⟩ := cleanShieldPositiveReturn A B S
      by_cases W : Has11 d.l
      · exact Or.inl ⟨m,k,c,d,C,kw,Z,D,N,W⟩
      · exact Or.inr ⟨d,.next C kw Z ⟨D,W,N⟩⟩

/-- Literal blank halting requires a first dirty allowed anchor
along a positive-time clean shield trail. This reduces the
outstanding proof to the first birth, not every possible tail
of a prepared stopping tape. -/
theorem haltRequiresFirstDirty
    (hit : ∃ n J K, zrun n (readRaw BB6.F368.RawFour.blank)=some (d1 J K)) : FirstDirty := by
  obtain ⟨n,J,K,N⟩ := hit
  rcases cleanTrailOrFirstDirty (n+1) with H|⟨c,C⟩
  · exact H
  · obtain ⟨t,B,T⟩ := cleanTrailRooted C
    have eq : t=n+(t-n) := by omega
    rw [eq,zrunAdd,N,Option.bind_some] at T
    cases E : t-n with
    | zero => omega
    | succ k =>
      rw [E] at T
      contradiction

#print axioms haltRequiresFirstDirty
end BB6.F368.CleanSeamShield
