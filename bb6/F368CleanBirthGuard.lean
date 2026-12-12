import F368CleanSeamShield

/- Give the first-dirty reduction a single exact test on the
input bank. The new pair is present iff the scanner exits
before reading the final deposited bit at the old-left seam. -/
namespace BB6.F368.CleanBirthGuard
open BB6.F368.TwoSweep
open BB6.F368.ThinGate
open BB6.F368.BufferedStep
open BB6.F368.BufferedWire
open BB6.F368.CanonicalPath
open BB6.F368.CodeWords
open BB6.F368.BufferedEpisode
open BB6.F368.ReverseSweep (alignment)
open BB6.F368.PhysicalPath (rightInput rightInputSide splitSnoc)
open BB6.F368.AuthenticAllowed (Anchor acceptedCanonicalRight)
open BB6.F368.CleanSeamShield (FirstOldSeam OldBankHit cleanNoSeamNoBankHit shapeNoSeam)
open BB6.F368.LeftProvenance (Has11 AdjAt preIndex depositOrigin createdAtJoin surviveBirthBeforeBankEnd)
open BB6.F368.FirstExit (FirstCut)
open BB6.F368.RightLanguage (Lang)
open BB6.F368.NearSeam (feedAdd)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def Cut (s : Scan) (src out : Side) : Prop :=
  ∃ w T, 0<w.length ∧ src=pre w T ∧ (out=T ∨ out=push false T) ∧
    feed w.length s src=.exit ∧ feed (w.length-1) s src≠.exit

private theorem cutPrepend (s : Scan) (bs : List Bool) {L U : Side}
    (h : Cut (bs.foldl readBit s) L U) : Cut s (pre bs L) U := by
  obtain ⟨w,T,pos,e,g,f,k⟩ := h
  refine ⟨bs++w,T,by simp; omega,?_,g,?_,?_⟩
  · rw [e,preAppend]
  · rw [List.length_append,feedPrefix]; exact f
  · rw [List.length_append,show bs.length+w.length-1=bs.length+(w.length-1) by omega,feedPrefix]
    exact k

private theorem donePrefix (t : Top) (p : Pending) (b : Bool)
    {k : Nat} {x : Bool} {pfx w : List Bool} (E : act t p b=.done k x pfx w) :
    pfx=[] ∨ pfx=[false] := by
  cases t <;> cases p <;> cases b <;> try contradiction
  all_goals injection E with _ _ F; cases F <;> simp

private theorem streamCut (t : Top) (p : Pending) (bs : List Bool)
    {k : Nat} {x : Bool} {ls w : List Bool}
    (H : stream t p bs=.doneRun k x ls w) :
    Cut (control t p) (pre bs zeroSide) (pre ls zeroSide) := by
  induction bs generalizing t p k x ls w with
  | nil => contradiction
  | cons b bs ih =>
    rw [stream] at H
    cases E : act t p b with
    | keep d u p' out =>
      rw [E] at H
      change (stream u p' bs).front d out=.doneRun k x ls w at H
      cases S : stream u p' bs with
      | openRun => rw [S] at H; contradiction
      | stopRun => rw [S] at H; contradiction
      | doneRun h x' ell w' =>
        rw [S] at H
        injection H with _ _ LL _
        subst ls
        have K := ih _ _ S
        have eq : control u p'=readBit (control t p) b := by
          simpa only [E,Command.control] using actControl t p b
        rw [eq] at K
        exact cutPrepend (control t p) [b] K
    | done d x' pfx out =>
      rw [E] at H
      injection H with _ _ EL _
      subst ls
      have OUT : pre (pfx++bs) zeroSide=pre bs zeroSide ∨
          pre (pfx++bs) zeroSide=push false (pre bs zeroSide) := by
        rcases donePrefix _ _ _ E with rfl|rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have controls := actControl t p b
      rw [E] at controls
      refine ⟨[b],pre bs zeroSide,by simp,rfl,OUT,controls.symm,?_⟩
      change control t p≠.exit
      cases p <;> rintro J <;> cases J
    | stop => rw [E] at H; contradiction

def EarlyExit (x : Bool) (L R : Side) : Prop :=
  x=false ∧ L 0=true ∧ ∃ vs D,
    R=pre (rightWords vs) (push false D) ∧
    feed ((deposition x vs).length-1) (.start .qp) (pre (deposition x vs) L)=.exit

/-- Exact guard for a newly surviving pair, for an arbitrary
finished episode cut and arbitrary clean old left. -/
theorem firstCutBirthIff (x : Bool) (L R U : Side) (vs : List Bool) (D : Side)
    (form : R=pre (rightWords vs) (push false D)) (nz : vs≠[])
    (cut : FirstCut (.start .qp) (pre (deposition x vs) L) U) (clean : ¬ Has11 L) :
    Has11 U ↔ EarlyExit x L R := by
  obtain ⟨w,T,len,eq,shape,done,live⟩ := cut
  constructor
  · intro dirty
    have B : Has11 T := by
      rcases shape with rfl|rfl
      · exact dirty
      · obtain ⟨i,H,J⟩ := dirty
        cases i with
        | zero => contradiction
        | succ i => exact ⟨i,H,J⟩
    obtain ⟨i,p,q⟩ := B
    have adj : AdjAt (pre (deposition x vs) L) (w.length+i) := by
      rw [eq]
      exact ⟨by rw [preIndex]; exact p,by rw [show w.length+i+1=w.length+(i+1) by omega,preIndex]; exact q⟩
    rcases depositOrigin _ _ _ _ adj with ⟨h,_,H⟩|⟨E,hx,hl⟩
    · exact False.elim (clean ⟨h,H⟩)
    · refine ⟨hx,hl,vs,D,form,?_⟩
      rw [show (deposition x vs).length-1=w.length+i by omega,feedAdd,done,feedExit]
  · rintro ⟨rfl,hl,ys,E,form',early⟩
    have K := (alignment (form.symm.trans form')).1
    subst ys
    let j := (deposition false vs).length-1
    have ge : w.length≤j := by
      by_cases W : w.length≤j
      · exact W
      · have P : w.length-1=j+(w.length-1-j) := by omega
        apply False.elim ∘ live
        rw [P,feedAdd,early,feedExit]
    have V : AdjAt (pre (deposition false vs) L) j := createdAtJoin _ _ nz hl
    have X : AdjAt T (j-w.length) := by
      have E : j=w.length+(j-w.length) := (Nat.add_sub_of_le ge).symm
      rw [eq,E] at V
      exact ⟨by rw [←preIndex w T]; exact V.1,
        by rw [←preIndex w T,←Nat.add_assoc]; exact V.2⟩
    rcases shape with rfl|rfl
    · exact ⟨_,X⟩
    · exact ⟨j-w.length+1,X⟩

#print axioms firstCutBirthIff
private theorem cutBoot {L U : Side} (H : Cut (.start .p) L U) :
    FirstCut (.start .qp) (pre [false,true,false] L) U := by
  obtain ⟨w,T,pos,E,shape,done,live⟩ := H
  refine ⟨[false,true,false]++w,T,by simp,E ▸ (preAppend ..).symm,shape,?_,?_⟩
  · rw [List.length_append,feedPrefix]
    exact done
  · rw [List.length_append,show [false,true,false].length+w.length-1=
      [false,true,false].length+(w.length-1) by omega,feedPrefix]
    exact live

/-- For every shielded literal source, a successful episode is
mandatory. Its endpoint is dirty **exactly** when the old-head
one survives together with the final bank one, as witnessed by
the early-exit test on the current right scan. -/
theorem cleanProtectedEpisodeBirthIff (x : Bool) (L R : Side)
    (fl : FiniteSide L) (fr : FiniteSide R) (pr : Prefix101 R) (lang : Lang R)
    (clean : ¬ Has11 L) (shelter : ¬ FirstOldSeam (a x L R)) :
    ∃ n c, 0<n ∧ zrun n (a x L R)=some c ∧ Lang c.r ∧ Prefix101 c.r ∧
      c.q=.a ∧ ¬FirstOldSeam c ∧ (Has11 c.l ↔ EarlyExit x L R) := by
  obtain ⟨ell,rfl⟩ := BB6.F368.WideGate.finitePre fl
  obtain ⟨v,vs,T,cs,shape,hlen,boot,Z,E,Frame⟩ :=
    literalBufferedEpisode x ell R fr pr lang
  let c := stream .p .e (cs++ell++List.replicate 12 false)
  let dw := 2*(vs.length+1)+(if v then 2 else 4)+3+c.clock
  let w := cs++ell++List.replicate 12 false
  change zrun dw (a x (pre ell zeroSide) R)=some (c.endpoint zeroSide (push false T)) at Z
  change c.control=.hit ∨ c.control=.exit at E
  change BufferedFrame.Trace.frame c (push false T) at Frame
  have pos : 0<dw := by dsimp [dw]; omega
  have dep : deposition x (vs++[v])=ReverseSweep.bank x vs := ReverseSweep.depositionSnoc _ _ _
  have inputWords : pre [false,true,false] (pre w zeroSide)=
      pre (deposition x (vs++[v])) (pre ell zeroSide) := by
    have W : pre w zeroSide=pre cs (pre ell zeroSide) := by
      change pre ((cs++ell)++List.replicate 12 false) zeroSide=_
      rw [List.append_assoc,preAppend cs (ell++List.replicate 12 false),dropPad ell 12]
    rw [dep,boot,preAppend [false,true,false] cs,W]

  have safe := CleanBP.cleanBootSafe x vs cs ell boot (by rw [dropPad]; exact clean)
  have noSeamForm := CleanBP.streamSafe .p .e w (push false T) trivial safe
  change CleanBP.DoneSafe c (push false T) at noSeamForm
  cases C : c with
  | openRun k t p out =>
    rw [C,Trace.control] at E
    cases t <;> cases p <;> rcases E with H|H <;> contradiction
  | stopRun k l out =>
    apply False.elim
    apply cleanNoSeamNoBankHit x _ _ clean shelter
    refine ⟨vs++[v],T,shape,([false,true,false]++w).length,?_⟩
    rw [←inputWords,←preAppend,←Nat.add_zero ([false,true,false]++w).length,feedPrefix]
    change ([false,true,false]++w).foldl readBit (.start .qp)=.hit
    rw [List.foldl_append]
    change w.foldl readBit (.start .p)=.hit
    have H := streamControl .p .e w
    change c.control=w.foldl readBit (.start .p) at H
    rw [C] at H
    exact H.symm
  | doneRun k h lo out =>
    have cut := cutBoot (streamCut .p .e w C)
    rw [inputWords] at cut
    have br := firstCutBirthIff x (pre ell zeroSide) R (pre lo zeroSide)
      (vs++[v]) T shape (by simp) cut clean
    refine ⟨dw,a h (pre lo zeroSide) (pre out.reverse (push false T)),pos,?_,?_,?_,rfl,?_,br⟩
    · rw [C] at Z; exact Z
    · rw [C] at Frame; exact Frame.1
    · rw [C] at Frame; exact Frame.2
    · rw [C] at noSeamForm; exact shapeNoSeam _ _ _ noSeamForm

#print axioms cleanProtectedEpisodeBirthIff
/-- A literal clean, qualified episode entrance. The witnessed
68-state language is useful for searching for exclusions,
but this implication does not assume regularity. -/
def CleanSlice (c : Zip) : Prop :=
  c.q=.a ∧ FiniteSide c.l ∧ FiniteSide c.r ∧ Lang c.r ∧ Prefix101 c.r ∧
  ¬ Has11 c.l ∧ ¬ FirstOldSeam c

private theorem seedSlice : CleanSlice (a false zeroSide (P zeroSide)) := by
  refine ⟨rfl,preFinite [],preFinite [true,false,true],?_,⟨zeroSide,rfl⟩,?_,?_⟩
  · exact ⟨[true,false,true],rfl,Or.inl rfl⟩
  · rintro ⟨i,H,_⟩
    contradiction
  · intro G
    exact Bool.noConfusion G.2.1

/-- Literal blank halting requires the exact early-exit guard
on the authentic run. This guard concerns the bank from the
current right and whether the current old-left head is one. -/
theorem haltRequiresReachableEarlyExit
    (hit : ∃ n J K, zrun n (readRaw BB6.F368.RawFour.blank)=some (d1 J K)) :
    ∃ t c, zrun t (readRaw BB6.F368.RawFour.blank)=some c ∧
      CleanSlice c ∧ EarlyExit c.bit c.l c.r := by
  by_cases birth : ∃ t c, zrun t (readRaw BB6.F368.RawFour.blank)=some c ∧
      CleanSlice c ∧ EarlyExit c.bit c.l c.r
  · exact birth
  · exfalso
    let seed := a false zeroSide (P zeroSide)
    let F := fun c : Zip => CleanSlice c ∧ ∃ t, zrun t (readRaw BB6.F368.RawFour.blank)=some c
    have root : F seed := ⟨seedSlice,7,blankSeven⟩
    have closed : ∀ c, F c → ∃ k d, 0<k ∧ zrun k c=some d ∧ F d := by
      intro c H
      obtain ⟨slice,t,T⟩ := H
      have noguard : ¬ EarlyExit c.bit c.l c.r := fun e => birth ⟨t,c,T,slice,e⟩
      obtain ⟨q,x,L,R⟩ := c
      obtain ⟨Sq,fl,fr,Lg,pr,cl,S⟩ := slice
      change q=.a at Sq
      subst q
      obtain ⟨k,d,pos,Z,DL,DP,state,NS,BI⟩ :=
        cleanProtectedEpisodeBirthIff x L R fl fr pr Lg cl S
      obtain ⟨lf,rf⟩ := finiteRuns fl fr Z
      have cleanNext : ¬Has11 d.l := fun D => noguard (BI.mp D)
      exact ⟨k,d,pos,Z,⟨state,lf,rf,DL,DP,cleanNext,NS⟩,t+k,
        by rw [zrunAdd,T,Option.bind_some]; exact Z⟩
    obtain ⟨n,J,K,N⟩ := hit
    obtain ⟨d,D⟩ := BB6.F368.FusedBoundary.familyDefined F closed root (n+1)
    have E : zrun (n+8) (readRaw BB6.F368.RawFour.blank)=some d := by
      rw [show n+8=7+(n+1) by omega,zrunAdd,blankSeven,Option.bind_some]
      exact D
    rw [zrunAdd,N,Option.bind_some] at E
    contradiction

#print axioms haltRequiresReachableEarlyExit
end BB6.F368.CleanBirthGuard
