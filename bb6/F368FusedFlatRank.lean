import F368FusedBoundary
import F368LeftProvenance
import F368HomogeneousSeam

set_option maxHeartbeats 1500000
namespace BB6.F368.FusedFlatRank
open BB6.F368.TwoSweep
open BB6.F368.ThinGate
open BB6.F368.FusedBoundary
open BB6.F368.RightLanguage (Lang firstDepositOne rightBase)
open BB6.F368.LeftProvenance (Has11 preIndex dropKnown)
open BB6.F368.WideGate (finitePre finiteRightSweep finiteSuffix)

def BadTail (R : Side) : Prop := R 0=true ∨ Has11 R

inductive FlatLeave : Side → Side → Nat → Prop
  | terminal (U : Side) : FlatLeave (pre [true,true] U) U 0
  | more {L U : Side} {j : Nat} (b : Bool) :
      FlatLeave (push (!b) L) U j → FlatLeave (pre [false,false,b] L) U (j+1)

theorem flatCut {L U : Side} {j : Nat} (f : FlatLeave L U j) :
    ∃ w : List Bool, w.length=2*j+1 ∧ L=pre (w++[true]) U := by
  induction f with
  | terminal U => exact ⟨[true],rfl,rfl⟩
  | @more L U j b h ih =>
    obtain ⟨w,hw,E⟩ := ih
    cases w with
    | nil => simp at hw
    | cons hd tl =>
      have T : L=pre (tl++[true]) U := congrArg pop E
      refine ⟨[false,false,b]++tl,by simp at hw ⊢; omega,?_⟩
      rw [List.append_assoc,preAppend,←T]

private theorem prefixAdj (w : List Bool) {R : Side} (h : Has11 R) :
    Has11 (pre w R) := by
  obtain ⟨i,h1,h2⟩ := h
  exact ⟨w.length+i,by rwa [preIndex],by
    rw [show w.length+i+1=w.length+(i+1) by omega,preIndex]; exact h2⟩

private theorem rightModeBad (m : Mode) (R : Side) : BadTail (m.right R) := by
  cases m with
  | p => exact Or.inl rfl
  | qp => exact Or.inr ⟨1,rfl,rfl⟩
  | qq => exact Or.inr ⟨1,rfl,rfl⟩

private theorem noAdjTail01 {R : Side} (h : ¬ BadTail (pre [false,true] R)) :
    ¬ BadTail R := by
  intro b
  apply h
  apply Or.inr
  rcases b with b|b
  · exact ⟨1,rfl,b⟩
  · exact prefixAdj [false,true] b

def Escort (m : Mode) (L R : Side) (c : Zip) : Prop :=
  Has11 c.r ∨ (m=.p ∧ ¬ BadTail R ∧ ∃ j, FlatLeave L c.l j ∧ c.r=P (alternating (j+1) R))

theorem thinExitRanked {m : Mode} {L R : Side} (h : ThinLeave m L)
    (fr : Frame m R) :
    ∃ n c, 0<n ∧ zrun n (d0 L (m.right R))=some c ∧
      ExitShape c ∧ Lang c.r ∧ Escort m L R c := by
  induction h generalizing R with
  | fQP b L =>
    exact ⟨3,_,by decide,fOnQ b L (P R),.fQP b L R,
      tailLanguage [true,false,true,false,true,true,true,false,true] (Or.inr rfl) fr,
      Or.inl ⟨4,rfl,rfl⟩⟩
  | fQQ b L =>
    exact ⟨3,_,by decide,fOnQ b L (Q R),.fQQ b L R,
      stackLanguage [true,false,true,false,true,true,false,true,true] (Or.inr (Or.inl rfl)) fr,
      Or.inl ⟨4,rfl,rfl⟩⟩
  | bP L =>
    refine ⟨10,_,by decide,bOnP L R,.bP L R,
      tailLanguage [true,false,true,false,true] (Or.inl rfl) fr,?_⟩
    classical
    by_cases q : BadTail R
    · apply Or.inl
      rcases q with q | q
      · exact ⟨4,rfl,q⟩
      · exact prefixAdj [true,false,true,false,true] q
    · exact Or.inr ⟨rfl,q,0,.terminal L,rfl⟩
  | bQP L =>
    exact ⟨3,_,by decide,bOnQP L R,.bQP L R,
      tailLanguage [true,false,true,true,true,false,true] (Or.inr rfl) fr,
      Or.inl ⟨2,rfl,rfl⟩⟩
  | @packetP m L h ih =>
    obtain ⟨n,c,hn,hh,e,l,u⟩ := ih (R:=m.right R) (Or.inr (modeStack fr))
    refine ⟨3+n,c,by omega,by rw [zrunAdd,left010,Option.bind_some]; exact hh,e,l,?_⟩
    rcases u with a|⟨_,bad,_⟩
    · exact Or.inl a
    · exact False.elim (bad (rightModeBad m R))
  | @packetQ m L b h ih =>
    obtain ⟨n,c,hn,hh,e,l,u⟩ := ih (R:=m.qTail R) (shiftFrame fr)
    refine ⟨(if b then 5 else 7)+n,c,by omega,?_,e,l,?_⟩
    · rw [zrunAdd,left10,Option.bind_some]
      change zrun n (d0 L (Q (m.right R)))=_
      rw [qShift]
      exact hh
    · rcases u with a|⟨bad,_,_⟩
      · exact Or.inl a
      · cases m <;> contradiction
  | @thinF b L h ih =>
    obtain ⟨n,c,hn,hh,e,l,u⟩ := ih (R:=push false (push true R))
      (Or.inl (connectorBase [true] (Or.inl rfl) fr))
    refine ⟨3+(9+n),c,by omega,?_,e,l,?_⟩
    · rw [zrunAdd,Mode.right,fOnP,Option.bind_some,zrunAdd,enter,Option.bind_some]
      exact hh
    · rcases u with a|⟨_,bad,j,f,rr⟩
      · exact Or.inl a
      · refine Or.inr ⟨rfl,noAdjTail01 bad,j+1,.more _ f,?_⟩
        rw [rr]
        change P (alternating (j+1) (alternating 1 R))=_
        rw [←BB6.F368.TailPhase.alternatingAdd]
  | @thinB L h ih =>
    obtain ⟨n,c,hn,hh,e,l,u⟩ := ih (R:=push false (pre [true,true] R))
      (Or.inl (connectorStack [true,true] (Or.inr (Or.inl rfl)) fr))
    refine ⟨3+(9+n),c,by omega,?_,e,l,?_⟩
    · rw [zrunAdd,Mode.right,bOnQQ,Option.bind_some,zrunAdd,enter,Option.bind_some]
      exact hh
    · rcases u with a|⟨_,bad,_⟩
      · exact Or.inl a
      · exact False.elim (bad (Or.inr ⟨1,rfl,rfl⟩))

private theorem depositionLength (x : Bool) (vs : List Bool) :
    (deposition x vs).length=2*vs.length := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    simp [deposition,ih]
    omega

private theorem depositionZero (x : Bool) (vs : List Bool) (L : Side)
    (i : Nat) (hi : i<vs.length) : pre (deposition x vs) L (2*i)=false := by
  induction vs generalizing x L i with
  | nil => simp at hi
  | cons v vs ih =>
    change pre (deposition v vs++[false,!x]) L (2*i)=false
    rw [preAppend]
    by_cases j : i<vs.length
    · exact ih v _ i j
    · have E : i=vs.length := by simp at hi; omega
      rw [E,←depositionLength v vs,show (deposition v vs).length=(deposition v vs).length+0 by omega,preIndex]
      rfl

/-- A genuinely shrinking left suffix: some consumed old cell was 1.
This includes the case where no 1 survives on the output left. -/
def DropsOccupied (L U : Side) : Prop :=
  ∃ w : List Bool, L=pre (w++[true]) U

theorem depositForcedPast {x : Bool} {vs : List Bool} {L T U : Side} {j : Nat}
    (h : pre (deposition x vs) L=pre [false,true,false] T) (f : FlatLeave T U j) :
    DropsOccupied L U := by
  obtain ⟨w,hw,E⟩ := flatCut f
  let W := [false,true,false]++w
  have H : pre (deposition x vs) L=pre (W++[true]) U := by
    simp only [h,E,W,preAppend]
  have HW : W.length=2*(j+2) := by simp [W,hw]; omega
  have C : (deposition x vs).length≤W.length := by
    rw [depositionLength,HW]
    by_cases C : 2*vs.length≤2*(j+2)
    · exact C
    exfalso
    have B := congrFun H W.length
    rw [preAppend,show W.length=W.length+0 by omega,preIndex] at B
    change pre (deposition x vs) L W.length=true at B
    rw [HW,depositionZero x vs L (j+2) (by omega)] at B
    contradiction
  have D := dropKnown (Nat.le_trans C (by simp : W.length≤(W++[true]).length)) H
  refine ⟨W.drop (deposition x vs).length,?_⟩
  rw [D,List.drop_append_of_le_length C]

theorem dropsBound {L U : Side} (h : DropsOccupied L U) {N : Nat}
    (fin : ∀ i, N≤i → L i=false) :
    0<N ∧ ∀ i, N-1≤i → U i=false := by
  obtain ⟨w,rfl⟩ := h
  have pos : 0<N := by
    by_cases C : 0<N
    · exact C
    exfalso
    have H := fin w.length (by omega)
    rw [preAppend,show w.length=w.length+0 by omega,preIndex] at H
    cases H
  refine ⟨pos,?_⟩
  intro i hi
  have H := fin ((w++[true]).length+i) (by simp; omega)
  rwa [preIndex] at H

private theorem depositedFlatData {vs : List Bool} {D : Side}
    (h : ¬ Has11 (pre (rightWords vs) (push false D))) :
    vs=List.replicate vs.length false := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have vb : v=false := by
      cases v
      · rfl
      · exact False.elim (h ⟨0,rfl,rfl⟩)
    have h' : ¬ Has11 (pre (rightWords vs) (push false D)) := by
      intro A
      exact h (prefixAdj [true,v] A)
    rw [show (v::vs).length=vs.length+1 by rfl,vb,List.replicate_succ]
    exact congrArg (List.cons false) (ih h')

private theorem depPlain (n : Nat) (L : Side) :
    pre (deposition false (List.replicate n false)) L=alternating n L := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change pre (deposition false (List.replicate n false)++[false,true]) L=_
    rw [preAppend,ih]
    exact (BB6.F368.TailPhase.alternatingAdd n 1 L).symm

def FlatInput (x : Bool) (R : Side) : Prop := x=false ∧ R 4=true ∧ ¬ Has11 R

private theorem notFlatLeave {vs : List Bool} {D R L T U : Side} {j : Nat} {x : Bool}
    (hR : R=pre (rightWords vs) (push false D))
    (hL : pre (deposition x vs) L=pre [false,true,false] T)
    (pr : Prefix101 R) (f : FlatLeave T U j) : ¬ FlatInput x R := by
  rintro ⟨rfl,h5,noAdj⟩
  obtain ⟨S,hs⟩ := pr
  have R0 : R 0=true := congrFun hs 0
  have R2 : R 2=true := congrFun hs 2
  have K : 3≤vs.length := by
    cases vs with
    | nil => rw [hR] at R0; cases R0
    | cons b vs =>
      cases vs with
      | nil =>
        rw [hR] at R2
        cases R2
      | cons c vs =>
        cases vs with
        | nil =>
          rw [hR] at h5
          cases h5
        | cons d vs => simp
  have A := depositedFlatData (hR ▸ noAdj)
  have E : pre (deposition false vs) L=alternating vs.length L := by
    calc
      pre (deposition false vs) L =
          pre (deposition false (List.replicate vs.length false)) L :=
            congrArg (fun v => pre (deposition false v) L) A
      _ = alternating vs.length L := depPlain _ _
  have B : alternating vs.length L =
      pre [false,true,false,true,false,true] (alternating (vs.length-3) L) := by
    calc
      alternating vs.length L = alternating (3+(vs.length-3)) L :=
        congrArg (fun n => alternating n L) (by omega)
      _ = alternating 3 (alternating (vs.length-3) L) := BB6.F368.TailPhase.alternatingAdd _ _ _
      _ = _ := rfl
  rw [E,B] at hL
  have h0 : T 0=true := (congrFun hL 3).symm
  have h1 : T 1=false := (congrFun hL 4).symm
  cases f
  · cases h1
  · cases h0

/-- The selected fused return either carries a right adjacency or
strictly decreases the farthest occupied cell on the old left.
This is a genuine well-founded component for a returning-family
argument, not yet a proof for the other branch. -/
theorem fusedEpisodeRank (x : Bool) (L R : Side)
    (fl : FiniteSide L) (fr : FiniteSide R) (pr : Prefix101 R) (hr : Lang R) :
    (∃ n J K, 0<n ∧ zrun n (a x L R)=some (d1 J K)) ∨
    (∃ n c, 0<n ∧ zrun n (a x L R)=some c ∧ ExitShape c ∧
      Lang c.r ∧ FiniteSide c.l ∧ FiniteSide c.r ∧
      (Has11 c.r ∨ (DropsOccupied L c.l ∧ ¬ FlatInput x R))) := by
  obtain ⟨j,fj⟩ := fr
  obtain ⟨n,LL,RR,hs⟩ := finiteRightSweep j x L R fj
  obtain ⟨T,e⟩ := firstDepositOne hs hr pr
  obtain ⟨vs,W,rv,hb,_⟩ := rightSweepBankSpec hs
  have B : R 0=true := by obtain ⟨S,rfl⟩ := pr; rfl
  obtain ⟨lf,_,_⟩ := rightSweepProperties hs fl (Or.inr B)
  have tf : FiniteSide T := by
    have j := finiteSuffix lf
    rw [e] at j
    exact j
  have reach : zrun (n+3) (a x L R)=some (d0 T (P RR)) := by
    rw [zrunAdd,rightSweepSound hs,Option.bind_some,e]
    exact left010 _ _
  obtain ⟨w,rfl⟩ := finitePre tf
  rcases zerosResolve (w.foldl readBit (.start .p)) with yes|no
  · have good : Accepts (.start .p) (pre w zeroSide) := acceptPref (bs:=w) ⟨9,yes⟩
    obtain ⟨k,J,K,hh⟩ := thinHitSound ((scannerExact _ _).mp good) RR
    exact Or.inl ⟨n+3+k,J,K,by omega,by rw [zrunAdd,reach,Option.bind_some]; exact hh⟩
  · have hh : feed (w.length+9) (.start .p) (pre w zeroSide)=.exit :=
      (feedPrefix w (.start .p) zeroSide 9).trans no
    obtain ⟨k,c,hk,j,l,u,rank⟩ := thinExitRanked (exitImpliesLeave _ _ _ hh) (R:=RR)
      (Or.inl (rightBase hs hr))
    have Z : zrun (n+3+k) (a x L R)=some c := by rw [zrunAdd,reach,Option.bind_some]; exact j
    obtain ⟨flc,frc⟩ := finiteRuns fl ⟨_,fj⟩ Z
    refine Or.inr ⟨n+3+k,c,by omega,Z,l,u,flc,frc,?_⟩
    exact rank.elim Or.inl (fun ⟨_,_,_,f,_⟩ =>
      Or.inr ⟨depositForcedPast (hb.symm.trans e) f,notFlatLeave rv (hb.symm.trans e) pr f⟩)

def Rich (c : Zip) : Prop :=
  ExitShape c ∧ Lang c.r ∧ FiniteSide c.l ∧ FiniteSide c.r ∧ Has11 c.r

def Final (c : Zip) : Prop := (c.q=.d ∧ c.bit=true) ∨ Rich c

/-- Count only positive physical episodes, with every nonfinal one
carrying a witnessed deletion of an occupied old-left cell. -/
inductive RankedRun : Zip → Nat → Nat → Zip → Prop
  | one {c d : Zip} {t : Nat} :
      0<t → zrun t c=some d → Final d → RankedRun c 1 t d
  | flat {c b d : Zip} {s m t : Nat} :
      0<s → zrun s c=some b → ExitShape b → ¬ Has11 b.r →
      DropsOccupied c.l b.l → RankedRun b m t d → RankedRun c (m+1) (s+t) d

theorem rankedRunSound {c d : Zip} {m t : Nat} (h : RankedRun c m t d) :
    0<m ∧ 0<t ∧ zrun t c=some d ∧ Final d := by
  induction h with
  | one ht hz f => exact ⟨by decide,ht,hz,f⟩
  | flat hs hz _ _ _ _ ih =>
    obtain ⟨hm,ht,hd,f⟩ := ih
    exact ⟨by omega,by omega,by rw [zrunAdd,hz,Option.bind_some]; exact hd,f⟩

/-- A stop or a new boundary with right 11 appears within at most
N+1 fused episodes, where N bounds old-left support. The primitive
transition count on those episodes is exact but is not bounded by N. -/
theorem nextRichOrStop (N : Nat) (x : Bool) (L R : Side)
    (fl : ∀ i, N≤i → L i=false) (fr : FiniteSide R) (pr : Prefix101 R) (hr : Lang R) :
    ∃ m t d, m≤N+1 ∧ RankedRun (a x L R) m t d := by
  induction N using Nat.strongRecOn generalizing x L R with
  | ind N ih =>
    rcases fusedEpisodeRank x L R ⟨N,fl⟩ fr pr hr with
      ⟨n,J,K,hn,Z⟩|⟨n,c,hn,Z,e,l,f,g,a⟩
    · exact ⟨1,n,d1 J K,by omega,.one hn Z (Or.inl ⟨rfl,rfl⟩)⟩
    · by_cases rich : Has11 c.r
      · exact ⟨1,n,c,by omega,.one hn Z (Or.inr ⟨e,l,f,g,rich⟩)⟩
      · have drop := (a.resolve_left rich).1
        obtain ⟨pos,ff⟩ := dropsBound drop fl
        cases c with
        | mk q b U V =>
          have Q : q=.a := (exitTag e).1
          subst q
          obtain ⟨m,t,d,bnd,trace⟩ := ih (N-1) (by omega) b U V ff g (exitPrefix e) l
          exact ⟨m+1,n+t,d,by omega,.flat hn Z e rich drop trace⟩

theorem flatExitInput {x : Bool} {L R : Side}
    (h : ExitShape (a x L R)) (f : ¬ Has11 R) : FlatInput x R := by
  cases h with
  | fQP => exact False.elim (f ⟨4,rfl,rfl⟩)
  | fQQ => exact False.elim (f ⟨4,rfl,rfl⟩)
  | bP => exact ⟨rfl,rfl,f⟩
  | bQP => exact False.elim (f ⟨2,rfl,rfl⟩)

/-- Stronger than the support bound: the first flat output has
three zero-data pairs at the following scan, so two consecutive
flat outputs are impossible. A rich-return search can compose
at most two ordinary fused episodes to cover the next rich cut. -/
theorem nextRichOrStopTwo (x : Bool) (L R : Side)
    (fl : FiniteSide L) (fr : FiniteSide R) (pr : Prefix101 R) (hr : Lang R) :
    ∃ m t d, m≤2 ∧ RankedRun (a x L R) m t d := by
  rcases fusedEpisodeRank x L R fl fr pr hr with
    ⟨n,J,K,hn,Z⟩|⟨n,c,hn,Z,e,l,f,g,a⟩
  · exact ⟨1,n,d1 J K,by omega,.one hn Z (Or.inl ⟨rfl,rfl⟩)⟩
  · by_cases rich : Has11 c.r
    · exact ⟨1,n,c,by omega,.one hn Z (Or.inr ⟨e,l,f,g,rich⟩)⟩
    · have drop := (a.resolve_left rich).1
      cases c with
      | mk q b U V =>
        have Q : q=.a := (exitTag e).1
        subst q
        have flat := flatExitInput e rich
        rcases fusedEpisodeRank b U V f g (exitPrefix e) l with
          ⟨s,J,K,hs,Y⟩|⟨s,d,hs,Y,ee,ll,ff,gg,aa⟩
        · exact ⟨2,n+s,d1 J K,by omega,.flat hn Z e rich drop
            (.one hs Y (Or.inl ⟨rfl,rfl⟩))⟩
        · have rich' := aa.resolve_right (fun k => k.2 flat)
          exact ⟨2,n+s,d,by omega,.flat hn Z e rich drop
            (.one hs Y (Or.inr ⟨ee,ll,ff,gg,rich'⟩))⟩

def firstRich : Zip := a false zeroSide (P (Q (P zeroSide)))

private theorem zeroPush : push false zeroSide=zeroSide := by funext i; cases i <;> rfl

theorem firstRichAt28 : zrun 28 (readRaw BB6.F368.RawFour.blank)=some firstRich := by
  rw [show 28=7+21 by rfl,zrunAdd,BB6.F368.RightLanguage.blankRightDfa.1,Option.bind_some]
  have C : pre (rightWords ([false]++[false])) (push false zeroSide)=P zeroSide := by
    change push true (push false (push true (push false (push false zeroSide))))=P zeroSide
    simp only [zeroPush]
    rfl
  have H := BB6.F368.HomogeneousSeam.exactRight false false [false] zeroSide zeroSide
  rw [C,zeroPush] at H
  change zrun 8 (a false zeroSide (P zeroSide)) =
    some (d0 (pre [false,true,false,true] zeroSide) zeroSide) at H
  rw [show 21=8+((3+7)+3) by rfl,zrunAdd,H,Option.bind_some,zrunAdd,zrunAdd]
  change ((zrun 3 (d0 (pre [false,true,false] (push true zeroSide)) zeroSide)).bind
    (zrun 7)).bind (zrun 3)=_
  rw [left010,Option.bind_some]
  have A : pre [true,false,false] zeroSide=push true zeroSide := by
    change push true (push false (push false zeroSide))=push true zeroSide
    simp only [zeroPush]
  have T := left10 false zeroSide (P zeroSide)
  change zrun 7 (d0 (pre [true,false,false] zeroSide) (P zeroSide)) =
    some (d0 zeroSide (Q (P zeroSide))) at T
  rw [←A]
  change (zrun 7 (d0 (pre [true,false,false] zeroSide) (P zeroSide))).bind (zrun 3)=_
  rw [T,Option.bind_some]
  have Z : pre [false,false,false] zeroSide=zeroSide := by
    change push false (push false (push false zeroSide))=zeroSide
    simp only [zeroPush]
  have F := left00 false zeroSide (Q (P zeroSide))
  rw [Z] at F
  exact F

theorem firstRichInLanguage : Rich firstRich := by
  refine ⟨.fQP false _ _,?_,?_,?_,⟨4,rfl,rfl⟩⟩
  · exact tailLanguage [true,false,true,false,true,true,true,false,true] (Or.inr rfl) (Or.inl (Or.inl rfl))
  · exact ⟨0,fun _ _ => rfl⟩
  · exact ⟨9,fun i hi => by
      obtain ⟨k,E⟩ : ∃ k,i=k+9 := ⟨i-9,by omega⟩
      rw [E]
      rfl⟩

#print axioms thinExitRanked
#print axioms depositForcedPast
#print axioms dropsBound
#print axioms fusedEpisodeRank
#print axioms nextRichOrStop
#print axioms nextRichOrStopTwo
#print axioms firstRichAt28
#print axioms firstRichInLanguage
end BB6.F368.FusedFlatRank
