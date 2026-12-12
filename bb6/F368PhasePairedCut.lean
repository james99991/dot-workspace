import F368LateDoubleK
import F368LateDoubleKTrailing
import F368TrailingParametric
import F368PhaseGap
import F368PhaseParserGuard
import F368PurePairLeft10
import F368PhasePairedCutCertificate
import F368PurePairStop
import F368LateDoubleKClock
import F368AuthenticAllowed

namespace BB6.F368.PhasePairedCut
open BB6.F368.TwoSweep
open BB6.F368.BufferedWire
open BB6.F368.CodeWords
open BB6.F368.CanonicalPath
open BB6.F368.FiniteProduct
open BB6.F368.CompactProduct (CompactDFA)
open BB6.F368.AuthenticAllowed
open BB6.F368.FramedFatalCertificate (banned bannedSize padRoot padEnd bannedOutside noWordOutput)
open BB6.F368.PhasePairedCutCertificate
open BB6.F368.LateDoubleK (left1 left2)
open BB6.F368.LateDoubleKClock (p pair block k right left)
open BB6.F368.FatalProductCertificate (allowed model)
open BB6.F368.RightLanguage (Lang)
open BB6.F368.BufferedTable (decode numericRows)
open BB6.F368.SymbolicOuter (numericPath numericFinish)

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private theorem readAppend (d : CompactDFA) (q : Nat) (as bs : List Nat) :
    d.read q (as++bs)=d.read (d.read q as) bs := List.foldl_append

private theorem zeroRoot (i : Nat) : banned.read 0 (zeros i)=0 := by
  induction i with
  | zero => rfl
  | succ i =>
    change banned.read (banned.next 0 0) (zeros i)=0
    rw [padRoot]; exact ‹banned.read 0 (zeros i)=0›

private theorem zeroAccept (q : Nat) (H : banned.accept q=true) :
    banned.accept (banned.next q 0)=true := by
  have B : q<bannedSize := by
    by_cases h : q<bannedSize
    · exact h
    · exact False.elim (Bool.noConfusion (H.symm.trans (bannedOutside h)))
  have C := List.all_eq_true.mp padEnd q (List.mem_range.mpr B)
  rw [H] at C
  exact C

private theorem zeroSuffix (j q : Nat) (H : banned.accept q=true) :
    banned.accept (banned.read q (zeros j))=true := by
  induction j generalizing q with
  | zero => exact H
  | succ j ih =>
    change banned.accept (banned.read (banned.next q 0) (zeros j))=true
    exact ih _ (zeroAccept q H)

private theorem unpadReject {w u : List Nat} (i j : Nat)
    (E : w=zeros i++u++zeros j) (R : banned.accept (banned.read 0 w)=false) :
    banned.accept (banned.read 0 u)=false := by
  rw [E,readAppend,readAppend,zeroRoot] at R
  cases H : banned.accept (banned.read 0 u)
  · rfl
  · exact Bool.noConfusion ((zeroSuffix j _ H).symm.trans R)

private abbrev prior := BB6.F368.LateDoubleKCertificate.guard
private abbrev priorRoot := BB6.F368.LateDoubleKCertificate.guardRoot
private abbrev priorSize := BB6.F368.LateDoubleKCertificate.guardSize
private abbrev priorPad := BB6.F368.LateDoubleKCertificate.guardPad
private abbrev priorOutside := @BB6.F368.LateDoubleKCertificate.guardOutside
private theorem priorReadRoot (i : Nat) : prior.read 0 (zeros i)=0 := by
  induction i with
  | zero => rfl
  | succ i =>
    change prior.read (prior.next 0 0) (zeros i)=0
    rw [priorRoot]; exact ‹prior.read 0 (zeros i)=0›

private theorem priorAccept (q : Nat) (H : prior.accept q=true) :
    prior.accept (prior.next q 0)=true := by
  have B : q<priorSize := by
    by_cases h : q<priorSize
    · exact h
    · exact False.elim (Bool.noConfusion (H.symm.trans (priorOutside h)))
  have C := List.all_eq_true.mp priorPad q (List.mem_range.mpr B)
  rw [H] at C
  exact C

private theorem priorSuffix (j q : Nat) (H : prior.accept q=true) :
    prior.accept (prior.read q (zeros j))=true := by
  induction j generalizing q with
  | zero => exact H
  | succ j ih =>
    change prior.accept (prior.read (prior.next q 0) (zeros j))=true
    exact ih _ (priorAccept q H)

private theorem unpadPrior {w u : List Nat} (i j : Nat)
    (E : w=zeros i++u++zeros j) (R : prior.accept (prior.read 0 w)=false) :
    prior.accept (prior.read 0 u)=false := by
  rw [E,readAppend,readAppend,priorReadRoot] at R
  cases H : prior.accept (prior.read 0 u)
  · rfl
  · exact Bool.noConfusion ((priorSuffix j _ H).symm.trans R)

private abbrev paramGuard := BB6.F368.TrailingParametricCertificate.guard
private abbrev paramGuardRoot := BB6.F368.TrailingParametricCertificate.guardRoot
private abbrev paramGuardSize := BB6.F368.TrailingParametricCertificate.guardSize
private abbrev paramGuardPad := BB6.F368.TrailingParametricCertificate.guardPad
private abbrev paramGuardOutside := @BB6.F368.TrailingParametricCertificate.guardOutside
private theorem paramRoot (i : Nat) : paramGuard.read 0 (zeros i)=0 := by
  induction i with
  | zero => rfl
  | succ i =>
    change paramGuard.read (paramGuard.next 0 0) (zeros i)=0
    rw [paramGuardRoot]; exact ‹paramGuard.read 0 (zeros i)=0›

private theorem paramAccept (q : Nat) (H : paramGuard.accept q=true) :
    paramGuard.accept (paramGuard.next q 0)=true := by
  have B : q<paramGuardSize := by
    by_cases h : q<paramGuardSize
    · exact h
    · exact False.elim (Bool.noConfusion (H.symm.trans (paramGuardOutside h)))
  have C := List.all_eq_true.mp paramGuardPad q (List.mem_range.mpr B)
  rw [H] at C
  exact C

private theorem paramSuffix (j q : Nat) (H : paramGuard.accept q=true) :
    paramGuard.accept (paramGuard.read q (zeros j))=true := by
  induction j generalizing q with
  | zero => exact H
  | succ j ih =>
    change paramGuard.accept (paramGuard.read (paramGuard.next q 0) (zeros j))=true
    exact ih _ (paramAccept q H)

private theorem unpadParam {w u : List Nat} (i j : Nat)
    (E : w=zeros i++u++zeros j) (R : paramGuard.accept (paramGuard.read 0 w)=false) :
    paramGuard.accept (paramGuard.read 0 u)=false := by
  rw [E,readAppend,readAppend,paramRoot] at R
  cases H : paramGuard.accept (paramGuard.read 0 u)
  · rfl
  · exact Bool.noConfusion ((paramSuffix j _ H).symm.trans R)

private theorem lateRoot (i : Nat) : guard.read 0 (zeros i)=0 := by
  induction i with
  | zero => rfl
  | succ i =>
    change guard.read (guard.next 0 0) (zeros i)=0
    rw [guardRoot]; exact ‹guard.read 0 (zeros i)=0›

private theorem lateAccept (q : Nat) (H : guard.accept q=true) :
    guard.accept (guard.next q 0)=true := by
  have B : q<guardSize := by
    by_cases h : q<guardSize
    · exact h
    · exact False.elim (Bool.noConfusion (H.symm.trans (guardOutside h)))
  have C := List.all_eq_true.mp guardPad q (List.mem_range.mpr B)
  rw [H] at C
  exact C

private theorem lateSuffix (j q : Nat) (H : guard.accept q=true) :
    guard.accept (guard.read q (zeros j))=true := by
  induction j generalizing q with
  | zero => exact H
  | succ j ih =>
    change guard.accept (guard.read (guard.next q 0) (zeros j))=true
    exact ih _ (lateAccept q H)

private theorem unpadLate {w u : List Nat} (i j : Nat)
    (E : w=zeros i++u++zeros j) (R : guard.accept (guard.read 0 w)=false) :
    guard.accept (guard.read 0 u)=false := by
  rw [E,readAppend,readAppend,lateRoot] at R
  cases H : guard.accept (guard.read 0 u)
  · rfl
  · exact Bool.noConfusion ((lateSuffix j _ H).symm.trans R)

private abbrev pure := BB6.F368.PurePairLeft10Certificate.guard
private abbrev purePad := BB6.F368.PurePairLeft10Certificate.guardPad
private abbrev pureRoot := BB6.F368.PurePairLeft10Certificate.guardRoot
private abbrev pureSize := BB6.F368.PurePairLeft10Certificate.guardSize
private abbrev pureOutside := @BB6.F368.PurePairLeft10Certificate.guardOutside
private theorem plRoot (i : Nat) : pure.read 0 (zeros i)=0 := by
  induction i with
  | zero => rfl
  | succ i =>
    change pure.read (pure.next 0 0) (zeros i)=0
    rw [pureRoot]; exact ‹pure.read 0 (zeros i)=0›

private theorem plAccept (q : Nat) (H : pure.accept q=true) :
    pure.accept (pure.next q 0)=true := by
  have B : q<pureSize := by
    by_cases h : q<pureSize
    · exact h
    · exact False.elim (Bool.noConfusion (H.symm.trans (pureOutside h)))
  have C := List.all_eq_true.mp purePad q (List.mem_range.mpr B)
  rw [H] at C
  exact C

private theorem plSuffix (j q : Nat) (H : pure.accept q=true) :
    pure.accept (pure.read q (zeros j))=true := by
  induction j generalizing q with
  | zero => exact H
  | succ j ih =>
    change pure.accept (pure.read (pure.next q 0) (zeros j))=true
    exact ih _ (plAccept q H)

private theorem unpadPL {w u : List Nat} (i j : Nat)
    (E : w=zeros i++u++zeros j) (R : pure.accept (pure.read 0 w)=false) :
    pure.accept (pure.read 0 u)=false := by
  rw [E,readAppend,readAppend,plRoot] at R
  cases H : pure.accept (pure.read 0 u)
  · rfl
  · exact Bool.noConfusion ((plSuffix j _ H).symm.trans R)
private abbrev mix := BB6.F368.PhaseParserCertificate.guard
private abbrev mixPad := BB6.F368.PhaseParserCertificate.guardPad
private abbrev mixRoot := BB6.F368.PhaseParserCertificate.guardRoot
private abbrev mixSize := BB6.F368.PhaseParserCertificate.guardSize
private abbrev mixOutside := @BB6.F368.PhaseParserCertificate.guardOutside
private theorem mixedRoot (i : Nat) : mix.read 0 (zeros i)=0 := by
  induction i with
  | zero => rfl
  | succ i =>
    change mix.read (mix.next 0 0) (zeros i)=0
    rw [mixRoot]; exact ‹mix.read 0 (zeros i)=0›

private theorem mixedAccept (q : Nat) (H : mix.accept q=true) :
    mix.accept (mix.next q 0)=true := by
  have B : q<mixSize := by
    by_cases h : q<mixSize
    · exact h
    · exact False.elim (Bool.noConfusion (H.symm.trans (mixOutside h)))
  have C := List.all_eq_true.mp mixPad q (List.mem_range.mpr B)
  rw [H] at C
  exact C

private theorem mixedSuffix (j q : Nat) (H : mix.accept q=true) :
    mix.accept (mix.read q (zeros j))=true := by
  induction j generalizing q with
  | zero => exact H
  | succ j ih =>
    change mix.accept (mix.read (mix.next q 0) (zeros j))=true
    exact ih _ (mixedAccept q H)

private theorem unpadMixed {w u : List Nat} (i j : Nat)
    (E : w=zeros i++u++zeros j) (R : mix.accept (mix.read 0 w)=false) :
    mix.accept (mix.read 0 u)=false := by
  rw [E,readAppend,readAppend,mixedRoot] at R
  cases H : mix.accept (mix.read 0 u)
  · rfl
  · exact Bool.noConfusion ((mixedSuffix j _ H).symm.trans R)


def Stable (c : Zip) : Prop :=
  ∃ (x : Bool) (ell rho : List Bool), c=a x (pre ell zeroSide) (pre rho zeroSide) ∧
    accepted x ell rho ∧ banned.accept (banned.read 0 (encode x ell rho))=false ∧
    BB6.F368.LateDoubleKCertificate.guard.accept (BB6.F368.LateDoubleKCertificate.guard.read 0 (encode x ell rho))=false ∧
    paramGuard.accept (paramGuard.read 0 (encode x ell rho))=false ∧
    pure.accept (pure.read 0 (encode x ell rho))=false ∧
    mix.accept (mix.read 0 (encode x ell rho))=false ∧
    guard.accept (guard.read 0 (encode x ell rho))=false ∧
    Prefix101 c.r ∧ Lang c.r

private theorem noWords {u w : List Nat} (S : sees u w)
    (alpha : ∀ b∈u,b∈[0,1,2])
    (A : allowed.accept (allowed.read 0 u)=true)
    (B : banned.accept (banned.read 0 u)=false)
    (P0 : BB6.F368.LateDoubleKCertificate.guard.accept (BB6.F368.LateDoubleKCertificate.guard.read 0 u)=false)
    (P1 : paramGuard.accept (paramGuard.read 0 u)=false)
    (P2 : pure.accept (pure.read 0 u)=false)
    (P3 : mix.accept (mix.read 0 u)=false)
    (G : guard.accept (guard.read 0 u)=false) :
    banned.accept (banned.read 0 w)=false ∧
    BB6.F368.LateDoubleKCertificate.guard.accept (BB6.F368.LateDoubleKCertificate.guard.read 0 w)=false ∧
    paramGuard.accept (paramGuard.read 0 w)=false ∧
    pure.accept (pure.read 0 w)=false ∧
    mix.accept (mix.read 0 w)=false ∧
    guard.accept (guard.read 0 w)=false := by
  obtain ⟨i,s,out,fin,H,F,rfl⟩ := S
  have Q : ∃ j, decode.getD j none=some i.state ∧ (j,bits i.padding)∈model.entries := by
    cases i
    · exact ⟨0,rfl,by decide⟩
    · exact ⟨1,rfl,by decide⟩
    · exact ⟨2,rfl,by decide⟩
  obtain ⟨j,J,E⟩ := Q
  obtain ⟨k,K,P⟩ := numericPath numericRows J H
  have T : BB6.F368.LateDoubleKCertificate.base.accept (BB6.F368.LateDoubleKCertificate.base.read 0 u)=true := by
    rw [BB6.F368.FramedFatalCertificate.wordSafeIff _ alpha,A,B]; rfl
  have V0 : BB6.F368.TrailingParametricCertificate.base.accept (BB6.F368.TrailingParametricCertificate.base.read 0 u)=true := by
    rw [BB6.F368.LateDoubleKCertificate.wordSafeIff _ alpha,T,P0]; rfl
  have V1 : BB6.F368.PurePairLeft10Certificate.base.accept (BB6.F368.PurePairLeft10Certificate.base.read 0 u)=true := by
    rw [BB6.F368.TrailingParametricCertificate.wordSafeIff _ alpha,V0,P1]; rfl
  have V2 : BB6.F368.PhaseParserCertificate.base.accept (BB6.F368.PhaseParserCertificate.base.read 0 u)=true := by
    rw [BB6.F368.PurePairLeft10Certificate.wordSafeIff _ alpha,V1,P2]; rfl
  have V3 : base.accept (base.read 0 u)=true := by
    rw [BB6.F368.PhaseParserCertificate.wordSafeIff _ alpha,V2,P3]; rfl
  have V : safe.accept (safe.read 0 u)=true := by rw [wordSafeIff _ alpha,V3,G]; rfl
  exact ⟨noWordOutput E P (numericFinish numericRows K F) alpha T,
    BB6.F368.LateDoubleKCertificate.noWordLate E P (numericFinish numericRows K F) alpha V0,
    BB6.F368.TrailingParametricCertificate.noWordTrailing E P (numericFinish numericRows K F) alpha V1,
    BB6.F368.PurePairLeft10Certificate.noWordLeft10 E P (numericFinish numericRows K F) alpha V2,
    BB6.F368.PhaseParserCertificate.noWordPhase E P (numericFinish numericRows K F) alpha V3,
    noWordPaired E P (numericFinish numericRows K F) alpha V⟩

theorem nextStable {c : Zip} (H : Stable c) :
    (∃ n J K, 0<n ∧ zrun n c=some (d1 J K)) ∨
    (∃ n d, 0<n ∧ zrun n c=some d ∧ Stable d) := by
  obtain ⟨x,ell,rho,rfl,A,B,P0,P1,P2,P3,G,pr,lang⟩ := H
  obtain ⟨vs,v,ts,rfl⟩ := canonicalInputSplit rho (acceptedCanonicalRight A) pr lang
  rcases canonicalPhysicalPaths x v ell vs ts pr lang with stop|ret
  · exact Or.inl stop
  · obtain ⟨n,h,lo,ro,N,Z,S,langOut,prOut⟩ := ret
    have ⟨J,J0,J1,J2,J3,M⟩ := noWords S (encodeAlpha _ _ _) A B P0 P1 P2 P3 G
    obtain ⟨i,j,u,U,AU⟩ := wordsClosed S (encodeAlpha _ _ _) (encodeAlpha _ _ _) A
    have K := unpadReject i j U J
    have K0 := unpadPrior i j U J0
    have K1 := unpadParam i j U J1
    have K2 := unpadPL i j U J2
    have K3 := unpadMixed i j U J3
    have V := unpadLate i j U M
    obtain ⟨lc,rc,E,L,R⟩ := removePadding h lo ro i j u U (acceptedHasHead AU)
    rw [E] at AU K K0 K1 K2 K3 V
    refine Or.inr ⟨n,_,N,Z,h,lc,rc,?_,AU,K,K0,K1,K2,K3,V,prOut,langOut⟩
    rw [L,R]

private def root := a false zeroSide (pre [true,false,true] zeroSide)
private theorem rootStable : Stable root := by
  refine ⟨false,[],[true,false,true],rfl,by unfold accepted; decide,by decide,by decide,by decide,by decide,by decide,by decide,⟨zeroSide,rfl⟩,?_⟩
  exact ⟨[true,false,true],rfl,Or.inl rfl⟩

inductive StableTrail : Nat → Zip → Prop
  | seed : StableTrail 0 root
  | next {m n : Nat} {c d : Zip} :
      StableTrail m c → Stable d → 0<n → zrun n c=some d → StableTrail (m+1) d

theorem stableOfTrail {m : Nat} {c : Zip} (H : StableTrail m c) : Stable c := by
  cases H with
  | seed => exact rootStable
  | next _ J _ _ => exact J

theorem rooted {m : Nat} {c : Zip} (H : StableTrail m c) :
    ∃ t, zrun t (readRaw BB6.F368.RawFour.blank)=some c := by
  induction H with
  | seed => exact ⟨7,blankSeven⟩
  | @next m n c d H A N Z ih =>
    obtain ⟨t,T⟩ := ih
    exact ⟨t+n,by rw [zrunAdd,T,Option.bind_some]; exact Z⟩

theorem authenticPairedTrail (m : Nat) :
    (∃ n J K, zrun n (readRaw BB6.F368.RawFour.blank)=some (d1 J K)) ∨
      (∃ c, StableTrail m c) := by
  induction m with
  | zero => exact Or.inr ⟨root,StableTrail.seed⟩
  | succ m ih =>
    rcases ih with H|⟨c,C⟩
    · exact Or.inl H
    · rcases nextStable (stableOfTrail C) with hit|ret
      · obtain ⟨n,J,K,_,Z⟩ := hit
        obtain ⟨t,T⟩ := rooted C
        exact Or.inl ⟨t+n,J,K,by rw [zrunAdd,T,Option.bind_some]; exact Z⟩
      · obtain ⟨n,d,N,Z,D⟩ := ret
        exact Or.inr ⟨d,.next C D N Z⟩

private theorem padCanonicalLeft {l w : List Bool} (C : Canonical w)
    (E : pre l zeroSide=pre w zeroSide) :
    ∃ k, bits l=bits w++zeros k := by
  induction w generalizing l with
  | nil =>
    have Z (i : Nat) : pre l zeroSide i=false := congrFun E i
    clear E C
    induction l with
    | nil => exact ⟨0,rfl⟩
    | cons b l ih =>
      have B : b=false := Z 0
      subst b
      obtain ⟨k,K⟩ := ih (fun i=>Z (i+1))
      exact ⟨k+1,by
        change 0::bits l=0::zeros k
        change bits l=zeros k at K
        rw [K]⟩
  | cons b w ih =>
    cases l with
    | nil =>
      have Z : pre (b::w) zeroSide=zeroSide := E.symm
      have N := canonicalZero C Z
      contradiction
    | cons c l =>
      have Q : c=b := congrFun E 0
      subst c
      obtain ⟨k,K⟩ := ih (canonicalCons C) (funext fun i=>congrFun E (i+1))
      refine ⟨k,?_⟩
      change bit b::bits l=bit b::(bits w++zeros k)
      rw [K]

theorem liftFrame (x : Bool) (L R : List Bool)
    (CL : Canonical L) (CR : Canonical R)
    (Reject : ∀ k, safe.accept (safe.read 0 (encode x L R ++ zeros k))=false) :
    ¬ Stable (a x (pre L zeroSide) (pre R zeroSide)) := by
  rintro ⟨y,l,r,E,A,B,P0,P1,P2,P3,G,_,_⟩
  have X : x=y := congrArg Zip.bit E
  subst y
  have R' : R=r := canonicalUnique (congrArg Zip.r E) CR (acceptedCanonicalRight A)
  rw [←R'] at A B P0 P1 P2 P3 G
  obtain ⟨k,K⟩ := padCanonicalLeft CL (congrArg Zip.l E).symm
  have T : safe.accept (safe.read 0 (encode x l R))=true := by
    have U0 : BB6.F368.LateDoubleKCertificate.base.accept
        (BB6.F368.LateDoubleKCertificate.base.read 0 (encode x l R))=true := by
      rw [BB6.F368.FramedFatalCertificate.wordSafeIff _ (encodeAlpha _ _ _),A,B]; rfl
    have U1 : BB6.F368.TrailingParametricCertificate.base.accept (BB6.F368.TrailingParametricCertificate.base.read 0 (encode x l R))=true := by
      rw [BB6.F368.LateDoubleKCertificate.wordSafeIff _ (encodeAlpha _ _ _),U0,P0]; rfl
    have U2 : BB6.F368.PurePairLeft10Certificate.base.accept (BB6.F368.PurePairLeft10Certificate.base.read 0 (encode x l R))=true := by
      rw [BB6.F368.TrailingParametricCertificate.wordSafeIff _ (encodeAlpha _ _ _),U1,P1]; rfl
    have U3 : BB6.F368.PhaseParserCertificate.base.accept (BB6.F368.PhaseParserCertificate.base.read 0 (encode x l R))=true := by
      rw [BB6.F368.PurePairLeft10Certificate.wordSafeIff _ (encodeAlpha _ _ _),U2,P2]; rfl
    have U : base.accept (base.read 0 (encode x l R))=true := by
      rw [BB6.F368.PhaseParserCertificate.wordSafeIff _ (encodeAlpha _ _ _),U3,P3]; rfl
    rw [wordSafeIff _ (encodeAlpha _ _ _),U,G]; rfl
  have J : encode x l R=encode x L R++zeros k := by
    unfold encode
    rw [K]
    simp only [List.append_assoc]
  rw [J,Reject] at T
  contradiction

private theorem bitsLayer (xs : List Bool) (i q : Nat)
    (H : xs.length+i≤7) (Q : q∈layers.getD i []) :
    safe.read q (bits xs)∈rayZeros := by
  induction xs generalizing i q with
  | nil =>
    exact of_decide_eq_true (List.all_eq_true.mp (layerEnd i (by simpa using H)) _ Q)
  | cons x xs ih =>
    have T : i<7 := by simp at H; omega
    have V := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (boundedSteps i T) _ Q)
    have H' : xs.length+(i+1)≤7 := by simp at H; omega
    cases x
    · exact ih (i+1) _ H' (of_decide_eq_true V.1)
    · exact ih (i+1) _ H' (of_decide_eq_true V.2)

private theorem zeroReject (j q : Nat) (Q : q∈rayZeros) :
    safe.accept (safe.read q (zeros j))=false := by
  induction j generalizing q with
  | zero =>
    change safe.accept q=false
    simpa using List.all_eq_true.mp rayZerosReject q Q
  | succ j ih =>
    change safe.accept (safe.read (safe.next q 0) (zeros j))=false
    exact ih _ (of_decide_eq_true (List.all_eq_true.mp rayZerosClosed _ Q))
open BB6.F368.PhaseGap (rightInput gapClock)

private theorem pairedReach (m g : Nat) (H : g≤6) :
    safe.read (safe.read 0 (tagBlock++powWord gapBlock g++tagBlock)) (powWord rayBlock m) ∈ rayStates := by
  induction m with
  | zero => exact rayStart g H
  | succ m ih =>
    rw [powWord,readAppend]
    exact of_decide_eq_true (List.all_eq_true.mp rayCycle _ ih)

private theorem strideCommute (m : Nat) :
    [1,0]++powWord ([1,0,1,0,1,0] : List Nat) m =
      powWord [1,0,1,0,1,0] m++[1,0] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [powWord,←List.append_assoc [1,0],ih,List.append_assoc,List.append_assoc]
    rfl

private theorem encodePaired (m g : Nat) (L : List Bool) :
    encode false (left++L) (rightInput m g)=
      (((tagBlock++powWord gapBlock g++tagBlock)++powWord rayBlock m)++rayEnd)++bits L := by
  simp only [encode,rightInput,bits,List.reverse_append,List.map_append,List.append_assoc,powReverse,powMap]
  change tagBlock ++ (powWord gapBlock g ++ (tagBlock ++ ([1,0] ++
    (powWord rayBlock m ++ ([1,0,1,2,0,0,1,1]++bits L))))) = _
  have C : [1,0]++powWord rayBlock m=powWord rayBlock m++[1,0] := strideCommute m
  rw [←List.append_assoc [1,0],C,List.append_assoc]
  rfl

theorem pairedWidth10Absent (m g : Nat) (L : List Bool) (HG : g≤6) (HL : L.length≤7)
    (CL : Canonical (left++L)) :
    ¬ Stable (a false (pre (left++L) zeroSide) (pre (rightInput m g) zeroSide)) := by
  refine liftFrame false _ _ CL ?_ ?_
  · refine Or.inr ⟨p++powWord block m++pair++k++powWord pair g++[false,true,true,true,false],?_⟩
    simp [rightInput,k,List.append_assoc]
  · intro j
    rw [encodePaired,readAppend,readAppend,readAppend,readAppend]
    have Q := of_decide_eq_true (List.all_eq_true.mp rayEnds _ (pairedReach m g HG))
    exact zeroReject j _ (bitsLayer L 0 _ (by simpa using HL) Q)

theorem pairedWidth10StopButNotAnchored (m g k' : Nat) (L : List Bool)
    (HG : g≤6) (HL : L.length≤7) (CL : Canonical (left++L)) :
    (∃ J K, zrun (77+14*m+14*g)
      (a false (pre (left++L) zeroSide) (pre (rightInput m g) zeroSide))=some (d1 J K)) ∧
    ¬ StableTrail k' (a false (pre (left++L) zeroSide) (pre (rightInput m g) zeroSide)) := by
  refine ⟨?_,fun h=>pairedWidth10Absent m g L HG HL CL (stableOfTrail h)⟩
  rw [preAppend]
  exact ⟨_,_,gapClock m g _⟩

#print axioms pairedWidth10StopButNotAnchored
#print axioms authenticPairedTrail
end BB6.F368.PhasePairedCut
