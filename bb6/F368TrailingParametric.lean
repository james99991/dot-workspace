import F368LateDoubleK
import F368LateDoubleKTrailing
import F368TrailingParametricCertificate
import F368LateDoubleKClock
import F368AuthenticAllowed

namespace BB6.F368.TrailingParametric
open BB6.F368.TwoSweep
open BB6.F368.BufferedWire
open BB6.F368.CodeWords
open BB6.F368.CanonicalPath
open BB6.F368.FiniteProduct
open BB6.F368.CompactProduct (CompactDFA)
open BB6.F368.AuthenticAllowed
open BB6.F368.FramedFatalCertificate (banned bannedSize padRoot padEnd bannedOutside noWordOutput)
open BB6.F368.TrailingParametricCertificate
open BB6.F368.LateDoubleK (left1 left2)
open BB6.F368.LateDoubleKClock (p pair block k right)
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

def Stable (c : Zip) : Prop :=
  ∃ (x : Bool) (ell rho : List Bool), c=a x (pre ell zeroSide) (pre rho zeroSide) ∧
    accepted x ell rho ∧ banned.accept (banned.read 0 (encode x ell rho))=false ∧
    BB6.F368.LateDoubleKCertificate.guard.accept (BB6.F368.LateDoubleKCertificate.guard.read 0 (encode x ell rho))=false ∧
    guard.accept (guard.read 0 (encode x ell rho))=false ∧
    Prefix101 c.r ∧ Lang c.r

private theorem noWords {u w : List Nat} (S : sees u w)
    (alpha : ∀ b∈u,b∈[0,1,2])
    (A : allowed.accept (allowed.read 0 u)=true)
    (B : banned.accept (banned.read 0 u)=false)
    (P0 : BB6.F368.LateDoubleKCertificate.guard.accept (BB6.F368.LateDoubleKCertificate.guard.read 0 u)=false)
    (G : guard.accept (guard.read 0 u)=false) :
    banned.accept (banned.read 0 w)=false ∧
    BB6.F368.LateDoubleKCertificate.guard.accept (BB6.F368.LateDoubleKCertificate.guard.read 0 w)=false ∧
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
  have V0 : base.accept (base.read 0 u)=true := by
    rw [BB6.F368.LateDoubleKCertificate.wordSafeIff _ alpha,T,P0]; rfl
  have V : safe.accept (safe.read 0 u)=true := by rw [wordSafeIff _ alpha,V0,G]; rfl
  exact ⟨noWordOutput E P (numericFinish numericRows K F) alpha T,
    BB6.F368.LateDoubleKCertificate.noWordLate E P (numericFinish numericRows K F) alpha V0,
    noWordTrailing E P (numericFinish numericRows K F) alpha V⟩

theorem nextStable {c : Zip} (H : Stable c) :
    (∃ n J K, 0<n ∧ zrun n c=some (d1 J K)) ∨
    (∃ n d, 0<n ∧ zrun n c=some d ∧ Stable d) := by
  obtain ⟨x,ell,rho,rfl,A,B,P0,G,pr,lang⟩ := H
  obtain ⟨vs,v,ts,rfl⟩ := canonicalInputSplit rho (acceptedCanonicalRight A) pr lang
  rcases canonicalPhysicalPaths x v ell vs ts pr lang with stop|ret
  · exact Or.inl stop
  · obtain ⟨n,h,lo,ro,N,Z,S,langOut,prOut⟩ := ret
    have ⟨J,J0,M⟩ := noWords S (encodeAlpha _ _ _) A B P0 G
    obtain ⟨i,j,u,U,AU⟩ := wordsClosed S (encodeAlpha _ _ _) (encodeAlpha _ _ _) A
    have K := unpadReject i j U J
    have K0 := unpadPrior i j U J0
    have V := unpadLate i j U M
    obtain ⟨lc,rc,E,L,R⟩ := removePadding h lo ro i j u U (acceptedHasHead AU)
    rw [E] at AU K K0 V
    refine Or.inr ⟨n,_,N,Z,h,lc,rc,?_,AU,K,K0,V,prOut,langOut⟩
    rw [L,R]

private def root := a false zeroSide (pre [true,false,true] zeroSide)
private theorem rootStable : Stable root := by
  refine ⟨false,[],[true,false,true],rfl,by unfold accepted; decide,by decide,by decide,by decide,⟨zeroSide,rfl⟩,?_⟩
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

theorem authenticStableTrail (m : Nat) :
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

private theorem liftFrame (x : Bool) (L R : List Bool)
    (CL : Canonical L) (CR : Canonical R)
    (Reject : ∀ k, safe.accept (safe.read 0 (encode x L R ++ zeros k))=false) :
    ¬ Stable (a x (pre L zeroSide) (pre R zeroSide)) := by
  rintro ⟨y,l,r,E,A,B,P0,G,_,_⟩
  have X : x=y := congrArg Zip.bit E
  subst y
  have R' : R=r := canonicalUnique (congrArg Zip.r E) CR (acceptedCanonicalRight A)
  rw [←R'] at A B P0 G
  obtain ⟨k,K⟩ := padCanonicalLeft CL (congrArg Zip.l E).symm
  have T : safe.accept (safe.read 0 (encode x l R))=true := by
    have U0 : BB6.F368.LateDoubleKCertificate.base.accept
        (BB6.F368.LateDoubleKCertificate.base.read 0 (encode x l R))=true := by
      rw [BB6.F368.FramedFatalCertificate.wordSafeIff _ (encodeAlpha _ _ _),A,B]; rfl
    have U : base.accept (base.read 0 (encode x l R))=true := by
      rw [BB6.F368.LateDoubleKCertificate.wordSafeIff _ (encodeAlpha _ _ _),U0,P0]; rfl
    rw [wordSafeIff _ (encodeAlpha _ _ _),U,G]; rfl
  have J : encode x l R=encode x L R++zeros k := by
    unfold encode
    rw [K]
    simp only [List.append_assoc]
  rw [J,Reject] at T
  contradiction

private theorem leadReach (t : Nat) :
    safe.read 0 (powWord rayBlock t) ∈ leading := by
  induction t with
  | zero => exact leadingStart
  | succ t ih =>
    rw [powWord,readAppend]
    exact of_decide_eq_true (List.all_eq_true.mp leadingCycle _ ih)

private theorem rayReach (m t : Nat) :
    safe.read 0 ((powWord rayBlock t++rayPrefix)++powWord rayBlock m) ∈ rayStates := by
  induction m with
  | zero =>
    rw [powWord,List.append_nil,readAppend]
    exact of_decide_eq_true (List.all_eq_true.mp rayStart _ (leadReach t))
  | succ m ih =>
    rw [powWord,←List.append_assoc,readAppend]
    exact of_decide_eq_true (List.all_eq_true.mp rayCycle _ ih)

private theorem zeroReject (j q : Nat) (Q : q∈rayZeros) :
    safe.accept (safe.read q (zeros j))=false := by
  induction j generalizing q with
  | zero =>
    change safe.accept q=false
    simpa using List.all_eq_true.mp rayZerosReject q Q
  | succ j ih =>
    change safe.accept (safe.read (safe.next q 0) (zeros j))=false
    exact ih _ (of_decide_eq_true (List.all_eq_true.mp rayZerosClosed _ Q))

private theorem strideCommute (m : Nat) :
    [1,0]++powWord ([1,0,1,0,1,0] : List Nat) m =
      powWord [1,0,1,0,1,0] m++[1,0] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [powWord,←List.append_assoc [1,0],ih,List.append_assoc,List.append_assoc]
    rfl

private theorem encode1 (m : Nat) :
    encode false left1 (right m)=(rayPrefix++powWord rayBlock m)++rayEnd1 := by
  simp [encode,right,bits,powReverse,powMap,List.reverse_append,List.append_assoc,
    p,pair,block,k,left1,bit,rayPrefix,rayBlock,rayEnd1]
  change ([1,0]++powWord [1,0,1,0,1,0] m)++[1,0,1,2,0,0,1,1,0,1] =
    powWord [1,0,1,0,1,0] m++([1,0]++[1,0,1,2,0,0,1,1,0,1])
  rw [strideCommute,List.append_assoc]

private theorem encode2 (m : Nat) :
    encode false left2 (right m)=(rayPrefix++powWord rayBlock m)++rayEnd2 := by
  simp [encode,right,bits,powReverse,powMap,List.reverse_append,List.append_assoc,
    p,pair,block,k,left2,bit,rayPrefix,rayBlock,rayEnd2]
  change ([1,0]++powWord [1,0,1,0,1,0] m)++[1,0,1,2,0,0,1,1,0,0,1] =
    powWord [1,0,1,0,1,0] m++([1,0]++[1,0,1,2,0,0,1,1,0,0,1])
  rw [strideCommute,List.append_assoc]

def frameRight (m t : Nat) : List Bool := right m++powWord block t

private theorem encodeFrame (L : List Bool) (m t : Nat) :
    encode false L (frameRight m t)=powWord rayBlock t++encode false L (right m) := by
  simp [frameRight,encode,bits,List.reverse_append,powReverse,powMap,List.append_assoc,block,bit,rayBlock]

private theorem frameCanonical (m t : Nat) : Canonical (frameRight m t) := by
  cases t with
  | zero =>
    refine Or.inr ⟨p++powWord block m++pair++k++[false,true,true,true,false],?_⟩
    simp [frameRight,powWord,right,k,List.append_assoc]
  | succ k =>
    refine Or.inr ⟨right m++powWord block k++[false,true,false,true,false],?_⟩
    simp [frameRight,powWord,List.append_assoc,block]

theorem parametricLeft1Absent (m t : Nat) :
    ¬ Stable (a false (pre left1 zeroSide) (pre (frameRight m t) zeroSide)) := by
  refine liftFrame false left1 (frameRight m t) (Or.inr ⟨[false,true,true,false],rfl⟩)
    (frameCanonical m t) ?_
  intro j
  rw [encodeFrame,encode1,←List.append_assoc (powWord rayBlock t),
    ←List.append_assoc (powWord rayBlock t),readAppend,readAppend]
  exact zeroReject j _ (of_decide_eq_true (List.all_eq_true.mp rayEnd1Close _ (rayReach m t)))

theorem parametricLeft2Absent (m t : Nat) :
    ¬ Stable (a false (pre left2 zeroSide) (pre (frameRight m t) zeroSide)) := by
  refine liftFrame false left2 (frameRight m t) (Or.inr ⟨[false,true,true,false,false],rfl⟩)
    (frameCanonical m t) ?_
  intro j
  rw [encodeFrame,encode2,←List.append_assoc (powWord rayBlock t),
    ←List.append_assoc (powWord rayBlock t),readAppend,readAppend]
  exact zeroReject j _ (of_decide_eq_true (List.all_eq_true.mp rayEnd2Close _ (rayReach m t)))

theorem parametricStopButNotAnchored (m t n : Nat)
    (L : List Bool) (H : L=left1 ∨ L=left2) :
    (∃ J K, zrun (77+14*m+14*t) (a false (pre L zeroSide) (pre (frameRight m t) zeroSide)) =
      some (d1 J K)) ∧
    ¬ StableTrail n (a false (pre L zeroSide) (pre (frameRight m t) zeroSide)) := by
  have R : pre (frameRight m t) zeroSide=pre (right m) (pre (powWord block t) zeroSide) := preAppend _ _ _
  rcases H with rfl|rfl
  · refine ⟨?_,fun h => parametricLeft1Absent m t (stableOfTrail h)⟩
    rw [R]
    exact ⟨_,_,LateDoubleKTrailing.trailingStop m t (pre [false,true] zeroSide)⟩
  · refine ⟨?_,fun h => parametricLeft2Absent m t (stableOfTrail h)⟩
    rw [R]
    exact ⟨_,_,LateDoubleKTrailing.trailingStop m t (pre [false,false,true] zeroSide)⟩

#print axioms parametricStopButNotAnchored
#print axioms authenticStableTrail
end BB6.F368.TrailingParametric
