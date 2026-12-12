import F368AllowedClosure
import F368BufferedTable
import F368CodeWords

/- A blank-rooted physical invariant for the successful F368
episode boundaries. The alternate D1 edge remains open: this
is not a whole-machine nonhalting proof. -/
namespace BB6.F368.AuthenticAllowed
open BB6.F368.TwoSweep
open BB6.F368.BufferedWire
open BB6.F368.CanonicalPath
open BB6.F368.CodeWords
open BB6.F368.FiniteProduct
open BB6.F368.FatalProductCertificate (allowed model forbiddenPadded)
open BB6.F368.BufferedTable (decode numericRows)
open BB6.F368.AllowedClosure (outside paddedAllowed subsets)
open BB6.F368.RightLanguage (Lang)
open BB6.F368.SymbolicOuter (numericPath numericFinish)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def accepted (h : Bool) (ell rho : List Bool) : Prop :=
  allowed.accept (allowed.read 0 (encode h ell rho))=true

private theorem rootHasRow (i : Root) :
    ∃ j, decode.getD j none=some i.state ∧ (j,bits i.padding)∈model.entries := by
  cases i
  · exact ⟨0,rfl,by decide⟩
  · exact ⟨1,rfl,by decide⟩
  · exact ⟨2,rfl,by decide⟩

private theorem complementChecked :
    (List.range subsets.size).all (fun q => decide (outside.accept q = !paddedAllowed.accept q))=true := by
  decide

private theorem padAcceptOfOutside (w : List Nat) (a : ∀ b∈w,b∈[0,1,2])
    (h : outside.accept (outside.read 0 w)=false) :
    paddedAllowed.accept (paddedAllowed.read 0 w)=true := by
  have I (p : PaddingSound.Pos) (hp : p∈PaddingSound.members subsets 0) :
      PaddingSound.Meaning allowed [] p := by
    have H : PaddingSound.members subsets 0=[.before] := rfl
    rw [H] at hp
    have C := List.mem_singleton.mp hp
    subst p
    exact ⟨0,rfl⟩
  obtain ⟨bound,_⟩ := PaddingSound.walkMeaning AllowedClosure.subsetProof (by decide : 0<subsets.size) a I
  have Q : outside.read 0 w=paddedAllowed.read 0 w := rfl
  rw [Q,of_decide_eq_true (List.all_eq_true.mp complementChecked _ (List.mem_range.mpr bound))] at h
  cases P : paddedAllowed.accept (paddedAllowed.read 0 w) <;> simp [P] at h ⊢

theorem wordsClosed {u w : List Nat} (path : sees u w)
    (alpha : ∀ b∈w,b∈[0,1,2]) (alphaIn : ∀ b∈u,b∈[0,1,2]) (input : allowed.accept (allowed.read 0 u)=true) :
    ∃ i j v, w=CodeWords.zeros i++v++CodeWords.zeros j ∧
      allowed.accept (allowed.read 0 v)=true := by
  obtain ⟨i,s,out,fin,H,F,rfl⟩ := path
  obtain ⟨j,J,M⟩ := rootHasRow i
  obtain ⟨k,K,P⟩ := numericPath numericRows J H
  have D := AllowedClosure.wordClosed M P (numericFinish numericRows K F) alphaIn input
  exact AllowedClosure.paddedMeaning alpha (padAcceptOfOutside _ alpha D)

private theorem next2Rejects : (List.range allowed.table.size).all
    (fun q => !(allowed.accept (allowed.next q 2)))=true := by decide

private theorem next2RejectsAll (q : Nat) : allowed.accept (allowed.next q 2)=false := by
  by_cases H : q<allowed.table.size
  · have K := List.all_eq_true.mp next2Rejects q (List.mem_range.mpr H)
    cases P : allowed.accept (allowed.next q 2) <;> simp [P] at K ⊢
  · have K : allowed.next q 2=0 := by simp [DFA.next,Array.getD,H]
    rw [K]; rfl

theorem acceptedHasHead {u : List Nat} (H : allowed.accept (allowed.read 0 u)=true) :
    ∀ p, u≠p++[2] := by
  intro p E
  rw [E,PaddingSound.readSnoc,next2RejectsAll] at H
  contradiction

private theorem sink (b : Nat) (hb : b∈[0,1,2]) : allowed.next 1 b=1 := by
  simp at hb
  rcases hb with rfl|rfl|rfl <;> rfl

private theorem sinkTail (bs : List Nat) (h : ∀ b∈bs,b∈[0,1,2]) :
    allowed.read 1 bs=1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change allowed.read (allowed.next 1 b) bs=1
    rw [sink b (h b (by simp))]
    exact ih fun c C => h c (by simp [C])

theorem noLeadingZero (w : List Nat) (h : ∀ b∈w,b∈[0,1,2]) :
    allowed.accept (allowed.read 0 (0::w))=false := by
  change allowed.accept (allowed.read 1 w)=false
  rw [sinkTail w h]; rfl

theorem acceptedCanonicalRight {x : Bool} {ell rho : List Bool} (A : accepted x ell rho) :
    Canonical rho := by
  rcases H : rho.reverse with _|⟨b,rest⟩
  · exact Or.inl (List.reverse_eq_nil_iff.mp H)
  · cases b with
    | false =>
      unfold accepted encode at A
      rw [H] at A
      change allowed.accept (allowed.read 0 (0::(bits rest++[2,bit x]++bits ell)))=true at A
      have K : ∀ b∈bits rest++[2,bit x]++bits ell,b∈[0,1,2] := by
        intro b B
        apply encodeAlpha x ell rho b
        rw [encode,H]
        exact List.mem_cons.mpr (Or.inr B)
      rw [noLeadingZero _ K] at A
      contradiction
    | true =>
      apply Or.inr
      refine ⟨rest.reverse,?_⟩
      have E := congrArg List.reverse H
      simpa using E

def Anchor (c : Zip) : Prop :=
  ∃ (x : Bool) (ell rho : List Bool), c=a x (pre ell zeroSide) (pre rho zeroSide) ∧
    accepted x ell rho ∧ Prefix101 c.r ∧ Lang c.r

/-- At every anchor, the exact buffered episode either reaches
D1, or its literal A endpoint still belongs to the same 68-state
allowed language. Padding is removed without altering either tape. -/
theorem nextAnchor {c : Zip} (H : Anchor c) :
    (∃ n J K, 0<n ∧ zrun n c=some (d1 J K)) ∨
    (∃ n d, 0<n ∧ zrun n c=some d ∧ Anchor d) := by
  obtain ⟨x,ell,rho,rfl,A,pr,lang⟩ := H
  obtain ⟨vs,v,ts,rfl⟩ := canonicalInputSplit rho (acceptedCanonicalRight A) pr lang
  rcases canonicalPhysicalPaths x v ell vs ts pr lang with stop|ret
  · exact Or.inl stop
  · obtain ⟨n,h,lo,ro,N,Z,S,langOut,prOut⟩ := ret
    obtain ⟨i,j,u,U,AU⟩ := wordsClosed S (encodeAlpha _ _ _) (encodeAlpha _ _ _) A
    obtain ⟨lc,rc,E,L,R⟩ := removePadding h lo ro i j u U (acceptedHasHead AU)
    rw [E] at AU
    refine Or.inr ⟨n,_,N,Z,h,lc,rc,?_,AU,prOut,langOut⟩
    rw [L,R]

private def seedSide := BB6.F368.ThinGate.P zeroSide
private def seed := a false zeroSide seedSide

theorem seedAnchor : Anchor seed := by
  refine ⟨false,[],[true,false,true],rfl,by unfold accepted; decide,⟨zeroSide,rfl⟩,?_⟩
  exact ⟨[true,false,true],rfl,Or.inl rfl⟩

/-- Every length of the anchored episode orbit can be supplied
unless an actual D1 endpoint already exists on the blank run.
This disjunction deliberately does not choose either side. -/
inductive AnchorTrail : Nat → Zip → Prop
  | seed : AnchorTrail 0 seed
  | next {m n : Nat} {c d : Zip} :
      AnchorTrail m c → Anchor d → 0<n → zrun n c=some d → AnchorTrail (m+1) d

theorem trailAnchored {m : Nat} {c : Zip} (H : AnchorTrail m c) : Anchor c := by
  cases H with
  | seed => exact seedAnchor
  | next _ J _ _ => exact J

theorem trailRooted {m : Nat} {c : Zip} (H : AnchorTrail m c) :
    ∃ t, zrun t (readRaw BB6.F368.RawFour.blank)=some c := by
  induction H with
  | seed => exact ⟨7,blankSeven⟩
  | @next m n c d H A N Z ih =>
    obtain ⟨t,T⟩ := ih
    exact ⟨t+n,by rw [zrunAdd,T,Option.bind_some]; exact Z⟩

theorem authenticTrail (m : Nat) :
    (∃ n J K, zrun n (readRaw BB6.F368.RawFour.blank)=some (d1 J K)) ∨
    (∃ c, AnchorTrail m c) := by
  induction m with
  | zero => exact Or.inr ⟨seed,AnchorTrail.seed⟩
  | succ m ih =>
    rcases ih with H|⟨c,C⟩
    · exact Or.inl H
    · rcases nextAnchor (trailAnchored C) with hit|ret
      · obtain ⟨n,J,K,_,Z⟩ := hit
        obtain ⟨t,T⟩ := trailRooted C
        exact Or.inl ⟨t+n,J,K,by rw [zrunAdd,T,Option.bind_some]; exact Z⟩
      · obtain ⟨n,d,N,Z,D⟩ := ret
        exact Or.inr ⟨d,.next C D N Z⟩

#print axioms nextAnchor
#print axioms authenticTrail
def powWord {A : Type} (w : List A) : Nat → List A
  | 0 => []
  | n+1 => powWord w n ++ w

theorem powAppend {A : Type} (w : List A) (n : Nat) :
    w++powWord w n=powWord w (n+1) := by
  induction n with
  | zero => simp [powWord]
  | succ n ih =>
    change w++(powWord w n++w)=powWord w (n+1)++w
    rw [←List.append_assoc,ih]

theorem powReverse {A : Type} (w : List A) (n : Nat) :
    (powWord w n).reverse=powWord w.reverse n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powWord,List.reverse_append,ih,powAppend]

theorem powMap {A B : Type} (f : A → B) (w : List A) (n : Nat) :
    (powWord w n).map f=powWord (w.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powWord,List.map_append,ih]; rfl

theorem powTriple {A : Type} (w : List A) (m : Nat) :
    powWord w (3*m+2)=powWord w 2++powWord (w++w++w) m := by
  induction m with
  | zero => simp [powWord]
  | succ m ih =>
    rw [show 3*(m+1)+2=(3*m+2)+1+1+1 by omega]
    change ((powWord w (3*m+2)++w)++w)++w=powWord w 2++(powWord (w++w++w) m++(w++w++w))
    rw [ih]
    simp only [List.append_assoc]

def pWord : List Bool := [true,false,true]
def kWord : List Bool := [false,true,true,true,false,true]
def aWord : List Bool := [false,true]
def fatalRight (n m : Nat) : List Bool :=
  pWord++powWord kWord n++powWord aWord (3*m+2)++pWord

private def pBefore : List Nat := [1,0,1,1,0,1,0]
private def aCycle : List Nat := [1,0,1,0,1,0]
private def kCycle : List Nat := [1,0,1,1,1,0]
private def lastToken : List Nat := [1,0,1,2,0,1]

theorem fatalEncode (n m : Nat) (tail : List Bool) :
    encode false (true::tail) (fatalRight n m)=
      pBefore++powWord aCycle m++powWord kCycle n++lastToken++bits tail := by
  unfold encode fatalRight
  rw [List.reverse_append,List.reverse_append,List.reverse_append,powReverse,powReverse,powTriple]
  simp only [bits,List.map_append,powMap,List.append_assoc]
  rfl

private theorem readAppend (d : DFA) (q : Nat) (as bs : List Nat) :
    d.read q (as++bs)=d.read (d.read q as) bs := List.foldl_append

private theorem loopReads (w : List Nat) (h : ∀ q∈[19,1], allowed.read q w∈[19,1])
    (q n : Nat) (H : q∈[19,1]) :
    allowed.read q (powWord w n)∈[19,1] := by
  induction n with
  | zero => exact H
  | succ n ih => rw [powWord,readAppend]; exact h _ ih

private theorem keepA (q : Nat) (H : q∈[19,1]) : allowed.read q aCycle∈[19,1] := by
  simp at H
  rcases H with rfl|rfl <;> decide

private theorem keepK (q : Nat) (H : q∈[19,1]) : allowed.read q kCycle∈[19,1] := by
  simp at H
  rcases H with rfl|rfl <;> decide

private theorem finalTokenSink (q : Nat) (H : q∈[19,1]) : allowed.read q lastToken=1 := by
  simp at H
  rcases H with rfl|rfl <;> decide

/-- All scales of the final-P prepared halt family are outside
the anchored invariant. This is a true physical exclusion at
the selected episode boundaries, not at arbitrary A states. -/
theorem fatalWordReject (n m : Nat) (tail : List Bool) :
    allowed.accept (allowed.read 0 (encode false (true::tail) (fatalRight n m)))=false := by
  rw [fatalEncode,readAppend,readAppend,readAppend,readAppend]
  rw [finalTokenSink _ (loopReads kCycle keepK _ _ (loopReads aCycle keepA _ _ (by decide)))]
  rw [sinkTail _]
  · rfl
  · intro b H
    rcases bitsAlpha _ _ H with rfl|rfl <;> simp

theorem noFatalAnchor (n m : Nat) (L : Side) (hL : L 0=true) :
    ¬ Anchor (a false L (pre (fatalRight n m) zeroSide)) := by
  intro H
  obtain ⟨x,ell,rho,E,A,_,_⟩ := H
  have X : false=x := congrArg Zip.bit E
  subst x
  have R : pre (fatalRight n m) zeroSide=pre rho zeroSide := congrArg Zip.r E
  have C : Canonical (fatalRight n m) := by
    refine Or.inr ⟨pWord++powWord kWord n++powWord aWord (3*m+2)++[true,false],?_⟩
    simp only [fatalRight,List.append_assoc]
    rfl
  rw [←canonicalUnique R C (acceptedCanonicalRight A)] at A
  have LL : L=pre ell zeroSide := congrArg Zip.l E
  have LH : pre ell zeroSide 0=true := by rw [←LL]; exact hL
  cases ell with
  | nil => contradiction
  | cons b tail =>
    have B : b=true := LH
    subst b
    exact Bool.noConfusion (A.symm.trans (fatalWordReject _ _ _))

theorem fatalAbsentOnTrail (n m k : Nat) (L : Side) (hL : L 0=true) :
    ¬ AnchorTrail k (a false L (pre (fatalRight n m) zeroSide)) :=
  fun H => noFatalAnchor n m L hL (trailAnchored H)

#print axioms fatalAbsentOnTrail
def residualRight : List Bool := [true,false,true,false,true,true,false,true]
def residualLeft : List Bool := [false,true,true]

/-- The present invariant is not a nonhalt certificate. This
allowed but prepared configuration reaches undefined D1 after
19 defined moves, so ruling out the residual stopping region
requires genuine ancestry, not merely this language. -/
theorem residualStopIsAllowed :
    Anchor (a false (pre residualLeft zeroSide) (pre residualRight zeroSide)) ∧
    zrun 19 (a false (pre residualLeft zeroSide) (pre residualRight zeroSide)) =
      some (d1 zeroSide (pre [true,false,true,false,true,true,true,false,true,false,true] zeroSide)) := by
  refine ⟨⟨false,residualLeft,residualRight,rfl,by unfold accepted; decide,?_,?_⟩,rfl⟩
  · exact ⟨pre [false,true,true,false,true] zeroSide,rfl⟩
  · exact ⟨residualRight,rfl,Or.inl rfl⟩

#print axioms residualStopIsAllowed
end BB6.F368.AuthenticAllowed
