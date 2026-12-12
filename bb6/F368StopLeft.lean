import F368StopLeftCertificate
import F368StopRecognizer
import F368AuthenticAllowed

/- All-scale connector exclusion and a direct-stop left-word guard.
These are statements about selected successful literal boundaries,
not a blanket exclusion of D1 from blank. -/
namespace BB6.F368.StopLeft
open BB6.F368.TwoSweep
open BB6.F368.BufferedWire
open BB6.F368.CodeWords
open BB6.F368.CanonicalPath
open BB6.F368.FiniteProduct
open BB6.F368.CompactProduct (CompactDFA)
open BB6.F368.AuthenticAllowed
open BB6.F368.StopLeftCertificate
open BB6.F368.StopRecognizer (recognizesClassifiedStop)
open BB6.F368.ClassifiedEpisode (bankState classifiedPhysicalPaths)
open BB6.F368.StopLeftShape (encodedLeftShort exceptional)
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

def Stable (c : Zip) : Prop :=
  ∃ (x : Bool) (ell rho : List Bool), c=a x (pre ell zeroSide) (pre rho zeroSide) ∧
    accepted x ell rho ∧ banned.accept (banned.read 0 (encode x ell rho))=false ∧
    Prefix101 c.r ∧ Lang c.r

private theorem noWord {u w : List Nat} (S : sees u w)
    (alpha : ∀ b∈u,b∈[0,1,2])
    (A : allowed.accept (allowed.read 0 u)=true)
    (B : banned.accept (banned.read 0 u)=false) :
    banned.accept (banned.read 0 w)=false := by
  obtain ⟨i,s,out,fin,H,F,rfl⟩ := S
  have Q : ∃ j, decode.getD j none=some i.state ∧ (j,bits i.padding)∈model.entries := by
    cases i
    · exact ⟨0,rfl,by decide⟩
    · exact ⟨1,rfl,by decide⟩
    · exact ⟨2,rfl,by decide⟩
  obtain ⟨j,J,E⟩ := Q
  obtain ⟨k,K,P⟩ := numericPath numericRows J H
  exact noWordOutput E P (numericFinish numericRows K F) alpha
    (by rw [wordSafeIff _ alpha,A,B]; rfl)


theorem shortLeftReturns {c : Zip} (H : Stable c)
    (short : ∀ x ell rho, c=a x (pre ell zeroSide) (pre rho zeroSide) →
      accepted x ell rho → ell.length≤6 ∧ ¬ exceptional x ell) :
    ∃ n d, 0<n ∧ zrun n c=some d ∧ Stable d := by
  obtain ⟨x,ell,rho,rfl,A,B,pr,lang⟩ := H
  have W := short x ell rho rfl A
  obtain ⟨vs,v,ts,rfl⟩ := canonicalInputSplit rho (acceptedCanonicalRight A) pr lang
  have safeWord : safe.accept (safe.read 0 (encode x ell (inputRight vs v ts)))=true := by
    rw [wordSafeIff _ (encodeAlpha _ _ _),A,B]; rfl
  rcases classifiedPhysicalPaths x v ell vs ts pr lang with stop|ret
  · exact False.elim (noStopAtLeftBound _ (encodeAlpha _ _ _) safeWord
      (encodedLeftShort _ _ _ W.1 W.2) (recognizesClassifiedStop _ _ _ _ _ pr stop.1))
  · obtain ⟨_,n,h,lo,ro,N,Z,S,langOut,prOut⟩ := ret
    have J := noWord S (encodeAlpha _ _ _) A B
    obtain ⟨i,j,u,U,AU⟩ := wordsClosed S (encodeAlpha _ _ _) (encodeAlpha _ _ _) A
    have K := unpadReject i j U J
    obtain ⟨lc,rc,E,L,R⟩ := removePadding h lo ro i j u U (acceptedHasHead AU)
    rw [E] at AU K
    refine ⟨n,_,N,Z,h,lc,rc,?_,AU,K,prOut,langOut⟩
    rw [L,R]

def seed := a false zeroSide (pre [true,false,true] zeroSide)

theorem seedStable : Stable seed := by
  refine ⟨false,[],[true,false,true],rfl,by unfold accepted; decide,by decide,⟨zeroSide,rfl⟩,?_⟩
  exact ⟨[true,false,true],rfl,Or.inl rfl⟩

theorem seedFromBlank : zrun 7 (readRaw BB6.F368.RawFour.blank)=some seed := blankSeven

#print axioms seedStable
#print axioms seedFromBlank
#print axioms shortLeftReturns
end BB6.F368.StopLeft
