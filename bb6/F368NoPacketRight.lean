import F368AuthenticAllowed
import F368NoPacketRightCertificate

namespace BB6.F368.NoPacketRight
open BB6.F368.TwoSweep
open BB6.F368.BufferedWire
open BB6.F368.CodeWords
open BB6.F368.CanonicalPath
open BB6.F368.AuthenticAllowed
open BB6.F368.FiniteProduct
open BB6.F368.CompactProduct (CompactDFA)
open BB6.F368.NoPacketRightCertificate (safe target noWordPK)
open BB6.F368.FatalProductCertificate (allowed model)
open BB6.F368.RightLanguage (Lang)
open BB6.F368.BufferedTable (decode numericRows)
open BB6.F368.SymbolicOuter (numericPath numericFinish)

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def pk : List Bool := [true,false,true,false,true,true,true,false,true]

private theorem readAppend (d : CompactDFA) (q : Nat) (as bs : List Nat) :
    d.read q (as++bs)=d.read (d.read q as) bs := List.foldl_append

private theorem targetRoot (i : Nat) : target.read 0 (zeros i)=0 := by
  induction i with
  | zero => rfl
  | succ i =>
    change target.read (target.next 0 0) (zeros i)=0
    exact ‹target.read 0 (zeros i)=0›

private theorem targetBits (l : List Bool) : target.read 11 (bits l)=11 := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> exact ih

private theorem targetZeros (j : Nat) : target.read 11 (zeros j)=11 := by
  induction j with
  | zero => rfl
  | succ j =>
    change target.read (target.next 11 0) (zeros j)=11
    exact ‹target.read 11 (zeros j)=11›

private theorem targetPadded (i j : Nat) (ell : List Bool) :
    target.accept (target.read 0 (zeros i++encode true ell pk++zeros j))=true := by
  rw [show encode true ell pk=(bits pk.reverse++[2,1])++bits ell by rfl]
  simp only [readAppend,targetRoot]
  rw [show target.read (target.read 0 (bits pk.reverse)) [2,1]=11 by decide,targetBits,targetZeros] <;> rfl

private theorem wordGuards {u w : List Nat} (S : sees u w)
    (alpha : ∀ b∈u,b∈[0,1,2]) (A : allowed.accept (allowed.read 0 u)=true)
    : target.accept (target.read 0 w)=false := by
  obtain ⟨i,s,out,fin,H,F,rfl⟩ := S
  have Q : ∃ j, decode.getD j none=some i.state ∧ (j,bits i.padding)∈model.entries := by
    cases i
    · exact ⟨0,rfl,by decide⟩
    · exact ⟨1,rfl,by decide⟩
    · exact ⟨2,rfl,by decide⟩
  obtain ⟨j,J,E⟩ := Q
  obtain ⟨k,K,P⟩ := numericPath numericRows J H
  exact noWordPK E P (numericFinish numericRows K F) alpha A

def NoPK (c : Zip) : Prop := c.bit≠true ∨ c.r≠pre pk zeroSide

theorem nextNoPK {c : Zip} (H : Anchor c) :
    (∃ n J K, 0<n ∧ zrun n c=some (d1 J K)) ∨
    (∃ n d, 0<n ∧ zrun n c=some d ∧ Anchor d ∧ NoPK d) := by
  obtain ⟨x,ell,rho,rfl,A,pr,lang⟩ := H
  obtain ⟨vs,v,ts,rfl⟩ := canonicalInputSplit rho (acceptedCanonicalRight A) pr lang
  rcases canonicalPhysicalPaths x v ell vs ts pr lang with stop|ret
  · exact Or.inl stop
  · obtain ⟨n,h,lo,ro,N,Z,S,langOut,prOut⟩ := ret
    have T := wordGuards S (encodeAlpha _ _ _) A
    obtain ⟨i,j,u,U,AU⟩ := wordsClosed S (encodeAlpha _ _ _) (encodeAlpha _ _ _) A
    obtain ⟨lc,rc,E,L,R⟩ := removePadding h lo ro i j u U (acceptedHasHead AU)
    rw [E] at AU
    have Q : NoPK (a h (pre lc zeroSide) (pre rc zeroSide)) := by
      by_cases TrueHead : h=true
      · subst h
        right
        intro Eq
        have C : Canonical pk := Or.inr ⟨[true,false,true,false,true,true,true,false],rfl⟩
        have Rc := canonicalUnique Eq (acceptedCanonicalRight AU) C
        subst rc
        rw [U,E,targetPadded] at T <;> contradiction
      · exact Or.inl TrueHead
    refine Or.inr ⟨n,_,N,Z,⟨h,lc,rc,?_,AU,prOut,langOut⟩,?_⟩
    · rw [L,R]
    · rwa [← L,← R]

def seed := a false zeroSide (pre [true,false,true] zeroSide)

theorem seedAnchor : Anchor seed := by
  refine ⟨false,[],[true,false,true],rfl,by unfold accepted; decide,⟨zeroSide,rfl⟩,?_⟩
  exact ⟨[true,false,true],rfl,Or.inl rfl⟩

inductive Trail : Nat → Zip → Prop
  | seed : Trail 0 NoPacketRight.seed
  | next {m n : Nat} {c d : Zip} :
      Trail m c → Anchor d → NoPK d → 0<n → zrun n c=some d → Trail (m+1) d

theorem trailProperties {m : Nat} {c : Zip} (T : Trail m c) :
    Anchor c ∧ NoPK c := by
  cases T with
  | seed => exact ⟨seedAnchor,Or.inl (by decide)⟩
  | next _ S P _ _ => exact ⟨S,P⟩

theorem trailRooted {m : Nat} {c : Zip} (T : Trail m c) :
    ∃ t, zrun t (readRaw BB6.F368.RawFour.blank)=some c := by
  induction T with
  | seed => exact ⟨7,blankSeven⟩
  | @next m n c d H A B N Z ih =>
    obtain ⟨t,P⟩ := ih
    exact ⟨t+n,by rw [zrunAdd,P,Option.bind_some]; exact Z⟩

theorem authenticTrail (m : Nat) :
    (∃ n J K, zrun n (readRaw BB6.F368.RawFour.blank)=some (d1 J K)) ∨
      (∃ c, Trail m c) := by
  induction m with
  | zero => exact Or.inr ⟨seed,.seed⟩
  | succ m ih =>
    rcases ih with H|⟨c,C⟩
    · exact Or.inl H
    · rcases nextNoPK (trailProperties C).1 with hit|ret
      · obtain ⟨n,J,K,_,Z⟩ := hit
        obtain ⟨t,T⟩ := trailRooted C
        exact Or.inl ⟨t+n,J,K,by rw [zrunAdd,T,Option.bind_some]; exact Z⟩
      · obtain ⟨n,d,N,Z,D,P⟩ := ret
        exact Or.inr ⟨d,.next C D P N Z⟩

#print axioms nextNoPK
#print axioms authenticTrail
end BB6.F368.NoPacketRight
