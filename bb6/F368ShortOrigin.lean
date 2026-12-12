import F368ShortRayCertificate
import F368AuthenticAllowed

/- The shortest prepared stopper in the 68-state allowed
language has no successful allowed predecessor, uniformly in
its unused left suffix. The output check is on literal tapes,
not on a sampled predecessor filter. -/
namespace BB6.F368.ShortOrigin
open BB6.F368.TwoSweep
open BB6.F368.BufferedWire
open BB6.F368.CodeWords
open BB6.F368.CanonicalPath
open BB6.F368.FiniteProduct
open BB6.F368.ShortRayCertificate
open BB6.F368.AuthenticAllowed
open BB6.F368.FatalProductCertificate (allowed model)
open BB6.F368.RightLanguage (Lang)
open BB6.F368.BufferedTable (decode numericRows)
open BB6.F368.SymbolicOuter (numericPath numericFinish)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem shortRayHalts (L : Side) :
    zrun 19 (a false (pre residualLeft L) (pre residualRight zeroSide)) =
      some (d1 L (pre [true,false,true,false,true,true,true,false,true,false,true] zeroSide)) := rfl

def Short (c : Zip) : Prop :=
  ∃ L, c=a false (pre residualLeft L) (pre residualRight zeroSide)

private theorem canonicalAppendZeros (as bs : List Bool) (C : Canonical as)
    (H : pre as zeroSide=pre bs zeroSide) :
    ∃ k, bs=as++List.replicate k false := by
  induction as generalizing bs with
  | nil =>
    induction bs with
    | nil => exact ⟨0,rfl⟩
    | cons b bs ih =>
      have B : b=false := (congrFun H 0).symm
      have E : pre [] zeroSide=pre bs zeroSide := congrArg pop H
      obtain ⟨k,K⟩ := ih E
      subst b
      exact ⟨k+1,by rw [K]; rfl⟩
  | cons a as ih =>
    cases bs with
    | nil => have J := canonicalZero C H; contradiction
    | cons b bs =>
      have B : a=b := congrFun H 0
      have E : pre as zeroSide=pre bs zeroSide := congrArg pop H
      obtain ⟨k,K⟩ := ih _ (canonicalCons C) E
      exact ⟨k,by rw [←B,K]; rfl⟩

private theorem leftPrefix {ls : List Bool} {L : Side}
    (H : pre ls zeroSide=pre residualLeft L) :
    ∃ tail, ls=residualLeft++tail := by
  cases ls with
  | nil =>
    have J := congrFun H 2
    contradiction
  | cons a ls =>
    cases ls with
    | nil =>
      have J := congrFun H 2
      contradiction
    | cons b ls =>
      cases ls with
      | nil =>
        have J := congrFun H 2
        contradiction
      | cons c tail =>
        have A : a=false := congrFun H 0
        have B : b=true := congrFun H 1
        have C : c=true := congrFun H 2
        exact ⟨tail,by rw [A,B,C]; rfl⟩

private def stamp : List Nat := [1,0,1,1,0,1,0,1,2,0,0,1,1]

private theorem readAppend (d : DFA) (q : Nat) (as bs : List Nat) :
    d.read q (as++bs)=d.read (d.read q as) bs := List.foldl_append

private theorem shortZeroLoop (k : Nat) : shortRay.read 0 (zeros k)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem shortLeftLoop (ls : List Bool) : shortRay.read 13 (bits ls)=13 := by
  induction ls with
  | nil => rfl
  | cons b ls ih => cases b <;> exact ih

private theorem encodeStamp (ls : List Bool) (k : Nat) :
    encode false (residualLeft++ls) (residualRight++List.replicate k false)=
      zeros k++stamp++bits ls := by
  have E : bits (List.replicate k false)=zeros k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change 0::bits (List.replicate k false)=0::zeros k
      rw [ih]
  unfold encode
  rw [List.reverse_append,revZeros]
  simp only [bits,List.map_append,List.append_assoc] at E ⊢
  rw [E]
  rfl

theorem shortWordAccepted {h : Bool} {ls rs : List Bool}
    (S : Short (a h (pre ls zeroSide) (pre rs zeroSide))) :
    shortRay.accept (shortRay.read 0 (encode h ls rs))=true := by
  obtain ⟨L,H⟩ := S
  have X : h=false := congrArg Zip.bit H
  subst h
  have R : pre rs zeroSide=pre residualRight zeroSide := congrArg Zip.r H
  have C : Canonical residualRight :=
    Or.inr ⟨[true,false,true,false,true,true,false],rfl⟩
  obtain ⟨k,K⟩ := canonicalAppendZeros _ _ C R.symm
  obtain ⟨tail,T⟩ := leftPrefix (congrArg Zip.l H)
  rw [K,T,encodeStamp,readAppend,readAppend,shortZeroLoop]
  change shortRay.accept (shortRay.read 13 (bits tail))=true
  rw [shortLeftLoop]; rfl

theorem noWordPredecessor {u w : List Nat} (S : sees u w)
    (alpha : ∀ b∈u,b∈[0,1,2]) (allowedInput : allowed.accept (allowed.read 0 u)=true) :
    shortRay.accept (shortRay.read 0 w)=false := by
  obtain ⟨i,s,out,fin,H,F,rfl⟩ := S
  have Q : ∃ j, decode.getD j none=some i.state ∧ (j,bits i.padding)∈model.entries := by
    cases i
    · exact ⟨0,rfl,by decide⟩
    · exact ⟨1,rfl,by decide⟩
    · exact ⟨2,rfl,by decide⟩
  obtain ⟨j,J,E⟩ := Q
  obtain ⟨k,K,P⟩ := numericPath numericRows J H
  exact noShortRayOutput E P (numericFinish numericRows K F) alpha allowedInput

theorem nextAnchorAvoidsShort {c : Zip} (H : Anchor c) :
    (∃ n J K, 0<n ∧ zrun n c=some (d1 J K)) ∨
    (∃ n d, 0<n ∧ zrun n c=some d ∧ Anchor d ∧ ¬ Short d) := by
  obtain ⟨x,ell,rho,rfl,A,pr,lang⟩ := H
  obtain ⟨vs,v,ts,rfl⟩ := canonicalInputSplit rho (acceptedCanonicalRight A) pr lang
  rcases canonicalPhysicalPaths x v ell vs ts pr lang with stop|ret
  · exact Or.inl stop
  · obtain ⟨n,h,lo,ro,N,Z,S,langOut,prOut⟩ := ret
    have HN : ¬Short (a h (pre lo zeroSide) (pre ro zeroSide)) := by
      intro G
      exact Bool.noConfusion ((shortWordAccepted G).symm.trans (noWordPredecessor S (encodeAlpha _ _ _) A))
    obtain ⟨i,j,u,U,AU⟩ := wordsClosed S (encodeAlpha _ _ _) (encodeAlpha _ _ _) A
    obtain ⟨lc,rc,E,L,R⟩ := removePadding h lo ro i j u U (acceptedHasHead AU)
    rw [E] at AU
    refine Or.inr ⟨n,_,N,Z,⟨h,lc,rc,?_,AU,prOut,langOut⟩,HN⟩
    rw [L,R]

/-- Every length of the literal boundary orbit can be supplied
with an endpoint outside this entire second halt family, unless
the exact blank run reached D1 earlier. -/
theorem authenticTrailAvoidsShort (m : Nat) :
    (∃ n J K, zrun n (readRaw BB6.F368.RawFour.blank)=some (d1 J K)) ∨
    (∃ c, AnchorTrail m c ∧ ¬ Short c) := by
  induction m with
  | zero =>
    refine Or.inr ⟨_,AnchorTrail.seed,?_⟩
    intro S
    obtain ⟨L,H⟩ := S
    have D := congrArg (fun c : Zip => c.l 1) H
    contradiction
  | succ m ih =>
    rcases ih with H|⟨c,C,_⟩
    · exact Or.inl H
    · rcases nextAnchorAvoidsShort (trailAnchored C) with hit|ret
      · obtain ⟨n,J,K,_,Z⟩ := hit
        obtain ⟨t,T⟩ := trailRooted C
        exact Or.inl ⟨t+n,J,K,by rw [zrunAdd,T,Option.bind_some]; exact Z⟩
      · obtain ⟨n,d,N,Z,D,NS⟩ := ret
        exact Or.inr ⟨d,.next C D N Z,NS⟩

#print axioms shortRayHalts
#print axioms nextAnchorAvoidsShort
#print axioms authenticTrailAvoidsShort
end BB6.F368.ShortOrigin
