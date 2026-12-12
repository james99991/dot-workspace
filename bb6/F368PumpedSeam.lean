import F368PumpedSeamCertificate
import F368ShortOrigin

/- A repeatable seam-stop obstruction, with both a literal
all-sizes halt proof and an all-sizes no-predecessor proof. -/
namespace BB6.F368.PumpedSeam
open BB6.F368.TwoSweep
open BB6.F368.BufferedWire
open BB6.F368.CodeWords
open BB6.F368.CanonicalPath
open BB6.F368.FiniteProduct
open BB6.F368.PumpedSeamCertificate
open BB6.F368.AuthenticAllowed
open BB6.F368.ShortOrigin (Short shortWordAccepted noWordPredecessor)
open BB6.F368.FatalProductCertificate (allowed model)
open BB6.F368.BufferedTable (decode numericRows)
open BB6.F368.SymbolicOuter (numericPath numericFinish)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def near : List Bool := [true,false,true,false,true]
inductive Ribbon where | two | three | four
def far : Ribbon → List Bool
  | .two => [false,true,false,true]
  | .three => [false,true,false,true,false,true]
  | .four => [false,true,false,true,false,true,false,true]
def base : Ribbon → Nat
  | .two | .three => 1
  | .four => 2
def qWord : List Bool := [false,true,true]
def right (r : Ribbon) (n : Nat) : List Bool :=
  near ++ powWord qWord (n+base r) ++ far r

theorem powConcat {α : Type} (w : List α) (m n : Nat) :
    powWord w (m+n)=powWord w m++powWord w n := by
  induction n with
  | zero => simp [powWord]
  | succ n ih =>
    change powWord w (m+n)++w=powWord w m++(powWord w n++w)
    rw [ih,List.append_assoc]

def guard : List Bool := [true,false,true,false,true,false,true,true,false]
def returnRight : List Bool := [true,false,true,false,true,true,true,false,true,false]

theorem literalGuard21 (L T : Side) :
    zrun 21 (a false (push true L) (pre guard T))=some (d1 L (pre returnRight T)) := rfl

theorem rightSplit (r : Ribbon) (n : Nat) : ∃ t, right r n=guard++t := by
  unfold right
  have E : n+base r=(n+(base r-1))+1 := by cases r <;> simp [base]
  rw [E,←powAppend]
  cases h : n+(base r-1) with
  | zero =>
    cases r
    · exact ⟨[true,false,true],rfl⟩
    · exact ⟨[true,false,true,false,true],rfl⟩
    · exact ⟨[true,false,true,false,true,false,true],rfl⟩
  | succ k =>
    rw [←powAppend qWord k]
    refine ⟨[true,true]++powWord qWord k++far r,?_⟩
    simp only [List.append_assoc]
    rfl

theorem pumpHalt21 (r : Ribbon) (n : Nat) (L : Side) :
    ∃ R, zrun 21 (a false (push true L) (pre (right r n) zeroSide))=some (d1 L R) := by
  obtain ⟨t,E⟩ := rightSplit r n
  rw [E,preAppend]
  exact ⟨_,literalGuard21 L (pre t zeroSide)⟩

def Pump (c : Zip) : Prop :=
  ∃ (r : Ribbon) (n : Nat) (L : Side), c=a false (push true L) (pre (right r n) zeroSide)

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

private def startWord (r : Ribbon) : List Nat :=
  bits (far r).reverse ++ powWord (bits qWord.reverse) (base r)
private def loopWord : List Nat := [1,1,0]
private def endWord : List Nat := [1,0,1,0,1,2,0,1]

private theorem readAppend (d : DFA) (q : Nat) (as bs : List Nat) :
    d.read q (as++bs)=d.read (d.read q as) bs := List.foldl_append

private theorem zeroLoop (k : Nat) : pumpRay.read 0 (zeros k)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem leftLoop (ls : List Bool) : pumpRay.read 23 (bits ls)=23 := by
  induction ls with
  | nil => rfl
  | cons b ls ih => cases b <;> exact ih

private theorem qLoop (n : Nat) : pumpRay.read 10 (powWord loopWord n)=10 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powWord,readAppend,ih]; rfl

private theorem encodePump (r : Ribbon) (n : Nat) (ls : List Bool) (k : Nat) :
    encode false (true::ls) (right r n++List.replicate k false)=
      zeros k++startWord r++powWord loopWord n++endWord++bits ls := by
  have E : bits (List.replicate k false)=zeros k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change 0::bits (List.replicate k false)=0::zeros k
      rw [ih]
  unfold encode right startWord
  rw [List.reverse_append,revZeros,List.reverse_append,List.reverse_append,powReverse,
    Nat.add_comm n (base r),powConcat]
  simp only [bits,List.map_append,powMap,List.append_assoc] at E ⊢
  rw [E]
  rfl

theorem pumpedWordAccepted {h : Bool} {ls rs : List Bool}
    (S : Pump (a h (pre ls zeroSide) (pre rs zeroSide))) :
    pumpRay.accept (pumpRay.read 0 (encode h ls rs))=true := by
  obtain ⟨r,n,L,H⟩ := S
  have X : h=false := congrArg Zip.bit H
  subst h
  have R : pre rs zeroSide=pre (right r n) zeroSide := congrArg Zip.r H
  have C : Canonical (right r n) := by
    cases r
    · exact Or.inr ⟨near++powWord qWord (n+1)++[false,true,false],by simp [right,base,far,List.append_assoc]⟩
    · exact Or.inr ⟨near++powWord qWord (n+1)++[false,true,false,true,false],by simp [right,base,far,List.append_assoc]⟩
    · exact Or.inr ⟨near++powWord qWord (n+2)++[false,true,false,true,false,true,false],by simp [right,base,far,List.append_assoc]⟩
  obtain ⟨k,K⟩ := canonicalAppendZeros _ _ C R.symm
  have A : pre ls zeroSide 0=true := congrArg (fun c : Zip => c.l 0) H
  cases ls with
  | nil => contradiction
  | cons b tail =>
    have B : b=true := A
    subst b
    rw [K,encodePump,readAppend,readAppend,readAppend,readAppend,zeroLoop]
    have st : pumpRay.read 0 (startWord r)=10 := by cases r <;> rfl
    rw [st]
    rw [qLoop]
    change pumpRay.accept (pumpRay.read 23 (bits tail))=true
    rw [leftLoop]; rfl

theorem noWordPredecessorPumped {u w : List Nat} (S : sees u w)
    (alpha : ∀ b∈u,b∈[0,1,2]) (allowedInput : allowed.accept (allowed.read 0 u)=true) :
    pumpRay.accept (pumpRay.read 0 w)=false := by
  obtain ⟨i,s,out,fin,H,F,rfl⟩ := S
  have Q : ∃ j, decode.getD j none=some i.state ∧ (j,bits i.padding)∈model.entries := by
    cases i
    · exact ⟨0,rfl,by decide⟩
    · exact ⟨1,rfl,by decide⟩
    · exact ⟨2,rfl,by decide⟩
  obtain ⟨j,J,E⟩ := Q
  obtain ⟨k,K,P⟩ := numericPath numericRows J H
  exact noPumpRayOutput E P (numericFinish numericRows K F) alpha allowedInput

theorem nextAnchorAvoidsBoth {c : Zip} (H : Anchor c) :
    (∃ n J K, 0<n ∧ zrun n c=some (d1 J K)) ∨
    (∃ n d, 0<n ∧ zrun n c=some d ∧ Anchor d ∧ ¬ Short d ∧ ¬ Pump d) := by
  obtain ⟨x,ell,rho,rfl,A,pr,lang⟩ := H
  obtain ⟨vs,v,ts,rfl⟩ := canonicalInputSplit rho (acceptedCanonicalRight A) pr lang
  rcases canonicalPhysicalPaths x v ell vs ts pr lang with stop|ret
  · exact Or.inl stop
  · obtain ⟨n,h,lo,ro,N,Z,S,langOut,prOut⟩ := ret
    have HN : ¬Short (a h (pre lo zeroSide) (pre ro zeroSide)) := by
      intro G
      exact Bool.noConfusion ((shortWordAccepted G).symm.trans (noWordPredecessor S (encodeAlpha _ _ _) A))
    have HP : ¬Pump (a h (pre lo zeroSide) (pre ro zeroSide)) := by
      intro G
      exact Bool.noConfusion ((pumpedWordAccepted G).symm.trans
        (noWordPredecessorPumped S (encodeAlpha _ _ _) A))
    obtain ⟨i,j,u,U,AU⟩ := wordsClosed S (encodeAlpha _ _ _) (encodeAlpha _ _ _) A
    obtain ⟨lc,rc,E,L,R⟩ := removePadding h lo ro i j u U (acceptedHasHead AU)
    rw [E] at AU
    refine Or.inr ⟨n,_,N,Z,⟨h,lc,rc,?_,AU,prOut,langOut⟩,HN,HP⟩
    rw [L,R]

/-- At every selected literal boundary on an arbitrarily long
blank-rooted trail, neither short family is seen, unless the
actual run already reached D1 by a different route. -/
theorem authenticTrailAvoidsBoth (m : Nat) :
    (∃ n J K, zrun n (readRaw BB6.F368.RawFour.blank)=some (d1 J K)) ∨
    (∃ c, AnchorTrail m c ∧ ¬ Short c ∧ ¬ Pump c) := by
  induction m with
  | zero =>
    refine Or.inr ⟨_,AnchorTrail.seed,?_,?_⟩
    · intro S
      obtain ⟨L,H⟩ := S
      have D := congrArg (fun c : Zip => c.l 1) H
      contradiction
    · intro S
      obtain ⟨r,n,L,H⟩ := S
      have D := congrArg (fun c : Zip => c.l 0) H
      contradiction
  | succ m ih =>
    rcases ih with H|⟨c,C,_,_⟩
    · exact Or.inl H
    · rcases nextAnchorAvoidsBoth (trailAnchored C) with hit|ret
      · obtain ⟨n,J,K,_,Z⟩ := hit
        obtain ⟨t,T⟩ := trailRooted C
        exact Or.inl ⟨t+n,J,K,by rw [zrunAdd,T,Option.bind_some]; exact Z⟩
      · obtain ⟨n,d,N,Z,D,NS,NP⟩ := ret
        exact Or.inr ⟨d,.next C D N Z,NS,NP⟩

#print axioms literalGuard21
#print axioms pumpHalt21
#print axioms pumpedWordAccepted
#print axioms authenticTrailAvoidsBoth
end BB6.F368.PumpedSeam
