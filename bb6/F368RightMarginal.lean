import F368AuthenticAllowed
import F368RightMarginalCertificate

namespace BB6.F368.RightMarginal
open BB6.F368.TwoSweep
open BB6.F368.BufferedWire
open BB6.F368.CodeWords
open BB6.F368.CanonicalPath
open BB6.F368.AuthenticAllowed
open BB6.F368.FiniteProduct
open BB6.F368.CompactProduct (CompactDFA)
open BB6.F368.RightMarginalCertificate (safe target targetSize padRoot padEnd targetOutside noMarginalOutput)
open BB6.F368.FatalProductCertificate (allowed model)
open BB6.F368.RightLanguage (Lang)
open BB6.F368.BufferedTable (decode numericRows)
open BB6.F368.SymbolicOuter (numericPath numericFinish)

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private theorem readAppend (d : CompactDFA) (q : Nat) (as bs : List Nat) :
    d.read q (as++bs)=d.read (d.read q as) bs := List.foldl_append

private theorem targetRoot (i : Nat) : target.read 0 (zeros i)=0 := by
  induction i with
  | zero => rfl
  | succ i =>
    change target.read (target.next 0 0) (zeros i)=0
    rw [padRoot]; exact ‹target.read 0 (zeros i)=0›

private theorem zeroAccept (q : Nat) (H : target.accept q=true) :
    target.accept (target.next q 0)=true := by
  have B : q<targetSize := by
    by_cases h : q<targetSize
    · exact h
    · exact False.elim (Bool.noConfusion (H.symm.trans (targetOutside h)))
  have C := List.all_eq_true.mp padEnd q (List.mem_range.mpr B)
  rw [H] at C
  exact C

private theorem zeroSuffix (j q : Nat) (H : target.accept q=true) :
    target.accept (target.read q (zeros j))=true := by
  induction j generalizing q with
  | zero => exact H
  | succ j ih =>
    change target.accept (target.read (target.next q 0) (zeros j))=true
    exact ih _ (zeroAccept q H)

private theorem unpadReject {w u : List Nat} (i j : Nat)
    (E : w=zeros i++u++zeros j) (R : target.accept (target.read 0 w)=false) :
    target.accept (target.read 0 u)=false := by
  rw [E,readAppend,readAppend,targetRoot] at R
  cases H : target.accept (target.read 0 u)
  · rfl
  · exact Bool.noConfusion ((zeroSuffix j _ H).symm.trans R)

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
  exact noMarginalOutput E P (numericFinish numericRows K F) alpha A

def Filtered (c : Zip) : Prop :=
  ∃ (x : Bool) (ell rho : List Bool), c=a x (pre ell zeroSide) (pre rho zeroSide) ∧
    accepted x ell rho ∧ target.accept (target.read 0 (encode x ell rho))=false ∧
    Prefix101 c.r ∧ Lang c.r

theorem nextFiltered {c : Zip} (H : Filtered c) :
    (∃ n J K, 0<n ∧ zrun n c=some (d1 J K)) ∨
    (∃ n d, 0<n ∧ zrun n c=some d ∧ Filtered d) := by
  obtain ⟨x,ell,rho,rfl,A,_,pr,lang⟩ := H
  obtain ⟨vs,v,ts,rfl⟩ := canonicalInputSplit rho (acceptedCanonicalRight A) pr lang
  rcases canonicalPhysicalPaths x v ell vs ts pr lang with stop|ret
  · exact Or.inl stop
  · obtain ⟨n,h,lo,ro,N,Z,S,langOut,prOut⟩ := ret
    have T := wordGuards S (encodeAlpha _ _ _) A
    obtain ⟨i,j,u,U,AU⟩ := wordsClosed S (encodeAlpha _ _ _) (encodeAlpha _ _ _) A
    have V := unpadReject i j U T
    obtain ⟨lc,rc,E,L,R⟩ := removePadding h lo ro i j u U (acceptedHasHead AU)
    rw [E] at AU V
    refine Or.inr ⟨n,_,N,Z,h,lc,rc,?_,AU,V,prOut,langOut⟩
    rw [L,R]

def seed := a false zeroSide (pre [true,false,true] zeroSide)

theorem seedFiltered : Filtered seed := by
  refine ⟨false,[],[true,false,true],rfl,by unfold accepted; decide,by decide,⟨zeroSide,rfl⟩,?_⟩
  exact ⟨[true,false,true],rfl,Or.inl rfl⟩

inductive Trail : Nat → Zip → Prop
  | seed : Trail 0 RightMarginal.seed
  | next {m n : Nat} {c d : Zip} :
      Trail m c → Filtered d → 0<n → zrun n c=some d → Trail (m+1) d

theorem trailProperties {m : Nat} {c : Zip} (T : Trail m c) :
    Filtered c := by
  cases T with
  | seed => exact seedFiltered
  | next _ S _ _ => exact S

theorem trailRooted {m : Nat} {c : Zip} (T : Trail m c) :
    ∃ t, zrun t (readRaw BB6.F368.RawFour.blank)=some c := by
  induction T with
  | seed => exact ⟨7,blankSeven⟩
  | @next m n c d H A N Z ih =>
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
    · rcases nextFiltered (trailProperties C) with hit|ret
      · obtain ⟨n,J,K,_,Z⟩ := hit
        obtain ⟨t,T⟩ := trailRooted C
        exact Or.inl ⟨t+n,J,K,by rw [zrunAdd,T,Option.bind_some]; exact Z⟩
      · obtain ⟨n,d,N,Z,D⟩ := ret
        exact Or.inr ⟨d,.next C D N Z⟩

def pk : List Bool := [true,false,true,false,true,true,true,false,true]
def pp : List Bool := [true,false,true,false,true,true,false,true]

private theorem acceptTail (l : List Bool) : target.read 36 (bits l)=36 := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> exact ih

theorem filterAvoidsExactRight {c : Zip} (H : Filtered c)
    (x : Bool) (rho : List Bool) (C : Canonical rho)
    (W : target.read 0 (bits rho.reverse++[2,bit x])=36) :
    c.bit≠x ∨ c.r≠pre rho zeroSide := by
  obtain ⟨y,ell,r,rfl,A,B,_,_⟩ := H
  by_cases E : y=x
  · subst y
    right
    intro K
    have Q := canonicalUnique K (acceptedCanonicalRight A) C
    subst r
    rw [show encode x ell rho=(bits rho.reverse++[2,bit x])++bits ell by rfl,
        readAppend,W,acceptTail] at B
    change true=false at B
    contradiction
  · exact Or.inl E

theorem noA0PP {m : Nat} {c : Zip} (T : Trail m c) :
    c.bit≠false ∨ c.r≠pre pp zeroSide :=
  filterAvoidsExactRight (trailProperties T) false pp (Or.inr
    ⟨[true,false,true,false,true,true,false],rfl⟩) (by decide)

theorem noA1PK {m : Nat} {c : Zip} (T : Trail m c) :
    c.bit≠true ∨ c.r≠pre pk zeroSide :=
  filterAvoidsExactRight (trailProperties T) true pk (Or.inr
    ⟨[true,false,true,false,true,true,true,false],rfl⟩) (by decide)

/-- Entire A1 right ray: outward bits 101 (110)^n 110110101.
No left-tape condition or bound on n. -/
def packetRay (n : Nat) : List Bool :=
  ([true,false,true,false,true,true,false,true,true] ++
    powWord [false,true,true] n ++ [true,false,true]).reverse

private theorem packetLoop (n : Nat) :
    target.read 30 (bits (powWord [false,true,true] n))=30 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change target.read 30
      (bits (powWord [false,true,true] n++[false,true,true]))=30
    rw [show bits (powWord [false,true,true] n++[false,true,true]) =
      bits (powWord [false,true,true] n)++[0,1,1] by simp [bits,bit],readAppend,ih]
    rfl

theorem noA1PacketRay {m : Nat} {c : Zip} (T : Trail m c) (n : Nat) :
    c.bit≠true ∨ c.r≠pre (packetRay n) zeroSide := by
  apply filterAvoidsExactRight (trailProperties T) true (packetRay n)
  · refine Or.inr ⟨([false,true,false,true,true,false,true,true] ++
        powWord [false,true,true] n ++ [true,false,true]).reverse,?_⟩
    simp [packetRay]
  · unfold packetRay
    rw [List.reverse_reverse]
    simp only [bits,List.map_append]
    change target.read 0 (([1,0,1,0,1,1,0,1,1]++
      bits (powWord [false,true,true] n)++[1,0,1])++[2,1])=36
    simp only [readAppend]
    rw [show target.read 0 [1,0,1,0,1,1,0,1,1]=30 by decide,packetLoop]
    rfl

#print axioms noA1PacketRay
#print axioms noA0PP
#print axioms noA1PK
#print axioms nextFiltered
#print axioms authenticTrail
end BB6.F368.RightMarginal
