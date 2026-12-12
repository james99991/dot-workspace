import F368HigherFatalCertificate
import F368AuthenticAllowed
import F368BirthRepair

/- A new blank-rooted exclusion for the separated right family
P K^(n+1) A^(3m+2) P A^j for j=1,3,6. Unlike the preceding final-P proof,
these candidates can lie inside the prior 68-state language. -/
namespace BB6.F368.HigherFatal
open BB6.F368.TwoSweep
open BB6.F368.BufferedWire
open BB6.F368.CodeWords
open BB6.F368.CanonicalPath
open BB6.F368.FiniteProduct
open BB6.F368.AuthenticAllowed
open BB6.F368.HigherFatalCertificate
open BB6.F368.FatalProductCertificate (allowed model)
open BB6.F368.RightLanguage (Lang)
open BB6.F368.BufferedTable (decode numericRows)
open BB6.F368.SymbolicOuter (numericPath numericFinish)

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private theorem readAppend (d : DFA) (q : Nat) (as bs : List Nat) :
    d.read q (as++bs)=d.read (d.read q as) bs := List.foldl_append

private theorem zeroRoot (i : Nat) : banned.read 0 (zeros i)=0 := by
  induction i with
  | zero => rfl
  | succ i =>
    change banned.read (banned.next 0 0) (zeros i)=0
    rw [padRoot]; exact ‹banned.read 0 (zeros i)=0›

private theorem zeroAccept (q : Nat) (H : banned.accept q=true) :
    banned.accept (banned.next q 0)=true := by
  have B : q<banned.table.size := by
    by_cases h : q<banned.table.size
    · exact h
    ·
      have E : banned.accepting.size≤q := by rw [sizes]; omega
      have J : banned.accept q=false := by simp [DFA.accept,Array.getD,show ¬ q<banned.accepting.size by omega]
      exact Bool.noConfusion (H.symm.trans J)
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

theorem nextStable {c : Zip} (H : Stable c) :
    (∃ n J K, 0<n ∧ zrun n c=some (d1 J K)) ∨
    (∃ n d, 0<n ∧ zrun n c=some d ∧ Stable d) := by
  obtain ⟨x,ell,rho,rfl,A,B,pr,lang⟩ := H
  obtain ⟨vs,v,ts,rfl⟩ := canonicalInputSplit rho (acceptedCanonicalRight A) pr lang
  rcases canonicalPhysicalPaths x v ell vs ts pr lang with stop|ret
  · exact Or.inl stop
  · obtain ⟨n,h,lo,ro,N,Z,S,langOut,prOut⟩ := ret
    have J := noWord S (encodeAlpha _ _ _) A B
    obtain ⟨i,j,u,U,AU⟩ := wordsClosed S (encodeAlpha _ _ _) (encodeAlpha _ _ _) A
    have K := unpadReject i j U J
    obtain ⟨lc,rc,E,L,R⟩ := removePadding h lo ro i j u U (acceptedHasHead AU)
    rw [E] at AU K
    refine Or.inr ⟨n,_,N,Z,h,lc,rc,?_,AU,K,prOut,langOut⟩
    rw [L,R]

def separatedRight (n m j : Nat) : List Bool := fatalRight n m ++ powWord aWord j

private def prefixJ (j : Nat) : List Nat :=
  powWord [1,0] j ++ [1,0,1,1,0,1,0]

private theorem separatedEncode (n m j : Nat) (tail : List Bool) :
    encode false (true::tail) (separatedRight n m j)=
      prefixJ j++powWord aBits m++powWord kBits n++endBits++bits tail := by
  have E : encode false (true::tail) (separatedRight n m j)=
      powWord [1,0] j++encode false (true::tail) (fatalRight n m) := by
    unfold separatedRight encode
    rw [List.reverse_append,powReverse]
    simp only [bits,List.map_append,powMap,List.append_assoc]
    rfl
  rw [E,fatalEncode]
  simp only [prefixJ,List.append_assoc]
  rfl

private theorem statePow (word states : List Nat)
    (C : states.all (fun q => decide (banned.read q word∈states))=true)
    (j q : Nat) (H : q∈states) : banned.read q (powWord word j)∈states := by
  induction j with
  | zero => exact H
  | succ j ih =>
    rw [powWord,readAppend]
    exact of_decide_eq_true (List.all_eq_true.mp C _ ih)

private theorem leftRead (l : List Bool) (q : Nat) (H : q∈leftStates) :
    banned.accept (banned.read q (bits l))=true := by
  induction l generalizing q with
  | nil => exact List.all_eq_true.mp endL q H
  | cons b l ih =>
    cases b
    · exact ih _ (of_decide_eq_true (List.all_eq_true.mp loopL0 q H))
    · exact ih _ (of_decide_eq_true (List.all_eq_true.mp loopL1 q H))

theorem separatedWordsBanned (n m j : Nat) (H : j=1 ∨ j=3 ∨ j=6) (tail : List Bool) :
    banned.accept (banned.read 0 (encode false (true::tail) (separatedRight (n+1) m j)))=true := by
  have S : banned.read 0 (prefixJ j)∈aStates := by
    rcases H with rfl|rfl|rfl
    · exact startA
    · exact startA3
    · exact startA6
  rw [separatedEncode,readAppend,readAppend,readAppend,readAppend,←powAppend kBits n,readAppend]
  have AA := statePow _ _ loopA m _ S
  have KK := of_decide_eq_true (List.all_eq_true.mp startK _ AA)
  have K := statePow _ _ loopK n _ KK
  have J := of_decide_eq_true (List.all_eq_true.mp endK _ K)
  exact leftRead _ _ J

theorem noSeparatedStable (n m j : Nat) (J : j=1 ∨ j=3 ∨ j=6) (L : Side) (headOne : L 0=true) :
    ¬ Stable (a false L (pre (separatedRight (n+1) m j) zeroSide)) := by
  rintro ⟨x,ell,rho,E,A,B,_,_⟩
  have X : false=x := congrArg Zip.bit E
  subst x
  have C : Canonical (separatedRight (n+1) m j) := by
    rcases J with rfl|rfl|rfl
    · exact Or.inr ⟨fatalRight (n+1) m++[false],by simp [separatedRight,aWord,powWord,List.append_assoc]⟩
    · exact Or.inr ⟨fatalRight (n+1) m++[false,true,false,true,false],
        by simp [separatedRight,aWord,powWord,List.append_assoc]⟩
    · exact Or.inr ⟨fatalRight (n+1) m++[false,true,false,true,false,true,false,true,false,true,false],
        by simp [separatedRight,aWord,powWord,List.append_assoc]⟩
  have R : pre (separatedRight (n+1) m j) zeroSide=pre rho zeroSide := congrArg Zip.r E
  rw [←canonicalUnique R C (acceptedCanonicalRight A)] at B
  have LL : pre ell zeroSide 0=true := (congrArg (fun c : Zip => c.l 0) E).symm.trans headOne
  cases ell with
  | nil => contradiction
  | cons b tail =>
    have H : b=true := LL
    subst b
    exact Bool.noConfusion ((separatedWordsBanned n m j J tail).symm.trans B)

private theorem kPhysical (n : Nat) (R : Side) :
    pre (powWord kWord n) R=BB6.F368.TailPhase.qpPower n R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←powAppend kWord n,preAppend,ih]
    rfl

private theorem aPhysical (n : Nat) (R : Side) :
    pre (powWord aWord n) R=alternating n R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←powAppend aWord n,preAppend,ih]
    rfl

theorem separatedPhysical (n m j : Nat) :
    pre (separatedRight n m j) zeroSide=BB6.F368.BirthRepair.separatedAlternating n m j := by
  unfold separatedRight fatalRight
  rw [preAppend,preAppend,preAppend,preAppend,aPhysical,kPhysical,aPhysical]
  rfl

theorem excludedPreparedStops (n m j : Nat) (J : j=1 ∨ j=3 ∨ j=6) (L : Side) :
    ∃ R, zrun (30*(n+1)+30*m+(if j=1 then 95 else if j=3 then 53 else 67)) (a false (push true L)
      (pre (separatedRight (n+1) m j) zeroSide))=some (d1 L R) := by
  rw [separatedPhysical]
  rcases J with rfl|rfl|rfl
  · exact ⟨_,BB6.F368.BirthRepair.separatedDoubleBirthStops n m 0 L⟩
  · exact ⟨_,BB6.F368.BirthRepair.separatedTripleStops n m 1 L⟩
  · exact ⟨_,BB6.F368.BirthRepair.separatedTripleStops n m 2 L⟩

#print axioms excludedPreparedStops

private def root := a false zeroSide (pre [true,false,true] zeroSide)
private theorem rootStable : Stable root := by
  refine ⟨false,[],[true,false,true],rfl,by unfold accepted; decide,by decide,⟨zeroSide,rfl⟩,?_⟩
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

theorem separatedAbsentOnTrail (n m j k : Nat) (J : j=1 ∨ j=3 ∨ j=6) (L : Side) (headOne : L 0=true) :
    ¬ StableTrail k (a false L (pre (separatedRight (n+1) m j) zeroSide)) :=
  fun H => noSeparatedStable n m j J L headOne (stableOfTrail H)

#print axioms separatedWordsBanned
#print axioms nextStable
#print axioms authenticStableTrail
#print axioms separatedAbsentOnTrail
end BB6.F368.HigherFatal
