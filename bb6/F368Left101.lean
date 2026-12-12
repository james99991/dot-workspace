import F368Left101Certificate
import F368AuthenticAllowed
import F368SeparatorConnector

/- All-scale connector exclusion and a direct-stop left-word guard.
These are statements about selected successful literal boundaries,
not a blanket exclusion of D1 from blank. -/
namespace BB6.F368.Left101
open BB6.F368.TwoSweep
open BB6.F368.BufferedWire
open BB6.F368.CodeWords
open BB6.F368.CanonicalPath
open BB6.F368.FiniteProduct
open BB6.F368.CompactProduct (CompactDFA)
open BB6.F368.AuthenticAllowed
open BB6.F368.Left101Certificate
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

inductive FatalExp : Nat → Prop
  | triples (t : Nat) : FatalExp (3*t)
  | doubles (t : Nat) : FatalExp (6*t+1)

private theorem powerJoin {A : Type} (w : List A) (n m : Nat) :
    powWord w n++powWord w m=powWord w (n+m) := by
  induction n with
  | zero => simp [powWord]
  | succ n ih =>
    rw [←powAppend w n,List.append_assoc,ih,powAppend]
    congr 1
    omega

private theorem powerMul {A : Type} (w : List A) (d t : Nat) :
    powWord w (d*t)=powWord (powWord w d) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ,←powerJoin,ih]; rfl

private theorem block {qs to w} (C : closed qs w to=true) {q : Nat} (Q : q∈qs) :
    safe.read q w∈to := of_decide_eq_true (List.all_eq_true.mp C q Q)

private theorem statePow {w qs} (C : closed qs w qs=true) (j : Nat)
    {q : Nat} (H : q∈qs) : safe.read q (powWord w j)∈qs := by
  induction j with
  | zero => exact H
  | succ j ih => rw [powWord,readAppend]; exact block C ih

private def counts (m j : Nat) : List Nat :=
    powWord [1,0] j ++ sepBits ++ powWord tail3 m

private theorem countsGood {m j : Nat} (J : FatalExp j) :
    safe.read 0 (counts m j)∈stageM := by
  unfold counts
  simp only [readAppend]
  cases J with
  | triples t =>
    rw [powerMul [1,0] 3 t]
    exact statePow loopM m (block toM3 (statePow loop3 t start3))
  | doubles t =>
    rw [show 6*t+1=1+6*t by omega,←powerJoin [1,0] 1 _,readAppend,powerMul [1,0] 6 t]
    exact statePow loopM m (block toM6 (statePow loop6 t start6))


private def suffix (n m j : Nat) : List Bool :=
  powWord kWord n ++ powWord aWord (3*m+2) ++ pWord ++ powWord aWord j
private def directWord (n m j : Nat) : List Bool := pWord++suffix (n+1) m j

private theorem wire (pref : List Bool) (n m j : Nat) (l : List Bool) :
    encode false l (pref++suffix n m j)=
    counts m j ++ powWord kBits n ++ (bits pref.reverse ++ [2,0]) ++ bits l := by
  unfold encode suffix counts
  simp only [List.reverse_append, powReverse,bits,List.map_append,powMap,List.append_assoc]
  rw [show List.map bit aWord.reverse=[1,0] from rfl,powTriple [1,0] m]
  simp only [List.append_assoc]
  rfl

private theorem rejectBool (b : Bool) (H : (!b)=true) : b=false := by cases b <;> simp_all

private theorem allZeroSuffix (l : List Bool) (L : ∀ i, pre l zeroSide i=false) :
    bits l = powWord [0] l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have B : b=false := L 0
    subst b
    change [0]++bits l=powWord [0] (l.length+1)
    rw [ih (fun i => L (i+1)),powAppend]

private theorem suffixEnd (pref : List Bool) (n m j : Nat) :
    Canonical (pref++suffix n m j) := by
  cases j with
  | zero =>
    refine Or.inr ⟨pref++powWord kWord n++powWord aWord (3*m+2)++[true,false],?_⟩
    simp [suffix,pWord,powWord,List.append_assoc]
  | succ j =>
    refine Or.inr ⟨pref++powWord kWord n++powWord aWord (3*m+2)++pWord++powWord aWord j++[false],?_⟩
    simp only [suffix,show powWord aWord (j+1)=powWord aWord j++[false,true] from rfl,List.append_assoc] <;> rfl

private theorem safeWord {x : Bool} {l r : List Bool}
    (A : BB6.F368.AuthenticAllowed.accepted x l r)
    (B : banned.accept (banned.read 0 (encode x l r))=false) :
    safe.accept (safe.read 0 (encode x l r))=true := by
  rw [wordSafeIff _ (encodeAlpha _ _ _),A,B]; rfl

private theorem directPhysical (n m j : Nat) :
    pre (directWord n m j) zeroSide=BB6.F368.BirthRepair.separatedAlternating (n+1) m j := by
  rw [←BB6.F368.ExtendedFatal.separatedPhysical (n+1) m j]
  unfold directWord suffix BB6.F368.ExtendedFatal.separatedRight fatalRight
  simp only [List.append_assoc]


private def leftWord : List Bool := [true,false,true]
private def exactLeft : Side := pre leftWord zeroSide

private theorem leftBits (l : List Bool) (E : pre l zeroSide=exactLeft) :
    ∃ k, bits l=[1,0,1]++powWord [0] k := by
  rcases l with _|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩
  · have Z := congrFun E 0
    contradiction
  · have Z := congrFun E 2
    contradiction
  · have Z := congrFun E 2
    contradiction
  · have B : b=true := congrFun E 0
    have C : c=false := congrFun E 1
    have D : d=true := congrFun E 2
    subst b c d
    have L (i : Nat) : pre l zeroSide i=false := congrFun E (i+3)
    refine ⟨l.length,?_⟩
    change [1,0,1]++bits l=[1,0,1]++powWord [0] l.length
    rw [allZeroSuffix l L]

private theorem directWireReject (n m j : Nat) (J : FatalExp j)
    (l : List Bool) (L : pre l zeroSide=exactLeft) :
    safe.accept (safe.read 0 (encode false l (directWord n m j)))=false := by
  obtain ⟨k,E⟩ := leftBits l L
  rw [directWord,wire,E]
  simp only [List.append_assoc]
  change safe.accept (safe.read 0 (counts m j ++ (powWord kBits (n+1) ++
    (directBits ++ powWord [0] k))))=false
  simp only [readAppend]
  rw [powWord,readAppend]
  have C := countsGood (m:=m) J
  have K := block toKPlus (statePow loopK n (of_decide_eq_true (List.all_eq_true.mp fromM _ C)))
  have P := of_decide_eq_true (List.all_eq_true.mp fromOnes _ (block fromKPlus K))
  exact rejectBool _ (List.all_eq_true.mp rejectZeros _ (statePow loopZeros k P))

theorem separatedExact101Absent (n m j : Nat) (J : FatalExp j) :
    ¬ Stable (a false (pre [true,false,true] zeroSide)
          (BB6.F368.BirthRepair.separatedAlternating (n+1) m j)) := by
  rintro ⟨x,l,r,E,A,B,_,_⟩
  have X : false=x := congrArg Zip.bit E
  subst x
  have R : pre (directWord n m j) zeroSide=pre r zeroSide := by
    rw [directPhysical]; exact congrArg Zip.r E
  have W := canonicalUnique R (suffixEnd _ _ _ _) (acceptedCanonicalRight A)
  have L : pre l zeroSide=exactLeft := (congrArg Zip.l E).symm
  have T := safeWord A B
  rw [←W] at T
  exact Bool.noConfusion (T.symm.trans (directWireReject n m j J l L))

theorem exact101AbsentOnTrail (n m j k : Nat) (J : FatalExp j) :
    ¬ StableTrail k (a false (pre [true,false,true] zeroSide)
          (BB6.F368.BirthRepair.separatedAlternating (n+1) m j)) :=
  fun H => separatedExact101Absent n m j J (stableOfTrail H)

private def middleWord : List Bool :=
  [true,false,true,false,true,true,true,false,true,false,true,false,true,true]

private theorem countsBase {j : Nat} (J : FatalExp j) :
    safe.read 0 (counts 0 j)∈baseM := by
  unfold counts
  simp only [powWord, List.append_nil, readAppend]
  cases J with
  | triples t =>
    rw [powerMul [1,0] 3 t]
    exact block toBase3 (statePow loop3 t start3)
  | doubles t =>
    rw [show 6*t+1=1+6*t by omega,←powerJoin [1,0] 1 _,readAppend,powerMul [1,0] 6 t]
    exact block toBase6 (statePow loop6 t start6)

private theorem rejectExtra {q : Nat} (Q : q∈extra) (k : Nat) :
    safe.accept (safe.read q (powWord [0] k))=false :=
  rejectBool _ (List.all_eq_true.mp extraReject _ (statePow extraZeros k Q))

theorem singleMiddleAbsent (m j : Nat) (J : FatalExp j) :
    ¬ Stable (a false zeroSide (pre (middleWord++suffix 0 m j) zeroSide)) := by
  rintro ⟨x,l,r,E,A,B,_,_⟩
  have X : false=x := congrArg Zip.bit E
  subst x
  have R : pre (middleWord++suffix 0 m j) zeroSide=pre r zeroSide := congrArg Zip.r E
  have W := canonicalUnique R (suffixEnd _ _ _ _) (acceptedCanonicalRight A)
  have L (i : Nat) : pre l zeroSide i=false := (congrArg (fun c : Zip => c.l i) E).symm
  have T := safeWord A B
  rw [←W,wire,allZeroSuffix _ L] at T
  change safe.accept (safe.read 0 (counts m j++[]++midBits++powWord [0] l.length))=true at T
  simp only [List.append_nil,readAppend] at T
  exact Bool.noConfusion (T.symm.trans (rejectExtra (block midClosed (countsGood J)) l.length))

private def seamLeft : Side := pre [true,false,true,false,true] zeroSide

private theorem seamLeftBits (l : List Bool) (E : pre l zeroSide=seamLeft) :
    ∃ k, bits l=[1,0,1,0,1]++powWord [0] k := by
  rcases l with _|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,l⟩⟩⟩⟩⟩
  · have Z := congrFun E 0
    contradiction
  · have Z := congrFun E 2
    contradiction
  · have Z := congrFun E 2
    contradiction
  · have Z := congrFun E 4
    contradiction
  · have Z := congrFun E 4
    contradiction
  · have B : b=true := congrFun E 0
    have C : c=false := congrFun E 1
    have D : d=true := congrFun E 2
    have F : e=false := congrFun E 3
    have G : f=true := congrFun E 4
    subst b c d e f
    have L (i : Nat) : pre l zeroSide i=false := congrFun E (i+5)
    refine ⟨l.length,?_⟩
    change [1,0,1,0,1]++bits l=[1,0,1,0,1]++powWord [0] l.length
    rw [allZeroSuffix l L]

theorem seamOneBandAbsent (j : Nat) (J : FatalExp j) :
    ¬ Stable (a false seamLeft (BB6.F368.BirthRepair.separatedAlternating 1 0 j)) := by
  rintro ⟨x,l,r,E,A,B,_,_⟩
  have X : false=x := congrArg Zip.bit E
  subst x
  have R : pre (directWord 0 0 j) zeroSide=pre r zeroSide := by
    rw [directPhysical]; exact congrArg Zip.r E
  have W := canonicalUnique R (suffixEnd _ _ _ _) (acceptedCanonicalRight A)
  obtain ⟨k,K⟩ := seamLeftBits l (congrArg Zip.l E).symm
  have T := safeWord A B
  rw [←W,directWord,wire,K] at T
  simp only [List.append_assoc] at T
  change safe.accept (safe.read 0 (counts 0 j ++ (seamBits ++ powWord [0] k)))=true at T
  simp only [readAppend] at T
  exact Bool.noConfusion (T.symm.trans (rejectExtra (block seamClosed (countsBase J)) k))

theorem singleMiddleAbsentOnTrail (m j k : Nat) (J : FatalExp j) :
    ¬ StableTrail k (a false zeroSide (pre (middleWord++suffix 0 m j) zeroSide)) :=
  fun H => singleMiddleAbsent m j J (stableOfTrail H)

theorem seamOneBandAbsentOnTrail (j k : Nat) (J : FatalExp j) :
    ¬ StableTrail k (a false seamLeft (BB6.F368.BirthRepair.separatedAlternating 1 0 j)) :=
  fun H => seamOneBandAbsent j J (stableOfTrail H)

#print axioms singleMiddleAbsentOnTrail
#print axioms seamOneBandAbsentOnTrail
#print axioms nextStable
#print axioms authenticStableTrail
#print axioms exact101AbsentOnTrail
end BB6.F368.Left101
