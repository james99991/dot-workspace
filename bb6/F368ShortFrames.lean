import F368ShortFramesCertificate
import F368AuthenticAllowed
import F368ThirdResidualFrame

/- All-scale connector exclusion and a direct-stop left-word guard.
These are statements about selected successful literal boundaries,
not a blanket exclusion of D1 from blank. -/
namespace BB6.F368.ShortFrames
open BB6.F368.TwoSweep
open BB6.F368.BufferedWire
open BB6.F368.CodeWords
open BB6.F368.CanonicalPath
open BB6.F368.FiniteProduct
open BB6.F368.CompactProduct (CompactDFA)
open BB6.F368.AuthenticAllowed
open BB6.F368.ShortFramesCertificate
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

def pass (source target : List Nat) : Bool :=
  source.all (fun q => decide (q∈target) &&
    decide (safe.next q 0∈target) && decide (safe.next q 1∈target))

def layersOK : List Nat → List (List Nat) → Bool
  | _, [] => true
  | ws, ns::more => pass ws ns && layersOK ns more

def lastLayer : List Nat → List (List Nat) → List Nat
  | ws, [] => ws
  | _, ns::more => lastLayer ns more

private theorem hop {qs ns : List Nat} (T : pass qs ns=true) {q : Nat} (Q : q∈qs) :
    q∈ns ∧ safe.next q 0∈ns ∧ safe.next q 1∈ns := by
  have K := List.all_eq_true.mp T q Q
  simp only [Bool.and_eq_true, decide_eq_true_eq] at K
  exact ⟨K.1.1,K.1.2,K.2⟩

private theorem unboundedRead {qs : List Nat} (T : pass qs qs=true) {q : Nat} (Q : q∈qs)
    (w : List Bool) : safe.read q (bits w)∈qs := by
  induction w generalizing q with
  | nil => exact Q
  | cons b w ih =>
    cases b
    · exact ih (hop T Q).2.1
    · exact ih (hop T Q).2.2

private theorem boundedRead {qs : List Nat} {ls : List (List Nat)} (T : layersOK qs ls=true)
    {q : Nat} (Q : q∈qs) (w : List Bool) (W : w.length≤ls.length) :
    safe.read q (bits w)∈lastLayer qs ls := by
  induction ls generalizing qs q w with
  | nil =>
    cases w
    · exact Q
    · simp at W
  | cons ns more ih =>
    have H : pass qs ns=true ∧ layersOK ns more=true := by
      simpa only [layersOK,Bool.and_eq_true] using T
    have Hq := hop H.1 Q
    cases w with
    | nil => exact ih H.2 Hq.1 [] (by simp)
    | cons b w =>
      have B : w.length≤more.length := by simpa using W
      cases b
      · exact ih H.2 Hq.2.1 w B
      · exact ih H.2 Hq.2.2 w B

def stepTo (qs : List Nat) (w : List Nat) (to : List Nat) : Bool :=
  qs.all (fun q => decide (safe.read q w∈to))

private theorem fixed {qs ns : List Nat} {w : List Nat} (T : stepTo qs w ns=true)
    {q : Nat} (Q : q∈qs) : safe.read q w∈ns :=
  of_decide_eq_true (List.all_eq_true.mp T q Q)

private theorem zeroPadReject {qs : List Nat}
    (T : qs.all (fun q=>decide (safe.next q 0∈qs))=true)
    (J : qs.all (fun q=> !safe.accept q)=true)
    {q : Nat} (Q : q∈qs) (k : Nat) :
    safe.accept (safe.read q (zeros k))=false := by
  induction k generalizing q with
  | zero =>
    have B := List.all_eq_true.mp J q Q
    change (!safe.accept q)=true at B
    change safe.accept q=false
    cases H : safe.accept q <;> simp_all
  | succ k ih =>
    change safe.accept (safe.read (safe.next q 0) (zeros k))=false
    exact ih (of_decide_eq_true (List.all_eq_true.mp T q Q))

private theorem wireFrame (x : Bool) (LF RF lt rt : List Bool) :
    encode x (LF++lt) (RF++rt) =
      bits rt.reverse ++ (bits RF.reverse ++ [2,bit x] ++ bits LF) ++ bits lt := by
  unfold encode bits
  simp only [List.reverse_append,List.map_append,List.append_assoc]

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
  rintro ⟨y,l,r,E,A,B,_,_⟩
  have X : x=y := congrArg Zip.bit E
  subst y
  have R' : R=r := canonicalUnique (congrArg Zip.r E) CR (acceptedCanonicalRight A)
  rw [←R'] at A B
  obtain ⟨k,K⟩ := padCanonicalLeft CL (congrArg Zip.l E).symm
  have T : safe.accept (safe.read 0 (encode x l R))=true := by
    rw [wordSafeIff _ (encodeAlpha _ _ _),A,B]; rfl
  have J : encode x l R=encode x L R++zeros k := by
    unfold encode
    rw [K]
    simp only [List.append_assoc]
  rw [J,Reject] at T
  contradiction

private theorem f19b0Reject (lt rt : List Bool) (HR : ([true,false,true,false,true,true,false,true]++rt).length≤14) (k : Nat) :
    safe.accept (safe.read 0
      (encode false ([false,true,true]++lt) ([true,false,true,false,true,true,false,true]++rt) ++ zeros k))=false := by
  rw [wireFrame]
  change safe.accept (safe.read 0 ((bits rt.reverse++f19b0Link++bits lt)++zeros k))=false
  simp only [readAppend]
  have HR' : rt.reverse.length ≤ f19b0RightLayers.length := by
    rw [List.length_append] at HR
    change 8+rt.length≤14 at HR
    simp only [List.length_reverse]
    change rt.length ≤ 6
    omega
  have H := boundedRead (by decide : layersOK f19b0Right f19b0RightLayers=true)
    (by decide : 0∈f19b0Right) rt.reverse HR'
  change safe.read 0 (bits rt.reverse)∈f19b0RightEnd at H
  have I := fixed (by decide : stepTo f19b0RightEnd f19b0Link f19b0Left=true) H
  have J := unboundedRead (by decide : pass f19b0Left f19b0Left=true) I lt
  change safe.read (safe.read (safe.read 0 (bits rt.reverse)) f19b0Link)
    (bits lt)∈f19b0LeftEnd at J
  exact zeroPadReject
    (by decide : f19b0Zeros.all (fun q=>decide (safe.next q 0∈f19b0Zeros))=true)
    (by decide : f19b0Zeros.all (fun q=> !safe.accept q)=true)
    (of_decide_eq_true (List.all_eq_true.mp
      (by decide : f19b0LeftEnd.all (fun q=>decide (q∈f19b0Zeros))=true) _ J))
    k

theorem f19b0AbsentOnTrail (lt rt : List Bool) (HR : ([true,false,true,false,true,true,false,true]++rt).length≤14) (k : Nat)
    (CL : Canonical ([false,true,true]++lt)) (CR : Canonical ([true,false,true,false,true,true,false,true]++rt)) :
    ¬ StableTrail k (a false (pre ([false,true,true]++lt) zeroSide)
          (pre ([true,false,true,false,true,true,false,true]++rt) zeroSide)) :=
  fun H => liftFrame _ _ _ CL CR (f19b0Reject lt rt HR ) (stableOfTrail H)

private theorem f19b1Reject (lt rt : List Bool) (HR : ([true,false,true,false,true,true,false,true]++rt).length≤16) (HL : ([false,true,true]++lt).length≤18) (k : Nat) :
    safe.accept (safe.read 0
      (encode false ([false,true,true]++lt) ([true,false,true,false,true,true,false,true]++rt) ++ zeros k))=false := by
  rw [wireFrame]
  change safe.accept (safe.read 0 ((bits rt.reverse++f19b1Link++bits lt)++zeros k))=false
  simp only [readAppend]
  have HR' : rt.reverse.length ≤ f19b1RightLayers.length := by
    rw [List.length_append] at HR
    change 8+rt.length≤16 at HR
    simp only [List.length_reverse]
    change rt.length ≤ 8
    omega
  have H := boundedRead (by decide : layersOK f19b1Right f19b1RightLayers=true)
    (by decide : 0∈f19b1Right) rt.reverse HR'
  change safe.read 0 (bits rt.reverse)∈f19b1RightEnd at H
  have I := fixed (by decide : stepTo f19b1RightEnd f19b1Link f19b1Left=true) H
  have HL' : lt.length ≤ f19b1LeftLayers.length := by
    rw [List.length_append] at HL
    change 3+lt.length≤18 at HL
    change lt.length ≤ 15
    omega
  have J := boundedRead (by decide : layersOK f19b1Left f19b1LeftLayers=true) I lt HL'
  change safe.read (safe.read (safe.read 0 (bits rt.reverse)) f19b1Link)
    (bits lt)∈f19b1LeftEnd at J
  exact zeroPadReject
    (by decide : f19b1Zeros.all (fun q=>decide (safe.next q 0∈f19b1Zeros))=true)
    (by decide : f19b1Zeros.all (fun q=> !safe.accept q)=true)
    (of_decide_eq_true (List.all_eq_true.mp
      (by decide : f19b1LeftEnd.all (fun q=>decide (q∈f19b1Zeros))=true) _ J))
    k

theorem f19b1AbsentOnTrail (lt rt : List Bool) (HR : ([true,false,true,false,true,true,false,true]++rt).length≤16) (HL : ([false,true,true]++lt).length≤18) (k : Nat)
    (CL : Canonical ([false,true,true]++lt)) (CR : Canonical ([true,false,true,false,true,true,false,true]++rt)) :
    ¬ StableTrail k (a false (pre ([false,true,true]++lt) zeroSide)
          (pre ([true,false,true,false,true,true,false,true]++rt) zeroSide)) :=
  fun H => liftFrame _ _ _ CL CR (f19b1Reject lt rt HR HL ) (stableOfTrail H)

private theorem f19b2Reject (lt rt : List Bool) (HR : ([true,false,true,false,true,true,false,true]++rt).length≤19) (HL : ([false,true,true]++lt).length≤10) (k : Nat) :
    safe.accept (safe.read 0
      (encode false ([false,true,true]++lt) ([true,false,true,false,true,true,false,true]++rt) ++ zeros k))=false := by
  rw [wireFrame]
  change safe.accept (safe.read 0 ((bits rt.reverse++f19b2Link++bits lt)++zeros k))=false
  simp only [readAppend]
  have HR' : rt.reverse.length ≤ f19b2RightLayers.length := by
    rw [List.length_append] at HR
    change 8+rt.length≤19 at HR
    simp only [List.length_reverse]
    change rt.length ≤ 11
    omega
  have H := boundedRead (by decide : layersOK f19b2Right f19b2RightLayers=true)
    (by decide : 0∈f19b2Right) rt.reverse HR'
  change safe.read 0 (bits rt.reverse)∈f19b2RightEnd at H
  have I := fixed (by decide : stepTo f19b2RightEnd f19b2Link f19b2Left=true) H
  have HL' : lt.length ≤ f19b2LeftLayers.length := by
    rw [List.length_append] at HL
    change 3+lt.length≤10 at HL
    change lt.length ≤ 7
    omega
  have J := boundedRead (by decide : layersOK f19b2Left f19b2LeftLayers=true) I lt HL'
  change safe.read (safe.read (safe.read 0 (bits rt.reverse)) f19b2Link)
    (bits lt)∈f19b2LeftEnd at J
  exact zeroPadReject
    (by decide : f19b2Zeros.all (fun q=>decide (safe.next q 0∈f19b2Zeros))=true)
    (by decide : f19b2Zeros.all (fun q=> !safe.accept q)=true)
    (of_decide_eq_true (List.all_eq_true.mp
      (by decide : f19b2LeftEnd.all (fun q=>decide (q∈f19b2Zeros))=true) _ J))
    k

theorem f19b2AbsentOnTrail (lt rt : List Bool) (HR : ([true,false,true,false,true,true,false,true]++rt).length≤19) (HL : ([false,true,true]++lt).length≤10) (k : Nat)
    (CL : Canonical ([false,true,true]++lt)) (CR : Canonical ([true,false,true,false,true,true,false,true]++rt)) :
    ¬ StableTrail k (a false (pre ([false,true,true]++lt) zeroSide)
          (pre ([true,false,true,false,true,true,false,true]++rt) zeroSide)) :=
  fun H => liftFrame _ _ _ CL CR (f19b2Reject lt rt HR HL ) (stableOfTrail H)

private theorem f19b3Reject (lt rt : List Bool) (HL : ([false,true,true]++lt).length≤4) (k : Nat) :
    safe.accept (safe.read 0
      (encode false ([false,true,true]++lt) ([true,false,true,false,true,true,false,true]++rt) ++ zeros k))=false := by
  rw [wireFrame]
  change safe.accept (safe.read 0 ((bits rt.reverse++f19b3Link++bits lt)++zeros k))=false
  simp only [readAppend]
  have H := unboundedRead (by decide : pass f19b3Right f19b3Right=true)
    (by decide : 0∈f19b3Right) rt.reverse
  change safe.read 0 (bits rt.reverse)∈f19b3RightEnd at H
  have I := fixed (by decide : stepTo f19b3RightEnd f19b3Link f19b3Left=true) H
  have HL' : lt.length ≤ f19b3LeftLayers.length := by
    rw [List.length_append] at HL
    change 3+lt.length≤4 at HL
    change lt.length ≤ 1
    omega
  have J := boundedRead (by decide : layersOK f19b3Left f19b3LeftLayers=true) I lt HL'
  change safe.read (safe.read (safe.read 0 (bits rt.reverse)) f19b3Link)
    (bits lt)∈f19b3LeftEnd at J
  exact zeroPadReject
    (by decide : f19b3Zeros.all (fun q=>decide (safe.next q 0∈f19b3Zeros))=true)
    (by decide : f19b3Zeros.all (fun q=> !safe.accept q)=true)
    (of_decide_eq_true (List.all_eq_true.mp
      (by decide : f19b3LeftEnd.all (fun q=>decide (q∈f19b3Zeros))=true) _ J))
    k

theorem f19b3AbsentOnTrail (lt rt : List Bool) (HL : ([false,true,true]++lt).length≤4) (k : Nat)
    (CL : Canonical ([false,true,true]++lt)) (CR : Canonical ([true,false,true,false,true,true,false,true]++rt)) :
    ¬ StableTrail k (a false (pre ([false,true,true]++lt) zeroSide)
          (pre ([true,false,true,false,true,true,false,true]++rt) zeroSide)) :=
  fun H => liftFrame _ _ _ CL CR (f19b3Reject lt rt HL ) (stableOfTrail H)

private theorem f33b0Reject (lt rt : List Bool) (HR : ([true,false,true,false,true,false,true,false,true,true,false]++rt).length≤14) (k : Nat) :
    safe.accept (safe.read 0
      (encode false ([false,false,false,true,true]++lt) ([true,false,true,false,true,false,true,false,true,true,false]++rt) ++ zeros k))=false := by
  rw [wireFrame]
  change safe.accept (safe.read 0 ((bits rt.reverse++f33b0Link++bits lt)++zeros k))=false
  simp only [readAppend]
  have HR' : rt.reverse.length ≤ f33b0RightLayers.length := by
    rw [List.length_append] at HR
    change 11+rt.length≤14 at HR
    simp only [List.length_reverse]
    change rt.length ≤ 3
    omega
  have H := boundedRead (by decide : layersOK f33b0Right f33b0RightLayers=true)
    (by decide : 0∈f33b0Right) rt.reverse HR'
  change safe.read 0 (bits rt.reverse)∈f33b0RightEnd at H
  have I := fixed (by decide : stepTo f33b0RightEnd f33b0Link f33b0Left=true) H
  have J := unboundedRead (by decide : pass f33b0Left f33b0Left=true) I lt
  change safe.read (safe.read (safe.read 0 (bits rt.reverse)) f33b0Link)
    (bits lt)∈f33b0LeftEnd at J
  exact zeroPadReject
    (by decide : f33b0Zeros.all (fun q=>decide (safe.next q 0∈f33b0Zeros))=true)
    (by decide : f33b0Zeros.all (fun q=> !safe.accept q)=true)
    (of_decide_eq_true (List.all_eq_true.mp
      (by decide : f33b0LeftEnd.all (fun q=>decide (q∈f33b0Zeros))=true) _ J))
    k

theorem f33b0AbsentOnTrail (lt rt : List Bool) (HR : ([true,false,true,false,true,false,true,false,true,true,false]++rt).length≤14) (k : Nat)
    (CL : Canonical ([false,false,false,true,true]++lt)) (CR : Canonical ([true,false,true,false,true,false,true,false,true,true,false]++rt)) :
    ¬ StableTrail k (a false (pre ([false,false,false,true,true]++lt) zeroSide)
          (pre ([true,false,true,false,true,false,true,false,true,true,false]++rt) zeroSide)) :=
  fun H => liftFrame _ _ _ CL CR (f33b0Reject lt rt HR ) (stableOfTrail H)

private theorem f33b1Reject (lt rt : List Bool) (HR : ([true,false,true,false,true,false,true,false,true,true,false]++rt).length≤16) (HL : ([false,false,false,true,true]++lt).length≤18) (k : Nat) :
    safe.accept (safe.read 0
      (encode false ([false,false,false,true,true]++lt) ([true,false,true,false,true,false,true,false,true,true,false]++rt) ++ zeros k))=false := by
  rw [wireFrame]
  change safe.accept (safe.read 0 ((bits rt.reverse++f33b1Link++bits lt)++zeros k))=false
  simp only [readAppend]
  have HR' : rt.reverse.length ≤ f33b1RightLayers.length := by
    rw [List.length_append] at HR
    change 11+rt.length≤16 at HR
    simp only [List.length_reverse]
    change rt.length ≤ 5
    omega
  have H := boundedRead (by decide : layersOK f33b1Right f33b1RightLayers=true)
    (by decide : 0∈f33b1Right) rt.reverse HR'
  change safe.read 0 (bits rt.reverse)∈f33b1RightEnd at H
  have I := fixed (by decide : stepTo f33b1RightEnd f33b1Link f33b1Left=true) H
  have HL' : lt.length ≤ f33b1LeftLayers.length := by
    rw [List.length_append] at HL
    change 5+lt.length≤18 at HL
    change lt.length ≤ 13
    omega
  have J := boundedRead (by decide : layersOK f33b1Left f33b1LeftLayers=true) I lt HL'
  change safe.read (safe.read (safe.read 0 (bits rt.reverse)) f33b1Link)
    (bits lt)∈f33b1LeftEnd at J
  exact zeroPadReject
    (by decide : f33b1Zeros.all (fun q=>decide (safe.next q 0∈f33b1Zeros))=true)
    (by decide : f33b1Zeros.all (fun q=> !safe.accept q)=true)
    (of_decide_eq_true (List.all_eq_true.mp
      (by decide : f33b1LeftEnd.all (fun q=>decide (q∈f33b1Zeros))=true) _ J))
    k

theorem f33b1AbsentOnTrail (lt rt : List Bool) (HR : ([true,false,true,false,true,false,true,false,true,true,false]++rt).length≤16) (HL : ([false,false,false,true,true]++lt).length≤18) (k : Nat)
    (CL : Canonical ([false,false,false,true,true]++lt)) (CR : Canonical ([true,false,true,false,true,false,true,false,true,true,false]++rt)) :
    ¬ StableTrail k (a false (pre ([false,false,false,true,true]++lt) zeroSide)
          (pre ([true,false,true,false,true,false,true,false,true,true,false]++rt) zeroSide)) :=
  fun H => liftFrame _ _ _ CL CR (f33b1Reject lt rt HR HL ) (stableOfTrail H)

private theorem f33b2Reject (lt rt : List Bool) (HR : ([true,false,true,false,true,false,true,false,true,true,false]++rt).length≤19) (HL : ([false,false,false,true,true]++lt).length≤10) (k : Nat) :
    safe.accept (safe.read 0
      (encode false ([false,false,false,true,true]++lt) ([true,false,true,false,true,false,true,false,true,true,false]++rt) ++ zeros k))=false := by
  rw [wireFrame]
  change safe.accept (safe.read 0 ((bits rt.reverse++f33b2Link++bits lt)++zeros k))=false
  simp only [readAppend]
  have HR' : rt.reverse.length ≤ f33b2RightLayers.length := by
    rw [List.length_append] at HR
    change 11+rt.length≤19 at HR
    simp only [List.length_reverse]
    change rt.length ≤ 8
    omega
  have H := boundedRead (by decide : layersOK f33b2Right f33b2RightLayers=true)
    (by decide : 0∈f33b2Right) rt.reverse HR'
  change safe.read 0 (bits rt.reverse)∈f33b2RightEnd at H
  have I := fixed (by decide : stepTo f33b2RightEnd f33b2Link f33b2Left=true) H
  have HL' : lt.length ≤ f33b2LeftLayers.length := by
    rw [List.length_append] at HL
    change 5+lt.length≤10 at HL
    change lt.length ≤ 5
    omega
  have J := boundedRead (by decide : layersOK f33b2Left f33b2LeftLayers=true) I lt HL'
  change safe.read (safe.read (safe.read 0 (bits rt.reverse)) f33b2Link)
    (bits lt)∈f33b2LeftEnd at J
  exact zeroPadReject
    (by decide : f33b2Zeros.all (fun q=>decide (safe.next q 0∈f33b2Zeros))=true)
    (by decide : f33b2Zeros.all (fun q=> !safe.accept q)=true)
    (of_decide_eq_true (List.all_eq_true.mp
      (by decide : f33b2LeftEnd.all (fun q=>decide (q∈f33b2Zeros))=true) _ J))
    k

theorem f33b2AbsentOnTrail (lt rt : List Bool) (HR : ([true,false,true,false,true,false,true,false,true,true,false]++rt).length≤19) (HL : ([false,false,false,true,true]++lt).length≤10) (k : Nat)
    (CL : Canonical ([false,false,false,true,true]++lt)) (CR : Canonical ([true,false,true,false,true,false,true,false,true,true,false]++rt)) :
    ¬ StableTrail k (a false (pre ([false,false,false,true,true]++lt) zeroSide)
          (pre ([true,false,true,false,true,false,true,false,true,true,false]++rt) zeroSide)) :=
  fun H => liftFrame _ _ _ CL CR (f33b2Reject lt rt HR HL ) (stableOfTrail H)

private theorem f63b0Reject (lt rt : List Bool) (k : Nat) :
    safe.accept (safe.read 0
      (encode true ([false,false,false,true,true]++lt) ([true,false,true,false,true,true,true,false,true,false,false]++rt) ++ zeros k))=false := by
  rw [wireFrame]
  change safe.accept (safe.read 0 ((bits rt.reverse++f63b0Link++bits lt)++zeros k))=false
  simp only [readAppend]
  have H := unboundedRead (by decide : pass f63b0Right f63b0Right=true)
    (by decide : 0∈f63b0Right) rt.reverse
  change safe.read 0 (bits rt.reverse)∈f63b0RightEnd at H
  have I := fixed (by decide : stepTo f63b0RightEnd f63b0Link f63b0Left=true) H
  have J := unboundedRead (by decide : pass f63b0Left f63b0Left=true) I lt
  change safe.read (safe.read (safe.read 0 (bits rt.reverse)) f63b0Link)
    (bits lt)∈f63b0LeftEnd at J
  exact zeroPadReject
    (by decide : f63b0Zeros.all (fun q=>decide (safe.next q 0∈f63b0Zeros))=true)
    (by decide : f63b0Zeros.all (fun q=> !safe.accept q)=true)
    (of_decide_eq_true (List.all_eq_true.mp
      (by decide : f63b0LeftEnd.all (fun q=>decide (q∈f63b0Zeros))=true) _ J))
    k

theorem f63b0AbsentOnTrail (lt rt : List Bool) (k : Nat)
    (CL : Canonical ([false,false,false,true,true]++lt)) (CR : Canonical ([true,false,true,false,true,true,true,false,true,false,false]++rt)) :
    ¬ StableTrail k (a true (pre ([false,false,false,true,true]++lt) zeroSide)
          (pre ([true,false,true,false,true,true,true,false,true,false,false]++rt) zeroSide)) :=
  fun H => liftFrame _ _ _ CL CR (f63b0Reject lt rt ) (stableOfTrail H)

private theorem f33s0Reject (lt rt : List Bool) (HR : ([true,false,true,false,true,false,true,false,true,true]++rt).length≤10) (k : Nat) :
    safe.accept (safe.read 0
      (encode false ([false,false,false,true,true]++lt) ([true,false,true,false,true,false,true,false,true,true]++rt) ++ zeros k))=false := by
  rw [wireFrame]
  change safe.accept (safe.read 0 ((bits rt.reverse++f33s0Link++bits lt)++zeros k))=false
  simp only [readAppend]
  have HR' : rt.reverse.length ≤ f33s0RightLayers.length := by
    rw [List.length_append] at HR
    change 10+rt.length≤10 at HR
    simp only [List.length_reverse]
    change rt.length ≤ 0
    omega
  have H := boundedRead (by decide : layersOK f33s0Right f33s0RightLayers=true)
    (by decide : 0∈f33s0Right) rt.reverse HR'
  change safe.read 0 (bits rt.reverse)∈f33s0RightEnd at H
  have I := fixed (by decide : stepTo f33s0RightEnd f33s0Link f33s0Left=true) H
  have J := unboundedRead (by decide : pass f33s0Left f33s0Left=true) I lt
  change safe.read (safe.read (safe.read 0 (bits rt.reverse)) f33s0Link)
    (bits lt)∈f33s0LeftEnd at J
  exact zeroPadReject
    (by decide : f33s0Zeros.all (fun q=>decide (safe.next q 0∈f33s0Zeros))=true)
    (by decide : f33s0Zeros.all (fun q=> !safe.accept q)=true)
    (of_decide_eq_true (List.all_eq_true.mp
      (by decide : f33s0LeftEnd.all (fun q=>decide (q∈f33s0Zeros))=true) _ J))
    k

theorem f33s0AbsentOnTrail (lt rt : List Bool) (HR : ([true,false,true,false,true,false,true,false,true,true]++rt).length≤10) (k : Nat)
    (CL : Canonical ([false,false,false,true,true]++lt)) (CR : Canonical ([true,false,true,false,true,false,true,false,true,true]++rt)) :
    ¬ StableTrail k (a false (pre ([false,false,false,true,true]++lt) zeroSide)
          (pre ([true,false,true,false,true,false,true,false,true,true]++rt) zeroSide)) :=
  fun H => liftFrame _ _ _ CL CR (f33s0Reject lt rt HR ) (stableOfTrail H)

private theorem f63s0Reject (lt rt : List Bool) (HR : ([true,false,true,false,true,true,true,false,true]++rt).length≤9) (k : Nat) :
    safe.accept (safe.read 0
      (encode true ([false,false,false,true,true]++lt) ([true,false,true,false,true,true,true,false,true]++rt) ++ zeros k))=false := by
  rw [wireFrame]
  change safe.accept (safe.read 0 ((bits rt.reverse++f63s0Link++bits lt)++zeros k))=false
  simp only [readAppend]
  have HR' : rt.reverse.length ≤ f63s0RightLayers.length := by
    rw [List.length_append] at HR
    change 9+rt.length≤9 at HR
    simp only [List.length_reverse]
    change rt.length ≤ 0
    omega
  have H := boundedRead (by decide : layersOK f63s0Right f63s0RightLayers=true)
    (by decide : 0∈f63s0Right) rt.reverse HR'
  change safe.read 0 (bits rt.reverse)∈f63s0RightEnd at H
  have I := fixed (by decide : stepTo f63s0RightEnd f63s0Link f63s0Left=true) H
  have J := unboundedRead (by decide : pass f63s0Left f63s0Left=true) I lt
  change safe.read (safe.read (safe.read 0 (bits rt.reverse)) f63s0Link)
    (bits lt)∈f63s0LeftEnd at J
  exact zeroPadReject
    (by decide : f63s0Zeros.all (fun q=>decide (safe.next q 0∈f63s0Zeros))=true)
    (by decide : f63s0Zeros.all (fun q=> !safe.accept q)=true)
    (of_decide_eq_true (List.all_eq_true.mp
      (by decide : f63s0LeftEnd.all (fun q=>decide (q∈f63s0Zeros))=true) _ J))
    k

theorem f63s0AbsentOnTrail (lt rt : List Bool) (HR : ([true,false,true,false,true,true,true,false,true]++rt).length≤9) (k : Nat)
    (CL : Canonical ([false,false,false,true,true]++lt)) (CR : Canonical ([true,false,true,false,true,true,true,false,true]++rt)) :
    ¬ StableTrail k (a true (pre ([false,false,false,true,true]++lt) zeroSide)
          (pre ([true,false,true,false,true,true,true,false,true]++rt) zeroSide)) :=
  fun H => liftFrame _ _ _ CL CR (f63s0Reject lt rt HR ) (stableOfTrail H)

def ShortBorder (L R : List Bool) : Prop :=
  R.length≤14 ∨ (R.length≤16 ∧ L.length≤18) ∨
    (R.length≤19 ∧ L.length≤10) ∨ L.length≤4

theorem nineteenShortAbsent (lt rt : List Bool) (k : Nat)
    (CL : Canonical (ResidualFramedStop.leftBits++lt))
    (CR : Canonical (ResidualFramedStop.rightBits++rt))
    (H : ShortBorder (ResidualFramedStop.leftBits++lt) (ResidualFramedStop.rightBits++rt)) :
    ¬ StableTrail k (a false (pre (ResidualFramedStop.leftBits++lt) zeroSide)
          (pre (ResidualFramedStop.rightBits++rt) zeroSide)) := by
  rcases H with B|⟨B,C⟩|⟨B,C⟩|B
  · exact f19b0AbsentOnTrail lt rt B k CL CR
  · exact f19b1AbsentOnTrail lt rt B C k CL CR
  · exact f19b2AbsentOnTrail lt rt B C k CL CR
  · exact f19b3AbsentOnTrail lt rt B k CL CR

theorem thirtyThreeShortAbsent (lt rt : List Bool) (k : Nat)
    (CL : Canonical (ThirdResidualFrame.leftBits++lt))
    (CR : Canonical (ThirdResidualFrame.rightBits++rt))
    (H : ShortBorder (ThirdResidualFrame.leftBits++lt) (ThirdResidualFrame.rightBits++rt)) :
    ¬ StableTrail k (a false (pre (ThirdResidualFrame.leftBits++lt) zeroSide)
          (pre (ThirdResidualFrame.rightBits++rt) zeroSide)) := by
  rcases H with B|⟨B,C⟩|⟨B,C⟩|B
  · exact f33b0AbsentOnTrail lt rt B k CL CR
  · exact f33b1AbsentOnTrail lt rt B C k CL CR
  · exact f33b2AbsentOnTrail lt rt B C k CL CR
  · have Z : 5+lt.length≤4 := by
      unfold ThirdResidualFrame.leftBits at B
      rw [List.length_append] at B
      exact B
    omega

theorem sixtyThreeCanonicalFrameAbsent (lt rt : List Bool) (k : Nat)
    (CL : Canonical (ResidualFramedStop.coldLeft++lt))
    (CR : Canonical (ResidualFramedStop.coldRight++rt)) :
    ¬ StableTrail k (a true (pre (ResidualFramedStop.coldLeft++lt) zeroSide)
          (pre (ResidualFramedStop.coldRight++rt) zeroSide)) :=
  f63b0AbsentOnTrail lt rt k CL CR

#print axioms nineteenShortAbsent
#print axioms thirtyThreeShortAbsent
#print axioms sixtyThreeCanonicalFrameAbsent


-- Encoding the physical frame can omit its known final zero cells.
def right33Canonical (rt : List Bool) : List Bool :=
  if rt=[] then [true,false,true,false,true,false,true,false,true,true]
  else ThirdResidualFrame.rightBits++rt

def right63Canonical (rt : List Bool) : List Bool :=
  if rt=[] then [true,false,true,false,true,true,true,false,true]
  else ResidualFramedStop.coldRight++rt

theorem right33CanonicalPhysical (rt : List Bool) :
    pre (right33Canonical rt) zeroSide=pre (ThirdResidualFrame.rightBits++rt) zeroSide := by
  cases rt with
  | nil =>
    change pre ([true,false,true,false,true,false,true,false,true,true] : List Bool) zeroSide =
      pre ([true,false,true,false,true,false,true,false,true,true]++List.replicate 1 false) zeroSide
    exact (dropPad _ _).symm
  | cons b rt => simp [right33Canonical]

theorem right63CanonicalPhysical (rt : List Bool) :
    pre (right63Canonical rt) zeroSide=pre (ResidualFramedStop.coldRight++rt) zeroSide := by
  cases rt with
  | nil =>
    change pre ([true,false,true,false,true,true,true,false,true] : List Bool) zeroSide =
      pre ([true,false,true,false,true,true,true,false,true]++List.replicate 2 false) zeroSide
    exact (dropPad _ _).symm
  | cons b rt => simp [right63Canonical]

theorem thirtyThreePhysicalShortAbsent (lt rt : List Bool) (k : Nat)
    (CL : Canonical (ThirdResidualFrame.leftBits++lt))
    (CR : Canonical (right33Canonical rt))
    (H : ShortBorder (ThirdResidualFrame.leftBits++lt) (right33Canonical rt)) :
    ¬ StableTrail k (a false (pre (ThirdResidualFrame.leftBits++lt) zeroSide)
          (pre (ThirdResidualFrame.rightBits++rt) zeroSide)) := by
  rw [←right33CanonicalPhysical]
  cases rt with
  | nil =>
    exact f33s0AbsentOnTrail lt [] (by decide) k CL CR
  | cons b rt =>
    simp only [right33Canonical,List.cons_ne_nil,if_false] at CR H ⊢
    exact thirtyThreeShortAbsent lt (b::rt) k CL CR H

theorem sixtyThreePhysicalAbsent (lt rt : List Bool) (k : Nat)
    (CL : Canonical (ResidualFramedStop.coldLeft++lt))
    (CR : Canonical (right63Canonical rt)) :
    ¬ StableTrail k (a true (pre (ResidualFramedStop.coldLeft++lt) zeroSide)
          (pre (ResidualFramedStop.coldRight++rt) zeroSide)) := by
  rw [←right63CanonicalPhysical]
  cases rt with
  | nil =>
    exact f63s0AbsentOnTrail lt [] (by decide) k CL CR
  | cons b rt =>
    simp only [right63Canonical,List.cons_ne_nil,if_false] at CR ⊢
    exact sixtyThreeCanonicalFrameAbsent lt (b::rt) k CL CR

#print axioms thirtyThreePhysicalShortAbsent
#print axioms sixtyThreePhysicalAbsent

#print axioms f19b0AbsentOnTrail
#print axioms f19b1AbsentOnTrail
#print axioms f19b2AbsentOnTrail
#print axioms f19b3AbsentOnTrail
#print axioms f33b0AbsentOnTrail
#print axioms f33b1AbsentOnTrail
#print axioms f33b2AbsentOnTrail
#print axioms f63b0AbsentOnTrail
#print axioms f33s0AbsentOnTrail
#print axioms f63s0AbsentOnTrail
#print axioms nextStable
#print axioms authenticStableTrail
end BB6.F368.ShortFrames
