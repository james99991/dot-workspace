import F368ConnectorOriginCertificate
import F368SeparatorConnector

/- Before the first dirty left boundary, the one-K empty-left
connector cannot be the output of a successful selected episode.
The two-or-more-K connector has a different predecessor language. -/
namespace BB6.F368.ConnectorOrigin
open BB6.F368.TwoSweep
open BB6.F368.BufferedWire
open BB6.F368.CodeWords
open BB6.F368.CanonicalPath
open BB6.F368.FiniteProduct
open BB6.F368.AuthenticAllowed (acceptedCanonicalRight wordsClosed acceptedHasHead)
open BB6.F368.ExtendedFatal (Stable)
open BB6.F368.ExtendedFatalCertificate (banned safe wordSafeIff)
open BB6.F368.ConnectorOriginCertificate hiding accepted
open BB6.F368.FatalProductCertificate (allowed model)
open BB6.F368.RightLanguage (Lang)
open BB6.F368.BufferedTable (decode numericRows)
open BB6.F368.SymbolicOuter (numericPath numericFinish)
open BB6.F368.LeftProvenance (Has11)

set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

private theorem readAppend (d : DFA) (q : Nat) (as bs : List Nat) :
    d.read q (as++bs)=d.read (d.read q as) bs := List.foldl_append

private theorem noAdjDrop (b : Bool) (L : Side) (H : ¬ Has11 (push b L)) :
    ¬ Has11 L := by
  rintro ⟨i,X,Y⟩
  exact H ⟨i+1,X,Y⟩

private theorem noAdjZero (L : Side) (H : ¬ Has11 L) :
    ¬ Has11 (push false L) := by
  rintro ⟨i,X,Y⟩
  cases i with
  | zero => contradiction
  | succ i => exact H ⟨i,X,Y⟩

private theorem leftRead (l : List Bool) (b : Bool)
    (H : ¬ Has11 (push b (pre l zeroSide))) :
    adjacent.accept (adjacent.read (if b then 3 else 2) (bits l))=false := by
  induction l generalizing b with
  | nil => cases b <;> rfl
  | cons c l ih =>
    have K := noAdjDrop _ _ H
    cases b <;> cases c
    · exact ih false K
    · exact ih true K
    · exact ih false K
    · exact False.elim (H ⟨0,rfl,rfl⟩)

private theorem beforeLeft (w : List Bool) : adjacent.read 0 (bits w)=0 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> exact ih

theorem cleanBits (x : Bool) (l r : List Bool) (H : ¬ Has11 (pre l zeroSide)) :
    adjacent.accept (adjacent.read 0 (encode x l r))=false := by
  unfold encode
  rw [readAppend,readAppend,beforeLeft]
  cases x <;> exact leftRead l false (noAdjZero _ H)

private def singleStem : List Bool := [true,false,true,false,true,true,false,true,false,true,true,false,true]

def EmptySingle (c : Zip) : Prop :=
  ∃ R, c=a false zeroSide (pre singleStem R)

private theorem atLastTrue (a : List Bool) (T : Side) :
    pre (a++[true]) T a.length=true := by
  induction a with
  | nil => rfl
  | cons b a ih => exact ih

theorem prefixPhysical (p r : List Bool) (T : Side) (C : Canonical p)
    (H : pre p T=pre r zeroSide) : ∃ v, r=p++v := by
  induction p generalizing r with
  | nil => exact ⟨r,rfl⟩
  | cons b p ih =>
    cases r with
    | nil =>
      rcases C with C|⟨a,E⟩
      · contradiction
      · have J := congrFun H a.length
        rw [E,atLastTrue] at J
        contradiction
    | cons c r =>
      have B : b=c := congrFun H 0
      subst c
      obtain ⟨v,V⟩ := ih _ (canonicalCons C) (congrArg pop H)
      exact ⟨v,by rw [V]; rfl⟩

private theorem beforeBits (w : List Bool) (q : Nat) (Q : q∈beforeStates) :
    emptySingle.read q (bits w)∈beforeStates := by
  induction w generalizing q with
  | nil => exact Q
  | cons b w ih =>
    cases b
    · exact ih _ (of_decide_eq_true (List.all_eq_true.mp before0 q Q))
    · exact ih _ (of_decide_eq_true (List.all_eq_true.mp before1 q Q))

private theorem afterBits (l : List Bool) (q : Nat) (Q : q∈afterStates)
    (L : pre l zeroSide=zeroSide) : emptySingle.accept (emptySingle.read q (bits l))=true := by
  induction l generalizing q with
  | nil => exact List.all_eq_true.mp ConnectorOriginCertificate.accepted q Q
  | cons b l ih =>
    have B : b=false := congrFun L 0
    subst b
    exact ih _ (of_decide_eq_true (List.all_eq_true.mp after0 q Q)) (congrArg pop L)

theorem recognizesEmptySingle {x : Bool} {l r : List Bool}
    (H : EmptySingle (a x (pre l zeroSide) (pre r zeroSide))) :
    emptySingle.accept (emptySingle.read 0 (encode x l r))=true := by
  obtain ⟨T,E⟩ := H
  have B : x=false := congrArg Zip.bit E
  subst x
  have R : pre singleStem T=pre r zeroSide := (congrArg Zip.r E).symm
  have C : Canonical singleStem :=
    Or.inr ⟨[true,false,true,false,true,true,false,true,false,true,true,false],rfl⟩
  obtain ⟨far,rfl⟩ := prefixPhysical singleStem r T C R
  rw [show encode false l (singleStem++far)=bits far.reverse++stamp++bits l by
    unfold encode; rw [List.reverse_append]; simp only [bits,List.map_append,List.append_assoc]; rfl,
    readAppend,readAppend]
  have J := beforeBits far.reverse 0 first
  exact afterBits l _ (of_decide_eq_true (List.all_eq_true.mp bridge _ J)) (congrArg Zip.l E)

private theorem noWire {u w : List Nat} (S : sees u w)
    (alpha : ∀ b∈u,b∈[0,1,2])
    (H : cleanInput.accept (cleanInput.read 0 u)=true) :
    emptySingle.accept (emptySingle.read 0 w)=false := by
  obtain ⟨i,s,out,fin,P,F,rfl⟩ := S
  have Q : ∃ j, decode.getD j none=some i.state ∧ (j,bits i.padding)∈model.entries := by
    cases i
    · exact ⟨0,rfl,by decide⟩
    · exact ⟨1,rfl,by decide⟩
    · exact ⟨2,rfl,by decide⟩
  obtain ⟨j,J,E⟩ := Q
  obtain ⟨k,K,P'⟩ := numericPath numericRows J P
  exact noCleanConnectorWord E P' (numericFinish numericRows K F) alpha H

/-- This is an origin condition on an entire empty-left connector
prefix. It applies before the first dirty left cut; it does not
exclude later clean returns whose predecessor was dirty. -/
theorem cleanStableCannotEmitSingle {c : Zip} (H : Stable c) (C : ¬ Has11 c.l) :
    (∃ n J K, 0<n ∧ zrun n c=some (d1 J K)) ∨
    (∃ n d, 0<n ∧ zrun n c=some d ∧ ¬ EmptySingle d) := by
  obtain ⟨x,ell,rho,rfl,A,B,pr,lang⟩ := H
  have K : cleanInput.accept (cleanInput.read 0 (encode x ell rho))=true := by
    rw [cleanWordIff _ (encodeAlpha _ _ _),wordSafeIff _ (encodeAlpha _ _ _),A,B,cleanBits x ell rho C]
    rfl
  obtain ⟨vs,v,ts,rfl⟩ := canonicalInputSplit rho (acceptedCanonicalRight A) pr lang
  rcases canonicalPhysicalPaths x v ell vs ts pr lang with stop|ret
  · exact Or.inl stop
  · obtain ⟨n,h,lo,ro,N,Z,S,langOut,prOut⟩ := ret
    exact Or.inr ⟨n,_,N,Z,fun X => Bool.noConfusion ((recognizesEmptySingle X).symm.trans (noWire S (encodeAlpha _ _ _) K))⟩

theorem singlePreparedIsCovered (m j : Nat) :
    EmptySingle (a false zeroSide (BB6.F368.SeparatorConnector.parentSingle m j)) := by
  obtain ⟨T,E⟩ := BB6.F368.SeparatorConnector.suffixFront 0 m j
  refine ⟨T,?_⟩
  unfold BB6.F368.SeparatorConnector.parentSingle
  rw [E]
  rfl

#print axioms singlePreparedIsCovered
#print axioms recognizesEmptySingle
#print axioms cleanStableCannotEmitSingle
end BB6.F368.ConnectorOrigin
