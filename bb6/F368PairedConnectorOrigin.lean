import F368PairedConnectorCertificate
import F368ConnectorOrigin

/- A0 sources whose old left 1s all have the same parity cannot
produce either of the two empty-left connectors in one episode.
No assertion is made that this alignment is an invariant. -/
namespace BB6.F368.PairedConnectorOrigin
open BB6.F368.TwoSweep
open BB6.F368.BufferedWire
open BB6.F368.CodeWords
open BB6.F368.CanonicalPath
open BB6.F368.FiniteProduct
open BB6.F368.AuthenticAllowed (acceptedCanonicalRight)
open BB6.F368.ExtendedFatal (Stable)
open BB6.F368.ExtendedFatalCertificate (banned safe wordSafeIff)
open BB6.F368.PairedConnectorCertificate hiding accepted
open BB6.F368.FatalProductCertificate (allowed model)
open BB6.F368.BufferedTable (decode numericRows)
open BB6.F368.SymbolicOuter (numericPath numericFinish)
open BB6.F368.ConnectorOrigin (prefixPhysical)

set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

def Aligned (L : Side) : Prop :=
  (∀ i, L (2*i)=false) ∨ ∀ i, L (2*i+1)=false

private theorem readAppend (d : DFA) (q : Nat) (as bs : List Nat) :
    d.read q (as++bs)=d.read (d.read q as) bs := List.foldl_append

private theorem pairWalk (l : List Bool) (q : Nat) (Q : q=2 ∨ q=3)
    (H : ∀ i, pre l zeroSide (2*i)=false) :
    adjacent.accept (adjacent.read q (bits l))=false := by
  cases l with
  | nil => rcases Q with rfl|rfl <;> rfl
  | cons a l =>
    have A : a=false := H 0
    subst a
    cases l with
    | nil => rcases Q with rfl|rfl <;> rfl
    | cons b l =>
      have K (i : Nat) : pre l zeroSide (2*i)=false := by
        have J := H (i+1)
        rw [show 2*(i+1)=2*i+1+1 by omega] at J
        exact J
      rcases Q with rfl|rfl <;> cases b
      · exact pairWalk l 2 (Or.inl rfl) K
      · exact pairWalk l 3 (Or.inr rfl) K
      · exact pairWalk l 3 (Or.inr rfl) K
      · exact pairWalk l 3 (Or.inr rfl) K
termination_by l.length

private theorem beforeLeft (w : List Bool) : adjacent.read 0 (bits w)=0 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> exact ih

theorem alignedBits (l r : List Bool) (H : Aligned (pre l zeroSide)) :
    adjacent.accept (adjacent.read 0 (encode false l r))=false := by
  unfold encode
  rw [readAppend,readAppend,beforeLeft]
  rcases H with even|odd
  · exact pairWalk l 2 (Or.inl rfl) even
  · cases l with
    | nil => rfl
    | cons b l =>
      have K (i : Nat) : pre l zeroSide (2*i)=false := odd i
      cases b
      · exact pairWalk l 2 (Or.inl rfl) K
      · exact pairWalk l 3 (Or.inr rfl) K

private def stem (two : Bool) : List Bool :=
  if two then [true,false,true,false,true,false,true,true,false,true,true,false,true]
  else [true,false,true,false,true,true,false,true,false,true,true,false,true]

def EmptyConnector (c : Zip) : Prop :=
  ∃ (two : Bool) (R : Side), c=a false zeroSide (pre (stem two) R)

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
  | nil => exact List.all_eq_true.mp PairedConnectorCertificate.accepted q Q
  | cons b l ih =>
    have B : b=false := congrFun L 0
    subst b
    exact ih _ (of_decide_eq_true (List.all_eq_true.mp after0 q Q)) (congrArg pop L)

theorem recognizesEmptyConnector {x : Bool} {l r : List Bool}
    (H : EmptyConnector (a x (pre l zeroSide) (pre r zeroSide))) :
    emptySingle.accept (emptySingle.read 0 (encode x l r))=true := by
  obtain ⟨two,T,E⟩ := H
  have B : x=false := congrArg Zip.bit E
  subst x
  have R : pre (stem two) T=pre r zeroSide := (congrArg Zip.r E).symm
  have C : Canonical (stem two) := by
    cases two
    · exact Or.inr ⟨[true,false,true,false,true,true,false,true,false,true,true,false],rfl⟩
    · exact Or.inr ⟨[true,false,true,false,true,false,true,true,false,true,true,false],rfl⟩
  obtain ⟨far,rfl⟩ := prefixPhysical (stem two) r T C R
  rw [show encode false l (stem two++far)=
    bits far.reverse++(if two then stampTwo else stamp)++bits l by
    unfold encode; rw [List.reverse_append]; simp only [bits,List.map_append,List.append_assoc]; cases two <;> rfl,
    readAppend,readAppend]
  have J := beforeBits far.reverse 0 first
  apply afterBits l _ _ (congrArg Zip.l E)
  cases two
  · exact of_decide_eq_true (List.all_eq_true.mp bridge _ J)
  · exact of_decide_eq_true (List.all_eq_true.mp bridgeTwo _ J)

private theorem noWire {u w : List Nat} (S : sees u w)
    (alpha : ∀ b∈u,b∈[0,1,2])
    (H : pairedInput.accept (pairedInput.read 0 u)=true) :
    emptySingle.accept (emptySingle.read 0 w)=false := by
  obtain ⟨i,s,out,fin,P,F,rfl⟩ := S
  have Q : ∃ j, decode.getD j none=some i.state ∧ (j,bits i.padding)∈model.entries := by
    cases i
    · exact ⟨0,rfl,by decide⟩
    · exact ⟨1,rfl,by decide⟩
    · exact ⟨2,rfl,by decide⟩
  obtain ⟨j,J,E⟩ := Q
  obtain ⟨k,K,P'⟩ := numericPath numericRows J P
  exact noPairedConnectorWord E P' (numericFinish numericRows K F) alpha H

theorem alignedA0CannotEmitConnector {c : Zip} (H : Stable c)
    (X : c.bit=false) (C : Aligned c.l) :
    (∃ n J K, 0<n ∧ zrun n c=some (d1 J K)) ∨
    (∃ n d, 0<n ∧ zrun n c=some d ∧ ¬ EmptyConnector d) := by
  obtain ⟨x,ell,rho,rfl,A,B,pr,lang⟩ := H
  change x=false at X
  subst x
  have K : pairedInput.accept (pairedInput.read 0 (encode false ell rho))=true := by
    rw [pairedWordIff _ (encodeAlpha _ _ _),wordSafeIff _ (encodeAlpha _ _ _),A,B,alignedBits ell rho C]
    rfl
  obtain ⟨vs,v,ts,rfl⟩ := canonicalInputSplit rho (acceptedCanonicalRight A) pr lang
  rcases canonicalPhysicalPaths false v ell vs ts pr lang with stop|ret
  · exact Or.inl stop
  · obtain ⟨n,h,lo,ro,N,Z,S,langOut,prOut⟩ := ret
    exact Or.inr ⟨n,_,N,Z,fun X => Bool.noConfusion ((recognizesEmptyConnector X).symm.trans (noWire S (encodeAlpha _ _ _) K))⟩

theorem allPreparedConnectorsCovered (n m j : Nat) :
    EmptyConnector (a false zeroSide (BB6.F368.SeparatorConnector.parent n m j)) := by
  cases n with
  | zero =>
    obtain ⟨T,E⟩ := BB6.F368.SeparatorConnector.suffixFront 0 m j
    refine ⟨false,T,?_⟩
    unfold BB6.F368.SeparatorConnector.parent BB6.F368.SeparatorConnector.parentSingle
    rw [E]
    rfl
  | succ n =>
    obtain ⟨T,E⟩ := BB6.F368.SeparatorConnector.suffixFront n m j
    refine ⟨true,T,?_⟩
    change a false zeroSide (BB6.F368.SeparatorConnector.parentDouble n m j) = _
    unfold BB6.F368.SeparatorConnector.parentDouble
    rw [E]
    rfl

#print axioms allPreparedConnectorsCovered
#print axioms alignedBits
#print axioms recognizesEmptyConnector
#print axioms alignedA0CannotEmitConnector
end BB6.F368.PairedConnectorOrigin
