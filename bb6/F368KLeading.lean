import F368PacketThinReturn

namespace BB6.F368.KLeading
open BB6.F368.TwoSweep
open BB6.F368.AuthenticAllowed (powWord powAppend)
open BB6.F368.LateDoubleKClock (p pair block k)
open BB6.F368.EvenPackets
open BB6.F368.PacketThinReturn (drainNewBank)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def baseL (L : Side) := pre tag (pre pair L)
def inBase (L R : Side) :=
  a false L (pre p (pre k (pre pair (pre pair R))))

theorem enter (L R : Side) :
    zrun 12 (inBase L R) =
      some (a false (pre pair (pre pair (baseL L))) (push true R)) := rfl

private theorem zeroPad : push false zeroSide=zeroSide := by
  funext n
  cases n <;> rfl

private theorem splitAtZero (R : Side) (H : R 0=false) : push false (pop R)=R := by
  rw [←H]
  exact (split1 R).symm

theorem finishEven (fs : List Factor) (L : Side) :
    zrun (24+excess fs) (inBase L (pre (inWord fs) zeroSide)) =
      some (a true (baseL L) (pre k (pre (outWord fs) zeroSide))) := by
  have E := costs fs
  have U := unloadBank (baseL L) (pop (pre (outWord fs) zeroSide))
  rw [splitAtZero _ (outZero fs _ rfl)] at U
  rw [show 24+excess fs=12+(loadTime fs+(4+(unloadTime fs+8))) by omega,
    zrunAdd,enter,Option.bind_some,zrunAdd,loadWord,Option.bind_some,zrunAdd,turn,
    Option.bind_some,zeroPad,zrunAdd,unloadWord fs _ _ rfl,Option.bind_some]
  change zrun 8 (a true (pre block (baseL L)) (pre (outWord fs) zeroSide))=_
  exact U

private theorem headZero (j : Nat) (R : Side) (H : R 0=false) :
    pre (powWord block j) R 0=false := by
  cases j with
  | zero => exact H
  | succ j => rw [←powAppend block j,preAppend]; rfl

theorem finishOdd (j : Nat) (fs : List Factor) (L : Side) :
    zrun (66+42*j+excess fs) (inBase L (pre (powWord block j)
      (pre k (pre (inWord fs) zeroSide)))) =
      some (a true (baseL L) (pre seam (pre (powWord block (j+1)) (pre (outWord fs) zeroSide)))) := by
  -- Same inner loading and unloading cycle as the P A odd lemma;
  -- move the first difference into an equality of its prepared interior.
  let R := pre (powWord block j) (pre k (pre (inWord fs) zeroSide))
  have C := BB6.F368.PacketThinReturn.oddThinReturn j fs (baseL L)
  rw [show 58+42*j+excess fs=4+(54+42*j+excess fs) by omega,zrunAdd,entry,Option.bind_some] at C
  rw [show 66+42*j+excess fs=12+(54+42*j+excess fs) by omega,zrunAdd,enter,Option.bind_some]
  exact C

theorem finishEveryEven (w : List Token) (E : packetCount w % 2=0) (L : Side) :
    ∃ fs, factorTokens fs=w ∧
      zrun (24+excess fs) (inBase L (pre (tokenBits w) zeroSide)) =
      some (a true (baseL L) (pre k (pre (outWord fs) zeroSide))) := by
  obtain ⟨fs,F⟩ := (parseParity w).1 E
  refine ⟨fs,F,?_⟩
  rw [←F,expansion]
  exact finishEven fs L

private theorem replicateBits (j : Nat) (ts : List Token) :
    tokenBits (List.replicate j .bank++ts)=powWord block j++tokenBits ts := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,tokenBits,ih,←List.append_assoc,←powAppend block j]

theorem finishEveryOdd (w : List Token) (E : packetCount w % 2=1) (L : Side) :
    ∃ j fs, List.replicate j .bank ++ .packet :: factorTokens fs=w ∧
      zrun (66+42*j+excess fs) (inBase L (pre (tokenBits w) zeroSide)) =
      some (a true (baseL L) (pre seam (pre (powWord block (j+1)) (pre (outWord fs) zeroSide)))) := by
  obtain ⟨j,fs,F⟩ := (parseParity w).2 E
  refine ⟨j,fs,F,?_⟩
  have E' : tokenBits w=powWord block j++k++inWord fs := by
    rw [←F,replicateBits,tokenBits,expansion,List.append_assoc]
  rw [E',preAppend,preAppend]
  exact finishOdd j fs L

theorem evenSeam (L R : Side) :
    zrun 5 (a true (baseL L) (pre k R)) =
      some (a false (pre [true,false,true,false,true] L) (pre p (pre k R))) := rfl

theorem oddSeamZeros (L R : Side) :
    zrun 39 (a true (baseL (pre [false,false,false,false,false] L)) (pre seam R)) =
      some (a false L (pre p (pre k (pre k (pre pair (pre pair R)))))) := rfl

theorem oddSeamEmpty (R : Side) :
    zrun 39 (a true (baseL zeroSide) (pre seam R)) =
      some (a false zeroSide (pre p (pre k (pre k (pre pair (pre pair R)))))) := by
  have C := oddSeamZeros zeroSide R
  simp only [pre,List.foldr_cons,List.foldr_nil,zeroPad] at C
  exact C

def outputTokens : List Factor → List Token
  | [] => []
  | .bank :: fs => .packet :: outputTokens fs
  | .packet j :: fs => .packet :: (List.replicate (j+1) .bank ++ outputTokens fs)

theorem outputExpansion (fs : List Factor) : tokenBits (outputTokens fs)=outWord fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | bank => rw [outputTokens,tokenBits,ih,outWord,output]
    | packet j =>
      rw [outputTokens,tokenBits,replicateBits,ih,outWord,output,List.append_assoc]

theorem countAppend (v w : List Token) : packetCount (v++w)=packetCount v+packetCount w := by
  induction v with
  | nil => simp [packetCount]
  | cons c v ih => cases c <;> simp only [List.cons_append,packetCount,ih] <;> omega

theorem countBanks (j : Nat) : packetCount (List.replicate j .bank)=0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ,packetCount,ih]

theorem outputCount (fs : List Factor) : packetCount (outputTokens fs)=fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | bank => rw [outputTokens,packetCount,ih,List.length_cons]
    | packet j => rw [outputTokens,packetCount,countAppend,countBanks,ih,List.length_cons]; omega

def nextPayload (j : Nat) (fs : List Factor) : List Token :=
  List.replicate (j+1) .bank++outputTokens fs

theorem payloadCount (j : Nat) (fs : List Factor) :
    packetCount (nextPayload j fs)=fs.length := by
  rw [nextPayload,countAppend,countBanks,outputCount,Nat.zero_add]

theorem payloadExpand (j : Nat) (fs : List Factor) :
    pre (tokenBits (nextPayload j fs)) zeroSide =
      pre (powWord block (j+1)) (pre (outWord fs) zeroSide) := by
  rw [nextPayload,replicateBits,outputExpansion,preAppend]

/-- Every odd P A entrance with an empty left deposits a K-leading
entrance whose next packet parity is exactly the parity of the number
of factors in the previous even suffix, not the old K parity. -/
theorem emptyOddPayload (j : Nat) (fs : List Factor) :
    zrun (89+42*j+excess fs)
      (a false zeroSide (pre p (pre pair (pre (powWord block j)
        (pre k (pre (inWord fs) zeroSide)))))) =
      some (inBase zeroSide (pre (tokenBits (nextPayload j fs)) zeroSide)) := by
  rw [payloadExpand,inBase]
  exact BB6.F368.PacketThinReturn.oddEmptyWide j fs

def baseMany (n : Nat) (L : Side) := pre (powWord tag (n+1)) (pre pair L)
def inMany (n : Nat) (L R : Side) :=
  a false L (pre p (pre (powWord k (n+1)) (pre pair (pre pair R))))

private theorem startK (L R : Side) :
    zrun 8 (a false L (pre p (pre k R))) =
      some (a false (baseL L) (push true R)) := rfl
private theorem loadTwoPairs (L R : Side) :
    zrun 4 (a false L (push true (pre pair (pre pair R)))) =
      some (a false (pre pair (pre pair L)) (push true R)) := rfl

theorem loadTags (n : Nat) (L R : Side) :
    zrun (6*n) (a false L (push true (pre (powWord k n) R))) =
      some (a false (pre (powWord tag n) L) (push true R)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [show 6*(n+1)=6+6*n by omega,zrunAdd,←powAppend k n,preAppend,
      loadPacket,Option.bind_some,ih]
    simp only [powWord,preAppend]

theorem enterMany (n : Nat) (L R : Side) :
    zrun (12+6*n) (inMany n L R) =
      some (a false (pre pair (pre pair (baseMany n L))) (push true R)) := by
  rw [show 12+6*n=8+(6*n+4) by omega,inMany,←powAppend k n,preAppend,
    zrunAdd,startK,Option.bind_some,zrunAdd,loadTags,Option.bind_some,loadTwoPairs]
  simp only [baseL,baseMany,powWord,preAppend]

theorem finishManyEven (n : Nat) (fs : List Factor) (L : Side) :
    zrun (24+6*n+excess fs) (inMany n L (pre (inWord fs) zeroSide)) =
      some (a true (baseMany n L) (pre k (pre (outWord fs) zeroSide))) := by
  have E := costs fs
  have U := unloadBank (baseMany n L) (pop (pre (outWord fs) zeroSide))
  rw [splitAtZero _ (outZero fs _ rfl)] at U
  rw [show 24+6*n+excess fs=(12+6*n)+(loadTime fs+(4+(unloadTime fs+8))) by omega,
    zrunAdd,enterMany,Option.bind_some,zrunAdd,loadWord,Option.bind_some,zrunAdd,turn,
    Option.bind_some,zeroPad,zrunAdd,unloadWord fs _ _ rfl,Option.bind_some]
  change zrun 8 (a true (pre block (baseMany n L)) (pre (outWord fs) zeroSide))=_
  exact U

theorem finishManyOdd (n j : Nat) (fs : List Factor) (L : Side) :
    zrun (66+6*n+42*j+excess fs) (inMany n L (pre (powWord block j)
      (pre k (pre (inWord fs) zeroSide)))) =
      some (a true (baseMany n L) (pre seam (pre (powWord block (j+1)) (pre (outWord fs) zeroSide)))) := by
  have C := BB6.F368.PacketThinReturn.oddThinReturn j fs (baseMany n L)
  rw [show 58+42*j+excess fs=4+(54+42*j+excess fs) by omega,zrunAdd,entry,Option.bind_some] at C
  rw [show 66+6*n+42*j+excess fs=(12+6*n)+(54+42*j+excess fs) by omega,zrunAdd,enterMany,Option.bind_some]
  exact C

def seamUnit : List Bool := pair++k++pair++pair

theorem twoTagSeam (L R : Side) :
    zrun 44 (a true (pre tag (pre tag L)) (pre seam R)) =
      some (a true L (pre seam (pre seamUnit R))) := rfl

private theorem doubleTag (m : Nat) :
    powWord tag (2*(m+1))=tag++tag++powWord tag (2*m) := by
  rw [show 2*(m+1)=2*m+1+1 by omega,←powAppend tag (2*m+1),←powAppend tag (2*m)]
  simp only [List.append_assoc]

theorem drainTags (m : Nat) (L R : Side) :
    zrun (44*m) (a true (pre (powWord tag (2*m)) L) (pre seam R)) =
      some (a true L (pre seam (pre (powWord seamUnit m) R))) := by
  induction m generalizing R with
  | zero => rfl
  | succ m ih =>
    rw [show 44*(m+1)=44+44*m by omega,zrunAdd,doubleTag,preAppend,preAppend,
      twoTagSeam,Option.bind_some,ih]
    simp only [powWord,preAppend]

theorem zeroTagSeamEmpty (R : Side) :
    zrun 43 (a true (pre pair zeroSide) (pre seam R)) =
      some (a false zeroSide (pre p (pre k (pre block R)))) := by
  rw [show (43:Nat)=12+(12+19) by decide,zrunAdd,BB6.F368.PacketThinReturn.seamMove,
    Option.bind_some,zrunAdd,BB6.F368.PacketThinReturn.emptyRestart,
    Option.bind_some,BB6.F368.PacketThinReturn.emptyTransfer]
  rfl

theorem evenTagsEmpty (m : Nat) (R : Side) :
    zrun (43+44*m) (a true (pre (powWord tag (2*m)) (pre pair zeroSide)) (pre seam R)) =
      some (a false zeroSide (pre p (pre k (pre block (pre (powWord seamUnit m) R))))) := by
  rw [show 43+44*m=44*m+43 by omega,zrunAdd,drainTags,Option.bind_some,zeroTagSeamEmpty]

theorem oddTagsEmpty (m : Nat) (R : Side) :
    zrun (39+44*m) (a true (pre (powWord tag (2*m+1)) (pre pair zeroSide)) (pre seam R)) =
      some (a false zeroSide (pre p (pre k (pre k (pre pair (pre pair (pre (powWord seamUnit m) R))))))) := by
  rw [show 39+44*m=44*m+39 by omega,zrunAdd,powWord,preAppend,drainTags,Option.bind_some]
  exact oddSeamEmpty _

theorem oneTagK (L R : Side) :
    zrun 5 (a true (pre tag L) (pre k R)) =
      some (a false (pre p L) (pre p (pre k R))) := rfl

theorem evenPayloadWide (n : Nat) (fs : List Factor) (L : Side) :
    zrun (29+6*n+excess fs) (inMany n L (pre (inWord fs) zeroSide)) =
      some (a false (pre p (pre (powWord tag n) (pre pair L)))
        (pre p (pre k (pre (outWord fs) zeroSide)))) := by
  rw [show 29+6*n+excess fs=(24+6*n+excess fs)+5 by omega,zrunAdd,finishManyEven,
    Option.bind_some,baseMany,←powAppend tag n,preAppend,oneTagK]

theorem oddLeadingWide (m j : Nat) (fs : List Factor) :
    zrun (105+56*m+42*j+excess fs) (inMany (2*m) zeroSide (pre (powWord block j)
      (pre k (pre (inWord fs) zeroSide)))) =
      some (a false zeroSide (pre p (pre k (pre k (pre pair (pre pair
        (pre (powWord seamUnit m) (pre (powWord block (j+1)) (pre (outWord fs) zeroSide))))))))) := by
  rw [show 105+56*m+42*j+excess fs=(66+6*(2*m)+42*j+excess fs)+(39+44*m) by omega,
    zrunAdd,finishManyOdd,Option.bind_some,baseMany,oddTagsEmpty]

theorem evenLeadingWide (m j : Nat) (fs : List Factor) :
    zrun (159+56*m+42*j+excess fs) (inMany (2*m+1) zeroSide (pre (powWord block j)
      (pre k (pre (inWord fs) zeroSide)))) =
      some (a false zeroSide (pre p (pre k (pre block (pre (powWord seamUnit (m+1))
        (pre (powWord block (j+1)) (pre (outWord fs) zeroSide))))))) := by
  rw [show 159+56*m+42*j+excess fs=(66+6*(2*m+1)+42*j+excess fs)+(43+44*(m+1)) by omega,
    zrunAdd,finishManyOdd,Option.bind_some,baseMany,
    show 2*m+1+1=2*(m+1) by omega,evenTagsEmpty]

#print axioms oddLeadingWide
#print axioms evenLeadingWide
#print axioms evenPayloadWide
#print axioms evenTagsEmpty
#print axioms oddTagsEmpty
#print axioms finishManyEven
#print axioms finishManyOdd
#print axioms finishEveryOdd
#print axioms emptyOddPayload
#print axioms evenSeam
#print axioms oddSeamEmpty
#print axioms finishEveryEven
#print axioms finishOdd
end BB6.F368.KLeading
