import F368PurePairStop

namespace BB6.F368.EvenPackets
open BB6.F368.TwoSweep
open BB6.F368.AuthenticAllowed (powWord powAppend)
open BB6.F368.LateDoubleKClock (p pair block k left cap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def tag : List Bool := [false,false,false,true,false,true]

theorem entry (L R : Side) :
    zrun 4 (a false L (pre p (pre pair R))) =
      some (a false (pre pair (pre pair L)) (push true R)) := rfl
theorem loadBank (L R : Side) :
    zrun 6 (a false L (push true (pre block R))) =
      some (a false (pre block L) (push true R)) := rfl
theorem loadPacket (L R : Side) :
    zrun 6 (a false L (push true (pre k R))) =
      some (a false (pre tag L) (push true R)) := rfl
theorem turn (L : Side) :
    zrun 4 (a false L (push true zeroSide)) =
      some (a true (pre pair L) (push false zeroSide)) := rfl
theorem unloadBank (L R : Side) :
    zrun 8 (a true (pre block L) (push false R)) =
      some (a true L (pre k (push false R))) := rfl
theorem unloadGap (L R : Side) :
    zrun 36 (a true (pre pair (pre tag (pre block L))) (push false R)) =
      some (a true (pre pair (pre tag L)) (pre block (push false R))) := rfl
theorem unloadPair (L R : Side) :
    zrun 44 (a true (pre pair (pre tag (pre tag L))) (push false R)) =
      some (a true (pre pair L) (pre k (pre block (push false R)))) := rfl

private theorem zeroPad : push false zeroSide=zeroSide := by
  funext n
  cases n <;> rfl

private theorem splitAtZero (R : Side) (H : R 0=false) : push false (pop R)=R := by
  rw [←H]
  exact (split1 R).symm

inductive Factor
  | bank
  | packet (gap : Nat)

def input : Factor → List Bool
  | .bank => block
  | .packet j => k++powWord block j++k
def stack : Factor → List Bool
  | .bank => block
  | .packet j => tag++powWord block j++tag
def output : Factor → List Bool
  | .bank => k
  | .packet j => k++powWord block (j+1)
def loads : Factor → Nat
  | .bank => 6
  | .packet j => 12+6*j
def unloads : Factor → Nat
  | .bank => 8
  | .packet j => 44+36*j

private theorem loadBanks (n : Nat) (L R : Side) :
    zrun (6*n) (a false L (push true (pre (powWord block n) R))) =
      some (a false (pre (powWord block n) L) (push true R)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [show 6*(n+1)=6+6*n by omega,zrunAdd,←powAppend block n,preAppend,
      loadBank,Option.bind_some,ih]
    rw [←preAppend (powWord block n) block L,←(show powWord block (n+1)=powWord block n++block from rfl),←powAppend block n]

theorem loadFactor (f : Factor) (L R : Side) :
    zrun (loads f) (a false L (push true (pre (input f) R))) =
      some (a false (pre (stack f) L) (push true R)) := by
  cases f with
  | bank => exact loadBank L R
  | packet j =>
    simp only [loads,input,stack,preAppend]
    rw [show 12+6*j=6+(6*j+6) by omega,zrunAdd,loadPacket,Option.bind_some,
      zrunAdd,loadBanks,Option.bind_some,loadPacket]

private theorem unloadGaps (n : Nat) (L R : Side) (H : R 0=false) :
    zrun (36*n) (a true (pre pair (pre tag (pre (powWord block n) L))) R) =
      some (a true (pre pair (pre tag L)) (pre (powWord block n) R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have E := splitAtZero R H
    have U := unloadGap (pre (powWord block n) L) (pop R)
    rw [E] at U
    rw [show 36*(n+1)=36+36*n by omega,zrunAdd,←powAppend block n,preAppend,U,
      Option.bind_some,ih (pre block R) (by rfl)]
    rw [←preAppend (powWord block n) block R,←(show powWord block (n+1)=powWord block n++block from rfl),←powAppend block n]

theorem outputZero (f : Factor) (R : Side) : pre (output f) R 0=false := by
  cases f <;> rfl

theorem unloadFactor (f : Factor) (L R : Side) (H : R 0=false) :
    zrun (unloads f) (a true (pre pair (pre (stack f) L)) R) =
      some (a true (pre pair L) (pre (output f) R)) := by
  cases f with
  | bank =>
    have U := unloadBank (pre pair L) (pop R)
    rw [splitAtZero R H] at U
    exact U
  | packet j =>
    simp only [unloads,stack,output,preAppend]
    have U := unloadPair L (pop (pre (powWord block j) R))
    have Z : pre (powWord block j) R 0=false := by
      cases j with
      | zero => exact H
      | succ j =>
        rw [←powAppend block j,preAppend]
        rfl
    rw [splitAtZero _ Z] at U
    rw [show 44+36*j=36*j+44 by omega,zrunAdd,unloadGaps j _ R H,Option.bind_some,U,
      ←powAppend block j,preAppend]

def inWord : List Factor → List Bool
  | [] => []
  | f::fs => input f++inWord fs
def outWord : List Factor → List Bool
  | [] => []
  | f::fs => output f++outWord fs
def loadTime : List Factor → Nat
  | [] => 0
  | f::fs => loads f+loadTime fs
def unloadTime : List Factor → Nat
  | [] => 0
  | f::fs => unloadTime fs+unloads f
def saved : List Factor → Side → Side
  | [],L => L
  | f::fs,L => saved fs (pre (stack f) L)

theorem loadWord (fs : List Factor) (L R : Side) :
    zrun (loadTime fs) (a false L (push true (pre (inWord fs) R))) =
      some (a false (saved fs L) (push true R)) := by
  induction fs generalizing L with
  | nil => rfl
  | cons f fs ih =>
    rw [loadTime,inWord,preAppend,zrunAdd,loadFactor,Option.bind_some,ih,saved]

theorem outZero (fs : List Factor) (R : Side) (H : R 0=false) : pre (outWord fs) R 0=false := by
  cases fs with
  | nil => exact H
  | cons f fs => rw [outWord,preAppend,outputZero]

theorem unloadWord (fs : List Factor) (L R : Side) (H : R 0=false) :
    zrun (unloadTime fs) (a true (pre pair (saved fs L)) R) =
      some (a true (pre pair L) (pre (outWord fs) R)) := by
  induction fs generalizing L with
  | nil => rfl
  | cons f fs ih =>
    rw [unloadTime,saved,zrunAdd,ih,Option.bind_some,unloadFactor f _ _ (outZero fs R H),
      outWord,preAppend]

def excess : List Factor → Nat
  | [] => 0
  | .bank :: fs => 14+excess fs
  | .packet j :: fs => 56+42*j+excess fs
theorem costs (fs : List Factor) :
    loadTime fs+unloadTime fs=excess fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases f <;> simp only [loads,unloads,loadTime,unloadTime,excess] <;> omega

/-- All words built from lone six-bit alternating banks and pairs of
K packets with any number of intervening banks. -/
theorem halt (fs : List Factor) (L : Side) :
    zrun (21+excess fs)
      (a false (pre left L) (pre p (pre pair (pre (inWord fs) zeroSide)))) =
    some (d1 L (pre p (pre k (pre (outWord fs) zeroSide)))) := by
  have E := costs fs
  have U := unloadBank (pre left L) (pop (pre (outWord fs) zeroSide))
  rw [splitAtZero _ (outZero fs _ rfl)] at U
  rw [show 21+excess fs=4+(loadTime fs+(4+(unloadTime fs+(8+5)))) by omega,
    zrunAdd,entry,Option.bind_some,zrunAdd,loadWord,Option.bind_some,
    zrunAdd,turn,Option.bind_some,zeroPad,zrunAdd,unloadWord fs _ _ rfl,
    Option.bind_some,zrunAdd]
  change ((zrun 8 (a true (pre block (pre left L)) (pre (outWord fs) zeroSide))).bind (zrun 5)) = _
  rw [U,Option.bind_some,cap]

inductive Token
  | bank
  | packet

def packetCount : List Token → Nat
  | [] => 0
  | .bank :: ts => packetCount ts
  | .packet :: ts => packetCount ts+1

def factorTokens : List Factor → List Token
  | [] => []
  | .bank :: fs => .bank :: factorTokens fs
  | .packet j :: fs => .packet :: (List.replicate j .bank ++ .packet :: factorTokens fs)

theorem parseParity (w : List Token) :
    (packetCount w % 2=0 → ∃ fs, factorTokens fs=w) ∧
    (packetCount w % 2=1 → ∃ gap fs, List.replicate gap .bank ++ .packet :: factorTokens fs=w) := by
  induction w with
  | nil =>
    exact ⟨fun _=>⟨[],rfl⟩,fun h=>by contradiction⟩
  | cons c w ih =>
    cases c with
    | bank =>
      refine ⟨?_,?_⟩
      · intro H
        obtain ⟨fs,E⟩ := ih.1 H
        exact ⟨.bank::fs,by rw [factorTokens,E]⟩
      · intro H
        obtain ⟨j,fs,E⟩ := ih.2 H
        exact ⟨j+1,fs,by rw [List.replicate_succ,List.cons_append,E]⟩
    | packet =>
      refine ⟨?_,?_⟩
      · intro H
        have O : packetCount w % 2=1 := by simp only [packetCount] at H; omega
        obtain ⟨j,fs,E⟩ := ih.2 O
        exact ⟨.packet j::fs,by rw [factorTokens,E]⟩
      · intro H
        have E : packetCount w % 2=0 := by simp only [packetCount] at H; omega
        obtain ⟨fs,F⟩ := ih.1 E
        exact ⟨0,fs,by simp only [List.replicate_zero,List.nil_append,F]⟩

def tokenBits : List Token → List Bool
  | [] => []
  | .bank :: ts => block++tokenBits ts
  | .packet :: ts => k++tokenBits ts

private theorem replicateBits (j : Nat) (ts : List Token) :
    tokenBits (List.replicate j .bank++ts)=powWord block j++tokenBits ts := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,tokenBits,ih,←List.append_assoc,←powAppend block j]

theorem expansion (fs : List Factor) : tokenBits (factorTokens fs)=inWord fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | bank => rw [factorTokens,tokenBits,ih,inWord,input]
    | packet j =>
      rw [factorTokens,tokenBits,replicateBits,tokenBits,ih,inWord,input,List.append_assoc,List.append_assoc]

theorem haltEveryEvenWord (w : List Token) (E : packetCount w % 2=0) (L : Side) :
    ∃ fs, factorTokens fs=w ∧
      zrun (21+excess fs)
        (a false (pre left L) (pre p (pre pair (pre (tokenBits w) zeroSide)))) =
      some (d1 L (pre p (pre k (pre (outWord fs) zeroSide)))) := by
  obtain ⟨fs,F⟩ := (parseParity w).1 E
  refine ⟨fs,F,?_⟩
  rw [←F,expansion]
  exact halt fs L

def seam : List Bool := [true,false,true,true,false,true]

theorem singlePacketExit (L R : Side) :
    zrun 8 (a true (pre pair (pre tag (pre pair (pre pair L)))) (push false R)) =
      some (a true (pre block L) (pre seam (push false R))) := rfl

/-- After an odd number of packets, the leftmost K is unpaired. The
machine returns to A1 with a 101101 seam and leaves the older left tail
untouched, instead of taking the even-word D1 cap. -/
theorem oddBridge (j : Nat) (fs : List Factor) (L : Side) :
    zrun (22+42*j+excess fs)
      (a false L (pre p (pre pair (pre (powWord block j)
        (pre k (pre (inWord fs) zeroSide)))))) =
    some (a true (pre block L) (pre seam (pre (powWord block j) (pre (outWord fs) zeroSide)))) := by
  let R := pre (outWord fs) zeroSide
  have E := costs fs
  have Z : pre (powWord block j) R 0=false := by
    cases j with
    | zero => exact outZero fs _ rfl
    | succ j =>
      rw [←powAppend block j,preAppend]; rfl
  have U := singlePacketExit L (pop (pre (powWord block j) R))
  rw [splitAtZero _ Z] at U
  rw [show 22+42*j+excess fs=4+(6*j+(6+(loadTime fs+(4+(unloadTime fs+(36*j+8)))))) by omega,
    zrunAdd,entry,Option.bind_some,zrunAdd,loadBanks,Option.bind_some,zrunAdd,loadPacket,
    Option.bind_some,zrunAdd,loadWord,Option.bind_some,zrunAdd,turn,Option.bind_some,zeroPad,
    zrunAdd,unloadWord fs _ _ rfl,Option.bind_some,zrunAdd]
  change ((zrun (36*j) (a true (pre pair (pre tag (pre (powWord block j) (pre pair (pre pair L))))) R)).bind (zrun 8)) = _
  rw [unloadGaps j _ R (outZero fs _ rfl),Option.bind_some,U]

theorem bridgeEveryOddWord (w : List Token) (E : packetCount w % 2=1) (L : Side) :
    ∃ j fs, List.replicate j .bank ++ .packet :: factorTokens fs=w ∧
      zrun (22+42*j+excess fs)
        (a false L (pre p (pre pair (pre (tokenBits w) zeroSide)))) =
      some (a true (pre block L) (pre seam (pre (powWord block j) (pre (outWord fs) zeroSide)))) := by
  obtain ⟨j,fs,F⟩ := (parseParity w).2 E
  refine ⟨j,fs,F,?_⟩
  rw [←F,replicateBits,tokenBits,expansion,preAppend,preAppend]
  exact oddBridge j fs L

#print axioms bridgeEveryOddWord
#print axioms haltEveryEvenWord
#print axioms halt
#print axioms unloadGap
#print axioms unloadPair
end BB6.F368.EvenPackets
