import F368HomogeneousSeam

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace BB6.F368.DigitGrammar
open BB6.F368.TwoSweep
open BB6.F368.ThinGate (P Q thin Scan pairPre pairStep)
open BB6.F368.TailPhase (hTag hDigits one shift safe alternatingAdd)
open BB6.F368.WideGate (pairPreAppend)

def k (R : Side) := Q (P R)
def thinA (R : Side) := pre [true,false,true,true,false,true] R

theorem pairOnes (n : Nat) (L : Side) :
    pairPre (List.replicate n true) L=alternating n L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pre [false,true] (pairPre (List.replicate n true) L) = _
    rw [ih]
    rfl

theorem enter101 (L R : Side) :
    zrun 6 (d0 (pre [false,true,false,false,false,true] L) R) =
      some (a true L (thinA R)) := rfl

theorem thinAOnes (n : Nat) (L R : Side) :
    zrun (12*n) (a true (alternating n L) (thinA R)) =
       some (a true L (thinA (alternating n R))) := by
  have H := alternatingReturns n L (push true R)
  have E := alternatingAdd n 1 R
  have F := alternatingAdd 1 n R
  rw [Nat.add_comm n 1, F] at E
  symm at E
  change alternating n (pre [false,true] R)=pre [false,true] (alternating n R) at E
  change zrun (12*n) (a true (alternating n L) (thinA R)) =
    some (a true L (pre [true,false,true,true] (alternating n (pre [false,true] R)))) at H
  rwa [E] at H

theorem thinAZero (L R : Side) :
    zrun 12 (a true (pre [false,false] L) (thinA R)) =
      some (a false L (thinA (pre [false,true] R))) := rfl

theorem thinAFirstOne (L R : Side) :
    zrun 14 (a false (pre [false,true] L) (thinA R)) =
      some (d0 L (k (alternating 1 R))) := rfl

def prefix101 (n : Nat) : List Bool := [true,false,true]++List.replicate n true
def mixedDigits (n : Nat) := prefix101 n ++ [false,true]

theorem terminal101 (n : Nat) (L R : Side) :
    zrun (6+12*n) (d0 (pairPre (prefix101 n) L) R) =
      some (a true L (thinA (alternating n R))) := by
  rw [prefix101,pairPreAppend,pairOnes,zrunAdd]
  change (zrun 6 (d0 (pre [false,true,false,false,false,true] (alternating n L)) R)).bind _=_
  rw [enter101,Option.bind_some,thinAOnes]

theorem mixedBlock (n : Nat) (L R : Side) :
    zrun (32+12*n) (d0 (pairPre (mixedDigits n) L) R) =
      some (d0 L (k (alternating (n+2) R))) := by
  rw [show 32+12*n = ((6+12*n)+12)+14 by omega,zrunAdd,zrunAdd,mixedDigits,pairPreAppend,
    terminal101,Option.bind_some]
  change (zrun 12 (a true (pre [false,false] (pre [false,true] L)) (thinA (alternating n R)))).bind _=_
  rw [thinAZero,Option.bind_some,thinAFirstOne]
  rfl

theorem closing11 (L R : Side) :
    zrun 13 (d0 (pre [false,true,false,true,true] L) (push false R)) =
      some (a false L (pre [true,false,true,false,true,false] R)) := rfl

theorem failure1 (L R : Side) :
    zrun 3 (d0 (pre [false,true,true] L) R) =
      some (d1 L (P R)) := rfl

theorem early01 (L R : Side) :
    zrun 3 (d0 (pairPre [false,true] L) R) =
      some (a false (push true L) (P R)) := rfl

theorem thinOldOne (L R : Side) :
    zrun 9 (a true (push true L) (thin R)) =
      some (d0 (pre [false,true] L) (pre [true,false,true,false] R)) := rfl

theorem thinShortOld (R : Side) :
    zrun 20 (a true (pre [true,false,true,false,true] zeroSide) (thin R)) =
      some (a false zeroSide (pre [true,false,true,false,true,true,true,false,true,true,false,true,false] R)) := rfl

theorem thinLongOld (L R : Side) :
    zrun 28 (a true (pre [true,false,true,false,true,false,true,false,true,false,true,false,false,false] L) (thin R)) =
      some (a false L (pre [true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false] R)) := rfl

theorem dShortOld (R : Side) :
    zrun 30 (d0 (pre [true,false,true,false,true] zeroSide) (push false R)) =
      some (a false zeroSide (pre [true,false,true,false,true,true,true,false,true,false,true,false,true,true,false] R)) := rfl

inductive Block where
  | triple (b : Bool)
  | mixed (n : Nat)

def digits : Block → List Bool
  | .triple b => [true,true,b]
  | .mixed n => mixedDigits n

def bill : Block → Nat
  | .triple b => if b then 8 else 10
  | .mixed n => 32+12*n

def stamp : Block → Side → Side
  | .triple _ => k
  | .mixed n => fun R => k (alternating (n+2) R)

theorem blockExact (B : Block) (L R : Side) :
    zrun (bill B) (d0 (pairPre (digits B) L) R) = some (d0 L (stamp B R)) := by
  cases B with
  | triple b => exact threePairs b L R
  | mixed n => exact mixedBlock n L R

def word (blocks : List Block) : List Bool := blocks.flatMap digits
def clock (blocks : List Block) : Nat := (blocks.map bill).sum
def output (blocks : List Block) (R : Side) : Side := blocks.foldl (fun R t => stamp t R) R

theorem grammarExact (blocks : List Block) (L R : Side) :
    zrun (clock blocks) (d0 (pairPre (word blocks) L) R) = some (d0 L (output blocks R)) := by
  induction blocks generalizing R with
  | nil => rfl
  | cons h hs ih =>
    change zrun (bill h + clock hs) (d0 (pairPre (digits h++word hs) L) R) = _
    rw [pairPreAppend,zrunAdd,blockExact,Option.bind_some,ih]
    rfl

/-- All complete grammar stamps start with the delimiter zero. -/
theorem stampDelim (b : Block) (R : Side) :
    ∃ T, stamp b R = push false T := by cases b <;> exact ⟨_,rfl⟩

theorem outputDelim (blocks : List Block) (R : Side) (h : ∃ T, R=push false T) :
    ∃ T, output blocks R=push false T := by
  induction blocks generalizing R with
  | nil => exact h
  | cons b bs ih => exact ih (stamp b R) (stampDelim b R)

theorem grammarClose (blocks : List Block) (L R : Side) (h : ∃ T, R=push false T) :
    zrun (clock blocks+13) (d0 (pairPre (word blocks++[true,true]) (push true L)) R) =
      some (a false L (pre [true,false,true,false,true] (output blocks R))) := by
  rw [zrunAdd,pairPreAppend,grammarExact,Option.bind_some]
  obtain ⟨T,E⟩ := outputDelim blocks R h
  rw [E]
  exact closing11 L T

theorem grammarLone (blocks : List Block) (L R : Side) :
    zrun (clock blocks+3) (d0 (pairPre (word blocks++[true]) (push true L)) R) =
      some (d1 L (P (output blocks R))) := by
  rw [zrunAdd,pairPreAppend,grammarExact,Option.bind_some]
  rfl

theorem grammarEarly (blocks : List Block) (L R : Side) :
    zrun (clock blocks+3) (d0 (pairPre (word blocks++[false,true]) L) R) =
      some (a false (push true L) (P (output blocks R))) := by
  rw [zrunAdd,pairPreAppend,grammarExact,Option.bind_some]
  rfl

/-- Propagate the next wide entrance's tag, including the two A tokens
(one in the return prefix and one in the first stamped QP). -/
def tokenStamp : Block → List Bool
  | .triple _ => [false,true]
  | .mixed n => [false,true]++List.replicate (n+2) false

def applyTag : Block → Scan → Scan
  | .triple _ => shift 1
  | .mixed n => fun s => shift 1 (one (n+2) s)

theorem stampObserver (b : Block) (w : List Bool) :
    hTag (tokenStamp b++w)=applyTag b (hTag w) := by
  cases b with
  | triple b =>
    unfold tokenStamp applyTag hTag
    rw [BB6.F368.TailPhase.hAppend,List.foldl_append]
    rfl
  | mixed n =>
    unfold tokenStamp applyTag
    rw [List.append_assoc]
    unfold hTag
    rw [BB6.F368.TailPhase.hAppend,List.foldl_append]
    change [true,false,true].foldl pairStep
        (hTag (List.replicate (n+2) false++w)) = _
    rw [BB6.F368.TailPhase.prependA]
    rfl

def stampWord (blocks : List Block) (w : List Bool) : List Bool :=
  blocks.foldl (fun w b => tokenStamp b++w) w

theorem stampBits (b : Block) (w : List Bool) (R : Side) :
    stamp b (pre (BB6.F368.RightLanguage.blockBits w) R) =
      pre (BB6.F368.RightLanguage.blockBits (tokenStamp b++w)) R := by
  have E (u v : List Bool) : BB6.F368.RightLanguage.blockBits (u++v) =
      BB6.F368.RightLanguage.blockBits u ++ BB6.F368.RightLanguage.blockBits v :=
    List.flatMap_append
  rw [E,preAppend]
  cases b with
  | triple _ => rfl
  | mixed n =>
    change k (alternating (n+2) (pre (BB6.F368.RightLanguage.blockBits w) R)) =
       pre (BB6.F368.RightLanguage.blockBits ([false,true]++List.replicate (n+2) false))
         (pre (BB6.F368.RightLanguage.blockBits w) R)
    rw [E,preAppend]
    have H := BB6.F368.TailPhase.AsBits (n+2) [] (pre (BB6.F368.RightLanguage.blockBits w) R)
    rw [List.append_nil] at H
    change pre (BB6.F368.RightLanguage.blockBits (List.replicate (n+2) false))
      (pre (BB6.F368.RightLanguage.blockBits w) R) = _ at H
    rw [H]
    rfl

theorem outputBits (blocks : List Block) (w : List Bool) (R : Side) :
    output blocks (pre (BB6.F368.RightLanguage.blockBits w) R) =
      pre (BB6.F368.RightLanguage.blockBits (stampWord blocks w)) R := by
  induction blocks generalizing w with
  | nil => rfl
  | cons b blocks ih =>
    change output blocks (stamp b (pre (BB6.F368.RightLanguage.blockBits w) R)) =
      pre (BB6.F368.RightLanguage.blockBits (stampWord blocks (tokenStamp b++w))) R
    rw [stampBits,ih]

theorem grammarObserver (blocks : List Block) (w : List Bool) :
    hTag (false::stampWord blocks w) =
      one 1 (blocks.foldl (fun s b => applyTag b s) (hTag w)) := by
  have E : hTag (stampWord blocks w) = blocks.foldl (fun s b => applyTag b s) (hTag w) := by
    induction blocks generalizing w with
    | nil => rfl
    | cons b blocks ih =>
      change hTag (stampWord blocks (tokenStamp b++w)) =
        blocks.foldl (fun s b => applyTag b s) (applyTag b (hTag w))
      rw [ih,stampObserver]
  have F := BB6.F368.TailPhase.prependA 1 (stampWord blocks w)
  change hTag (false::stampWord blocks w) = _ at F
  rw [F,E]

open BB6.F368.RightLanguage (blockBits blockData noPAdaptor)
open BB6.F368.WideGate (pairDigits)
open BB6.F368.HomogeneousSeam (exactRight)

theorem dataAs (n : Nat) :
    blockData (List.replicate n false) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false::blockData (List.replicate n false) = false::List.replicate n false
    rw [ih]

theorem depositZeroes (n : Nat) :
    pairDigits false (List.replicate n false ++ [false]) = List.replicate (n+1) true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pairDigits false (List.replicate n false ++ [false]) ++ [true] = _
    rw [ih]
    exact List.replicate_succ'.symm

theorem tripleWords (n : Nat) :
    word (List.replicate n (.triple true)) = List.replicate (3*n) true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [true,true,true]++word (List.replicate n (.triple true))=_
    rw [ih,show 3*(n+1)=3*n+3 by omega]
    rfl

theorem tripleClocks (n : Nat) : clock (List.replicate n (.triple true))=8*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 8+clock (List.replicate n (.triple true))=_
    rw [ih]; omega

private theorem delimiterZero : push false zeroSide=zeroSide := by
  funext n; cases n <;> rfl

/-- An infinite family of genuinely halting prepared tapes with one
left leader, right-language tokens, and arbitrarily large pair banks.
The first halt is at F368's undefined D1, not from the blank seed. -/
theorem preparedLoneFamily (j : Nat) (L : Side) :
    zrun (14*j+23)
       (a false (push true L) (P (alternating (3*j+2) zeroSide))) =
       some (d1 L (P (output (List.replicate (j+1) (.triple true)) zeroSide))) := by
  let n := 3*j+2
  have E := BB6.F368.TailPhase.AsBits n [] zeroSide
  rw [List.append_nil] at E
  change pre (blockBits (List.replicate n false)) zeroSide=alternating n zeroSide at E
  rw [show 3*j+2=n by rfl,←E,noPAdaptor,dataAs]
  have H := exactRight false false (false::List.replicate n false) (push true L) zeroSide
  simp only [delimiterZero,List.cons_append] at H
  have Dh : pairDigits false (false::(List.replicate n false++[false])) =
      List.replicate (n+2) true := by
    change pairDigits false (List.replicate (n+1) false++[false])=_
    exact depositZeroes (n+1)
  have C := grammarLone (List.replicate (j+1) (.triple true)) L zeroSide
  rw [tripleWords,tripleClocks,←List.replicate_succ'] at C
  have T : 3*(j+1)+1=n+2 := by unfold n; omega
  rw [T] at C
  have W : 14*j+23 =
    (2*((false::List.replicate n false).length+1)+(if false then 2 else 4))+(8*(j+1)+3) := by
    simp [n]; omega
  rw [W,zrunAdd,H,Option.bind_some,Dh,C]

/-- The grammar partition needs only two weaker consequences of the
right-language gap bound: no 00 and no final zero digit. -/
def Clean (ds : List Bool) : Prop :=
  (∀ a b, ds ≠ a++[false,false]++b) ∧ ∀ a, ds ≠ a++[false]

theorem cleanSuffix {xs ys : List Bool} (h : Clean (xs++ys)) : Clean ys := by
  constructor
  · intro l r e
    exact h.1 (xs++l) r (by rw [e]; simp [List.append_assoc])
  · intro l e
    exact h.2 (xs++l) (by rw [e]; simp [List.append_assoc])

theorem afterZero {ds : List Bool} (h : Clean (false::ds)) :
    ∃ r, ds=true::r := by
  cases ds with
  | nil => exact False.elim (h.2 [] rfl)
  | cons b r =>
    cases b
    · exact False.elim (h.1 [] r rfl)
    · exact ⟨r,rfl⟩

theorem initialOnes (w : List Bool) :
    (∃ n, w=List.replicate n true) ∨ ∃ n r, w=List.replicate n true ++ (false::r) := by
  induction w with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons x w ih =>
    cases x with
    | false => exact Or.inr ⟨0,w,rfl⟩
    | true =>
      rcases ih with ⟨n,h⟩|⟨n,r,h⟩
      · exact Or.inl ⟨n+1, congrArg (List.cons true) h⟩
      · exact Or.inr ⟨n+1,r,congrArg (List.cons true) h⟩

inductive End : List Bool → Prop where
  | empty : End []
  | lone : End [true]
  | double : End [true,true]
  | early (r : List Bool) : End (false::true::r)
  | thin (n : Nat) : End (prefix101 n)

theorem oneParse (w : List Bool) (hc : Clean w) :
    End w ∨ ∃ b r, w=digits b++r := by
  cases w with
  | nil => exact Or.inl .empty
  | cons a t =>
    cases a with
    | false =>
      obtain ⟨r,rfl⟩ := afterZero hc
      exact Or.inl (.early r)
    | true =>
      cases t with
      | nil => exact Or.inl .lone
      | cons b t =>
        cases b with
        | true =>
          cases t with
          | nil => exact Or.inl .double
          | cons c r => exact Or.inr ⟨.triple c,r,rfl⟩
        | false =>
          have hs : Clean (false::t) := cleanSuffix (xs:=[true]) hc
          obtain ⟨r,rfl⟩ := afterZero hs
          rcases initialOnes r with ⟨n,h⟩|⟨n,v,h⟩
          · rw [h]; exact Or.inl (.thin n)
          · rw [h] at hc ⊢
            have cs : Clean (false::v) :=
              cleanSuffix (xs:=prefix101 n) hc
            obtain ⟨z,rfl⟩ := afterZero cs
            exact Or.inr ⟨.mixed n,z,by simp [digits,mixedDigits,prefix101,List.append_assoc]⟩

theorem digitsPositive (b : Block) : 0 < (digits b).length := by
  cases b <;> simp [digits,mixedDigits,prefix101]

/-- Every bank without 00 or a final 0 admits a complete weighted parse
up to one of the five explicit cuts, irrespective of its length. -/
theorem parseComplete (w : List Bool) (h : Clean w) :
    ∃ bs rest, w=word bs++rest ∧ End rest := by
  rcases oneParse w h with e|⟨b,r,e⟩
  · exact ⟨[],w,rfl,e⟩
  · have lt : r.length < w.length := by
      rw [e,List.length_append]
      have := digitsPositive b
      omega
    obtain ⟨bs,t,H,E⟩ := parseComplete r (cleanSuffix (by rwa [←e]))
    refine ⟨b::bs,t,?_,E⟩
    change w= (digits b++word bs)++t
    rw [e,H,List.append_assoc]
termination_by w.length

def preparedEarlyRight : Side := pre [true,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,false,true] zeroSide

theorem preparedEarlyRightLang : BB6.F368.RightLanguage.Lang preparedEarlyRight := by
  refine ⟨_,rfl,?_⟩
  first | exact Or.inl rfl | exact Or.inr rfl

theorem preparedEarlyBirth :
    zrun 27 (a false zeroSide preparedEarlyRight) =
      some (a false (pre [true,false,true,false,true] zeroSide) (pre [true,false,true,false,true,true,true,false,true,false,true,false,true] zeroSide)) := rfl

theorem preparedEarlyPersists :
    ∃ c, zrun 56 (a false zeroSide preparedEarlyRight)=some c ∧
      c.q=.a ∧ c.bit=false ∧ c.l 4=true ∧ c.l 5=true ∧ c.r 4=true := by
  -- The adjacent left bits are not trimmed or inferred from the model.
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms preparedEarlyRightLang
#print axioms preparedEarlyBirth
#print axioms preparedEarlyPersists
#print axioms parseComplete
#print axioms preparedLoneFamily
#print axioms outputBits
#print axioms mixedBlock
#print axioms grammarClose
#print axioms grammarLone
#print axioms grammarEarly
#print axioms grammarObserver
#print axioms thinShortOld
#print axioms thinLongOld
#print axioms dShortOld
end BB6.F368.DigitGrammar
