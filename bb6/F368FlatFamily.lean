import F368FlatWord

namespace BB6.F368.FlatFamily
open BB6.F368.TwoSweep
open BB6.F368.ThinGate
open BB6.F368.FlatWord
open BB6.F368.WideGate (pairDigits pairPreAppend)
open BB6.F368.TailPhase (alternatingAdd pairDigitsLast)
open BB6.F368.HomogeneousSeam (exactRight)

def data (a : Nat) : List Bool := List.replicate (a+1) false++[true,false]

def source (a : Nat) (b : Bool) (R : Side) : Side :=
  pre (rightWords (data a++[b])) (push false R)

private theorem pairOnes (n : Nat) (L : Side) :
    pairPre (List.replicate n true) L=alternating n L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change pre [false,true] (pairPre (List.replicate n true) L)=_
    rw [ih]
    rfl

theorem wordAlternating (n : Nat) (U : Side) :
    pre (word (n+1)) U=push false (alternating n (pre [false,false,true] U)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have H := congrArg pop ih
    change pre (false::body n) U=alternating n (pre [false,false,true] U) at H
    change push false (pre [false,true] (pre (false::body n) U))=_
    rw [H]
    rfl

private theorem bank (a : Nat) (x b : Bool) :
    pairDigits x (data a++[b])=[true,false]++List.replicate (a+1) true++[!x] := by
  rw [pairDigitsLast]
  simp [data,List.reverse_append,List.map_replicate]

theorem sourceBoot (k : Nat) (x b : Bool) (L R : Side) :
    zrun (2*(k+4)+(if b then 2 else 4)+3) (a x L (source k b R)) =
       some (d0 (push false (alternating (k+1) (pre [false,!x] L))) (P (push false R))) := by
  have H := exactRight x b (data k) L R
  have sz : (data k).length+1=k+4 := by simp [data]
  rw [sz,bank,List.append_assoc,pairPreAppend,pairPreAppend,pairOnes] at H
  rw [zrunAdd,source,H,Option.bind_some]
  rfl

theorem sourceHeadZero (k ell : Nat) (b : Bool) (U R : Side) :
    zrun (2*(k+4)+(if b then 2 else 4)+3+(12*(k+3+ell)+10))
      (a false (alternating ell (pre [false,false,true] U)) (source k b R)) =
    some (a false U (P (alternating (k+3+ell+1) (push false R)))) := by
  rw [zrunAdd,sourceBoot,Option.bind_some]
  have E : push false (alternating (k+1) (pre [false,!false]
      (alternating ell (pre [false,false,true] U))))=pre (word (k+3+ell)) U := by
    rw [show k+3+ell=(k+2+ell)+1 by omega,wordAlternating]
    change push false (alternating (k+1) (alternating 1 (alternating ell (pre [false,false,true] U))))=_
    rw [←alternatingAdd,←alternatingAdd]
  rw [E,flatWordConverse]

theorem sourceHeadOne (k : Nat) (b : Bool) (U R : Side) :
    zrun (2*(k+4)+(if b then 2 else 4)+3+(12*(k+2)+10))
      (a true (push true U) (source k b R)) =
    some (a false U (P (alternating (k+2+1) (push false R)))) := by
  rw [zrunAdd,sourceBoot,Option.bind_some]
  have E : push false (alternating (k+1) (pre [false,!true] (push true U)))=pre (word (k+2)) U := by
    rw [show k+2=(k+1)+1 by omega,wordAlternating]
    rfl
  rw [E,flatWordConverse]

#print axioms sourceBoot
#print axioms sourceHeadZero
#print axioms sourceHeadOne
end BB6.F368.FlatFamily
