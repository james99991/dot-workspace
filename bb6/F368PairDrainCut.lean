import Lean

namespace BB6.F368.PairDrain

inductive Tok | t0 | t1 | t2 deriving DecidableEq
inductive Mode | d | f1 | f | a | b deriving DecidableEq
inductive Exit | dNil | dT1 | fNil | br2 | ar | resumeA | resumeB deriving DecidableEq

/-- Until an A or B continuation, the drain does not read the
right stack. This transcribes that part of the upstream local
return proofs. Payloads and the tape bridge remain upstream. -/
def dispatch : Mode → List Tok → Sum Exit (Mode × List Tok × Nat)
  | .a, _ => .inl .resumeA
  | .b, _ => .inl .resumeB
  | .d, [] => .inl .dNil
  | .d, .t1 :: _ => .inl .dT1
  | .d, .t0 :: T => .inr (.f1,T,2)
  | .d, .t2 :: T => .inr (.a,.t0 :: .t1 :: T,7)
  | .f1, [] => .inl .br2
  | .f1, .t1 :: T => .inr (.a,.t0 :: .t0 :: T,15)
  | .f1, .t2 :: T => .inr (.f,T,15)
  | .f1, [.t0] => .inl .ar
  | .f1, .t0 :: .t0 :: T => .inr (.d,T,6)
  | .f1, .t0 :: .t1 :: T => .inr (.b,T,8)
  | .f1, .t0 :: .t2 :: T => .inr (.d,.t0 :: T,8)
  | .f, [] => .inl .fNil
  | .f, .t0 :: T => .inr (.f,T,12)
  | .f, .t1 :: T => .inr (.f1,T,12)
  | .f, .t2 :: T => .inr (.d,T,15)

def exitCost : Exit → Nat
  | .dNil | .dT1 => 3
  | .fNil => 13
  | .br2 => 12
  | .ar => 11
  | .resumeA | .resumeB => 0

inductive Resolves : Mode → List Tok → Exit → Nat → Prop
  | stop {m T E} : dispatch m T = .inl E → Resolves m T E (exitCost E)
  | more {m T m' T' c k E} :
      dispatch m T = .inr (m',T',c) → Resolves m' T' E k → Resolves m T E (c+k)

def zeros (n : Nat) : List Tok := List.replicate n .t0

private theorem zerosAdd (n m : Nat) : zeros (n+m) = zeros n ++ zeros m := by
  induction n with
  | zero => simp [zeros]
  | succ n ih =>
    have H (x : Nat) : zeros (x+1) = .t0 :: zeros x := by simp [zeros,List.replicate_succ]
    rw [show n+1+m=(n+m)+1 by omega,H,H,ih]
    rfl

theorem zerosTriples (q : Nat) {T E c} (h : Resolves .d T E c) :
    Resolves .d (zeros (3*q) ++ T) E (8*q+c) := by
  induction q with
  | zero => simpa [zeros] using h
  | succ q ih =>
    have H := Resolves.more (m:=.d) (T:=.t0 :: .t0 :: .t0 :: (zeros (3*q) ++ T))
      (m':=.f1) (T':=.t0 :: .t0 :: (zeros (3*q) ++ T)) (c:=2) rfl
      (Resolves.more (m:=.f1) (c:=6) rfl ih)
    rw [Nat.mul_succ 3 q, Nat.add_comm (3*q) 3] 
    have H1 : 8*(q+1)+c = 2+(6+(8*q+c)) := by omega
    rw [H1]
    rw [zerosAdd,show zeros 3=[.t0,.t0,.t0] by rfl]
    exact H

def pureExit (r : Nat) : Exit :=
  if r=0 then .dNil else if r=1 then .br2 else .ar
def pureClock (r : Nat) : Nat := if r=0 then 3 else if r=1 then 14 else 13

theorem pureZeros (n : Nat) :
    Resolves .d (zeros n) (pureExit (n%3)) (8*(n/3)+pureClock (n%3)) := by
  have P : Resolves .d (zeros (n%3)) (pureExit (n%3)) (pureClock (n%3)) := by
    have H : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
    rcases H with h|h|h
    · rw [h]; exact Resolves.stop rfl
    · rw [h]; exact Resolves.more (c:=2) rfl (Resolves.stop rfl)
    · rw [h]; exact Resolves.more (c:=2) rfl (Resolves.stop rfl)
  have he : n=3*(n/3)+n%3 := by omega
  have E : zeros n = zeros (3*(n/3)) ++ zeros (n%3) := by
    rw [← zerosAdd]
    exact congrArg zeros he
  rw [E]
  exact zerosTriples _ P

private theorem fZeros (m : Nat) : Resolves .f (zeros m) .fNil (12*m+13) := by
  induction m with
  | zero => exact Resolves.stop rfl
  | succ m ih =>
    have H := Resolves.more (m:=.f) (T:=.t0 :: zeros m) (c:=12) rfl ih
    rw [show 12*(m+1)+13=12+(12*m+13) by omega]
    simpa [zeros,List.replicate_succ] using H

/-- Re-express a single t2 marker as one of three exact branches:
residue zero resumes A, residue one halts through F, and residue two
becomes the unmarked case at m+1. -/
theorem oneMarker (n m : Nat) :
    let r := n%3
    let E := if r=0 then Exit.resumeA else if r=1 then Exit.fNil else pureExit ((m+1)%3)
    let c := if r=0 then 7 else if r=1 then 30+12*m else 10+8*((m+1)/3)+pureClock ((m+1)%3)
    Resolves .d (zeros n ++ .t2 :: zeros m) E (8*(n/3)+c) := by
  dsimp only
  have he : n=3*(n/3)+n%3 := by omega
  have E : zeros n ++ .t2 :: zeros m =
      zeros (3*(n/3)) ++ (zeros (n%3) ++ .t2 :: zeros m) := by
    rw [← List.append_assoc, ← zerosAdd]
    exact congrArg (fun x => zeros x ++ .t2 :: zeros m) he
  rw [E]
  apply zerosTriples
  have H : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases H with h|h|h
  · rw [h]
    exact Resolves.more (c:=7) rfl (Resolves.stop rfl)
  · rw [h]
    have H := Resolves.more (m:=.d) (T:=.t0 :: .t2 :: zeros m) (c:=2) rfl
      (Resolves.more (m:=.f1) (c:=15) rfl (fZeros m))
    have hc : 30+12*m=2+(15+(12*m+13)) := by omega
    simpa [zeros,hc] using H
  · rw [h]
    have P := pureZeros (m+1)
    have hT : zeros (m+1)=.t0 :: zeros m := by simp [zeros,List.replicate_succ]
    rw [hT] at P
    have H := Resolves.more (m:=.d) (T:=.t0 :: .t0 :: .t2 :: zeros m) (c:=2) rfl
      (Resolves.more (m:=.f1) (c:=8) rfl P)
    simp only [show (2:Nat)≠0 by decide, show (2:Nat)≠1 by decide, ite_false]
    rw [show 10+8*((m+1)/3)+pureClock ((m+1)%3)=2+(8+(8*((m+1)/3)+pureClock ((m+1)%3))) by omega]
    exact H

#print axioms pureZeros
#print axioms oneMarker
end BB6.F368.PairDrain
