import MixedUniformBudget
import TerminalSecondCut
namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def h452RawMargin (q e : Nat) : List Nat → Prop
  | [] => True
  | a::A => a%2=1 ∧ q+e≤a+3 ∧ h452RawMargin (4*q) e A

theorem h452RawMarginAppend (q e a : Nat) (A : List Nat)
    (H : h452RawMargin q e A) (O : a%2=1) (B : q*4^A.length+e≤a+3) :
    h452RawMargin q e (A++[a]) := by
  induction A generalizing q with
  | nil => exact ⟨O,by simpa using B,trivial⟩
  | cons h A ih =>
    obtain ⟨P,Q,T⟩ := H
    refine ⟨P,Q,ih (4*q) T ?_⟩
    simpa only [List.length_cons,Nat.pow_succ,show q*(4^A.length*4)=(4*q)*4^A.length by ac_rfl] using B

theorem h452MixedRawMarginFromAge (i e : Nat) (A : List Nat)
    (H : h452RawMargin (64*4^i) e A) :
    h452UniformDeposit (16*4^i) e
      (sweepOlderPrefix (44*4^i) (h452Normalize33Age i A)) := by
  induction A generalizing i with
  | nil => trivial
  | cons a A ih =>
    obtain ⟨O,V,T⟩ := H
    have B := h452Normalize33ReserveClosed i
    have E : (h452Normalize33Reserve i)%2=0 := by omega
    change (a-h452Normalize33Reserve i-44*4^i)%2=1 ∧
      16*4^i+e+1≤a-h452Normalize33Reserve i-44*4^i ∧
      h452UniformDeposit (4*(16*4^i)) e (sweepOlderPrefix (4*(44*4^i)) (h452Normalize33Age (i+1) A))
    refine ⟨by omega,by omega,?_⟩
    have A64 : 64*4^(i+1)=4*(64*4^i) := by rw [Nat.pow_succ]; ac_rfl
    have A16 : 16*4^(i+1)=4*(16*4^i) := by rw [Nat.pow_succ]; ac_rfl
    have A44 : 44*4^(i+1)=4*(44*4^i) := by rw [Nat.pow_succ]; ac_rfl
    rw [←A16,←A44]
    exact ih (i+1) (A64.symm ▸ T)

def h452Normalize33UniformPaid (e a b c d : Nat) : List Nat → Prop
  | [] => 64+e≤2*a+4
  | p::W => 256*4^W.length+e≤2*a+4 ∧
      h452Normalize33UniformPaid e (b-1) c (d-1) p W

theorem h452Normalize33RawMarginWrites (e a b c d : Nat) (W : List Nat)
    (H : h452Normalize33UniformPaid e a b c d W) :
    h452RawMargin 64 e (h452Normalize33Writes a b c d (W++[0])).reverse := by
  induction W generalizing a b c d with
  | nil =>
    change (2*a+1)%2=1 ∧ 64+e≤2*a+1+3 ∧ True
    exact ⟨by omega,by exact H,trivial⟩
  | cons p W ih =>
    obtain ⟨B,T⟩ := H
    rw [List.cons_append,h452Normalize33Writes,List.reverse_cons]
    apply h452RawMarginAppend _ _ _ _ (ih _ _ _ _ T) (by omega)
    have len (a b c d : Nat) (R : List Nat) : (h452Normalize33Writes a b c d R).length=R.length := by
      induction R generalizing a b c d with
      | nil => rfl
      | cons h R ih => simp only [h452Normalize33Writes,List.length_cons,ih]
    simp only [List.length_reverse,len,List.length_append,List.length_cons,List.length_nil,Nat.pow_succ]
    have V : (64:Nat)*(4^W.length*4)=256*4^W.length := by
      calc
        _ = (64*4)*4^W.length := by ac_rfl
        _ = _ := rfl
    rw [V]
    exact B

theorem h452MixedCutUniformFromRaw (b e a c d f : Nat) (W : List Nat)
    (H : h452Normalize33UniformPaid e a c d f W) (B : e≤2*b+2) :
    h452UniformDeposit 4 e
      ((2*b+7)::sweepOlderPrefix 44
        (h452Normalize33Age 0 (h452Normalize33Writes a c d f (W++[0])).reverse)) := by
  have K := h452MixedRawMarginFromAge 0 e _ (h452Normalize33RawMarginWrites e a c d f W H)
  exact ⟨by omega,by omega,K⟩

#print axioms h452MixedCutUniformFromRaw
end BB6.H452
