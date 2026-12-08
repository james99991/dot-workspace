import MixedRawMargin
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def h452UniformNeedA : Nat → Nat
  | 0 => 31
  | k+1 => 128*4^k-1

def h452UniformNeedB : Nat → Nat
  | 0 => 0
  | k+1 => 1+h452UniformNeedA k

def h452UniformNeedC : Nat → Nat
  | 0 => 0
  | k+1 => h452UniformNeedB k

def h452UniformNeedD : Nat → Nat
  | 0 => 0
  | k+1 => 1+h452UniformNeedC k

def h452UniformWordThreshold : List Nat → Prop
  | [] => True
  | h::W => h452UniformNeedD W.length≤h ∧ h452UniformWordThreshold W

theorem h452UniformNeedsPay (a b c d : Nat) (W : List Nat)
    (A : h452UniformNeedA W.length≤a) (B : h452UniformNeedB W.length≤b)
    (C : h452UniformNeedC W.length≤c) (D : h452UniformNeedD W.length≤d)
    (T : h452UniformWordThreshold W) : h452Normalize33UniformPaid 2 a b c d W := by
  induction W generalizing a b c d with
  | nil => change 31≤a at A; change 64+2≤2*a+4; omega
  | cons h W ih =>
    obtain ⟨H,T⟩ := T
    change 128*4^W.length-1≤a at A
    change 1+h452UniformNeedA W.length≤b at B
    change h452UniformNeedB W.length≤c at C
    change 1+h452UniformNeedC W.length≤d at D
    have N : 1≤(4:Nat)^W.length := Nat.one_le_pow _ _ (by decide)
    exact ⟨by omega,ih _ _ _ _ (by omega) C (by omega) H T⟩

theorem h452UniformWordThresholdOfIndex (W : List Nat)
    (H : ∀ (i : Nat) (I : i<W.length), h452UniformNeedD (W.length-1-i)≤W[i]) :
    h452UniformWordThreshold W := by
  induction W with
  | nil => trivial
  | cons w W ih =>
    refine ⟨?_,ih ?_⟩
    · have P := H 0 (by simp)
      change h452UniformNeedD W.length≤w at P
      exact P
    · intro i I
      have P := H (i+1) (by simp only [List.length_cons]; omega)
      have E : (w::W).length-1-(i+1)=W.length-1-i := by
        simp only [List.length_cons]
        omega
      simpa only [E,List.getElem_cons_succ] using P

theorem h452UniformNeedDBound (i : Nat) : h452UniformNeedD (i+2)≤8*4^i+1 := by
  cases i with
  | zero => decide
  | succ i =>
    cases i with
    | zero => decide
    | succ i =>
      change 1+(1+(128*4^i-1))≤8*4^(i+2)+1
      rw [Nat.pow_add,show (4:Nat)^2=16 by decide]
      have N : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
      omega

theorem h452UniformDepositAt (s e : Nat) (A : List Nat) (H : h452UniformDeposit s e A)
    (i : Nat) (I : i<A.length) : A[i]%2=1 ∧ s*4^i+e+1≤A[i] := by
  induction A generalizing s i with
  | nil => simp at I
  | cons a A ih =>
    obtain ⟨O,Y,T⟩ := H
    cases i with
    | zero => exact ⟨O,by simpa using Y⟩
    | succ i =>
      have B := ih (4*s) T i (by simp only [List.length_cons] at I; omega)
      rw [Nat.pow_succ]
      simpa only [List.getElem_cons_succ,show s*(4^i*4)=(4*s)*4^i by ac_rfl] using B

theorem h452UniformThresholdFromSurvivingTerminal (A : List Nat) (u : Nat)
    (B : h452UniformDeposit 16 2 A) (U : 3≤u) :
    h452UniformWordThreshold ((A.reverse.map (fun v => (v-1)/2))++[u-2,0]) := by
  apply h452UniformWordThresholdOfIndex
  intro i I
  have E : (A.reverse.map (fun v => (v-1)/2)).length=A.length := by simp
  by_cases L : i<A.length
  · have K : A.length-1-i<A.length := by omega
    rw [List.getElem_append_left (by simpa only [E] using L),List.getElem_map,List.getElem_reverse]
    have Q := h452UniformDepositAt 16 2 A B (A.length-1-i) K
    have H : ((A.reverse.map (fun v => (v-1)/2))++[u-2,0]).length-1-i=
        (A.length-1-i)+2 := by simp only [List.length_append,E,List.length_cons,List.length_nil]; omega
    rw [H]
    exact Nat.le_trans (h452UniformNeedDBound _) (by omega)
  · have P : i=A.length ∨ i=A.length+1 := by
      simp only [List.length_append,E,List.length_cons,List.length_nil] at I
      omega
    rcases P with rfl | rfl
    · rw [List.getElem_append_right (by rw [E]; exact Nat.le_refl _)]
      simp only [List.length_append,E,List.length_cons,List.length_nil,Nat.sub_self,List.getElem_cons_zero]
      have S : A.length+2-1-A.length=1 := by omega
      rw [S,h452UniformNeedD]
      change 1≤u-2
      omega
    · rw [List.getElem_append_right (by rw [E]; omega)]
      simp only [List.length_append,E,List.length_cons,List.length_nil,Nat.add_sub_cancel_left,
        List.getElem_cons_succ,List.getElem_cons_zero]
      have S : A.length+2-1-(A.length+1)=0 := by omega
      rw [S,h452UniformNeedD]
      exact Nat.le_refl _

#print axioms h452UniformNeedsPay
#print axioms h452UniformThresholdFromSurvivingTerminal
end BB6.H452
