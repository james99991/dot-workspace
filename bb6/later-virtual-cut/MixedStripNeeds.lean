import MixedUniformNeeds
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def h452StripNeedA : Nat → Nat
  | 0 => 16777246
  | k+1 => 128*4^k+16777214

def h452StripNeedB : Nat → Nat
  | 0 => 0
  | k+1 => 1+h452StripNeedA k

def h452StripNeedC : Nat → Nat
  | 0 => 0
  | k+1 => h452StripNeedB k

def h452StripNeedD : Nat → Nat
  | 0 => 0
  | k+1 => 1+h452StripNeedC k

def h452StripWordThreshold : List Nat → Prop
  | [] => True
  | h::W => h452StripNeedD W.length≤h ∧ h452StripWordThreshold W

theorem h452StripNeedsPay (a b c d : Nat) (W : List Nat)
    (A : h452StripNeedA W.length≤a) (B : h452StripNeedB W.length≤b)
    (C : h452StripNeedC W.length≤c) (D : h452StripNeedD W.length≤d)
    (T : h452StripWordThreshold W) : h452Normalize33UniformPaid 33554432 a b c d W := by
  induction W generalizing a b c d with
  | nil => change 16777246≤a at A; change 64+33554432≤2*a+4; omega
  | cons h W ih =>
    obtain ⟨H,T⟩ := T
    change 128*4^W.length+16777214≤a at A
    change 1+h452StripNeedA W.length≤b at B
    change h452StripNeedB W.length≤c at C
    change 1+h452StripNeedC W.length≤d at D
    have N : 1≤(4:Nat)^W.length := Nat.one_le_pow _ _ (by decide)
    exact ⟨by omega,ih _ _ _ _ (by omega) C (by omega) H T⟩

theorem h452StripWordThresholdOfIndex (W : List Nat)
    (H : ∀ (i : Nat) (I : i<W.length), h452StripNeedD (W.length-1-i)≤W[i]) :
    h452StripWordThreshold W := by
  induction W with
  | nil => trivial
  | cons w W ih =>
    refine ⟨?_,ih ?_⟩
    · have P := H 0 (by simp)
      change h452StripNeedD W.length≤w at P
      exact P
    · intro i I
      have P := H (i+1) (by simp only [List.length_cons]; omega)
      have E : (w::W).length-1-(i+1)=W.length-1-i := by
        simp only [List.length_cons]
        omega
      simpa only [E,List.getElem_cons_succ] using P

theorem h452StripNeedDBound (i : Nat) : h452StripNeedD (i+2)≤8*4^i+16777216 := by
  cases i with
  | zero => decide
  | succ i =>
    cases i with
    | zero => decide
    | succ i =>
      change 1+(1+(128*4^i+16777214))≤8*4^(i+2)+16777216
      rw [Nat.pow_add,show (4:Nat)^2=16 by decide]
      have N : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
      omega

theorem h452StripThresholdFromSurvivingTerminal (A : List Nat) (u : Nat)
    (B : h452UniformDeposit 16 33554432 A) (U : 3≤u) :
    h452StripWordThreshold ((A.reverse.map (fun v => (v-1)/2))++[u-2,0]) := by
  apply h452StripWordThresholdOfIndex
  intro i I
  have E : (A.reverse.map (fun v => (v-1)/2)).length=A.length := by simp
  by_cases L : i<A.length
  · have K : A.length-1-i<A.length := by omega
    rw [List.getElem_append_left (by simpa only [E] using L),List.getElem_map,List.getElem_reverse]
    have Q := h452UniformDepositAt 16 33554432 A B (A.length-1-i) K
    have H : ((A.reverse.map (fun v => (v-1)/2))++[u-2,0]).length-1-i=
        (A.length-1-i)+2 := by simp only [List.length_append,E,List.length_cons,List.length_nil]; omega
    rw [H]
    exact Nat.le_trans (h452StripNeedDBound _) (by omega)
  · have P : i=A.length ∨ i=A.length+1 := by
      simp only [List.length_append,E,List.length_cons,List.length_nil] at I
      omega
    rcases P with rfl | rfl
    · rw [List.getElem_append_right (by rw [E]; exact Nat.le_refl _)]
      simp only [List.length_append,E,List.length_cons,List.length_nil,Nat.sub_self,List.getElem_cons_zero]
      have S : A.length+2-1-A.length=1 := by omega
      rw [S,h452StripNeedD]
      change 1≤u-2
      omega
    · rw [List.getElem_append_right (by rw [E]; omega)]
      simp only [List.length_append,E,List.length_cons,List.length_nil,Nat.add_sub_cancel_left,
        List.getElem_cons_succ,List.getElem_cons_zero]
      have S : A.length+2-1-(A.length+1)=0 := by omega
      rw [S,h452StripNeedD]
      exact Nat.le_refl _

#print axioms h452StripNeedsPay
#print axioms h452StripThresholdFromSurvivingTerminal
end BB6.H452
