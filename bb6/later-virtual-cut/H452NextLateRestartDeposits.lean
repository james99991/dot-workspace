import H452NextLateThirdFrame
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- After a reversal, the initial four controls and the remaining tape
are one chronological source list. Every new stored width is twice its
source coordinate minus one; the last two source entries are anchors. -/
theorem h452LateRestartWrites (b c d e z : Nat) (S : List Nat) :
    h452Normalize33Writes (b-1) c d (e+1) (S.map (fun v => v+1)++[z,0]) =
      ((b::c::d::e::S).take (S.length+2)).map (fun v => 2*(v-1)+1) := by
  induction S generalizing b c d e with
  | nil => rfl
  | cons h S ih =>
    simp only [List.map_cons,List.cons_append,h452Normalize33Writes,Nat.add_sub_cancel,
      ih,List.length_cons,show ∀ x : Nat, x+1+2=x+2+1 by omega,List.take_succ_cons]

/-- Supply left-side execution guards directly from the chronological
deposit budget. Only the two unused anchors need positivity. -/
theorem h452LateRestartLeft (b c d e z : Nat) (S : List Nat)
    (Z : 1≤z) (Pos : ∀ a ∈ b::c::d::e::S, 1≤a)
    (Q : ∀ i : Nat, i<S.length+2 →
      max 12 (h452Normalize33Reserve (S.length+1-i))≤
        2*(((b::c::d::e::S)[i]?.getD 0)-1)) :
    h452Normalize33LeftPaid (b-1) c d (e+1) (S.map (fun v => v+1)++[z,0]) := by
  induction S generalizing b c d e with
  | nil =>
    have H0 := Q 0 (by decide)
    have H1 := Q 1 (by decide)
    simp only [List.length_nil,Nat.zero_add,Nat.sub_zero,Nat.reduceSub,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] at H0 H1
    have A0 := Nat.le_trans (Nat.le_max_left 12 _) H0
    have A1 := Nat.le_trans (Nat.le_max_left 12 _) H1
    have C := Pos c (by simp)
    have D := Pos d (by simp)
    change 6≤b-1 ∧ 1≤c ∧ 1≤e+1 ∧ h452Normalize33Reserve 1≤2*(b-1) ∧
      6≤c-1 ∧ 1≤d ∧ 1≤z ∧ h452Normalize33Reserve 0≤2*(c-1) ∧ True
    refine ⟨by omega,C,by omega,?_,by omega,D,Z,?_,trivial⟩
    · exact Nat.le_trans (Nat.le_max_right 12 _) H0
    · exact Nat.le_trans (Nat.le_max_right 12 _) H1
    -- The unused z is the final left anchor and must be positive.
  | cons h S ih =>
    have H0 := Q 0 (by simp)
    have CQ := Pos c (by simp)
    change 6≤b-1 ∧ 1≤c ∧ 1≤e+1 ∧
      h452Normalize33Reserve ((S.map (fun v => v+1)++[z,0]).length)≤2*(b-1) ∧
      h452Normalize33LeftPaid (c-1) d ((e+1)-1) (h+1) (S.map (fun v => v+1)++[z,0])
    simp only [Nat.add_sub_cancel]
    simp only [List.length_append,List.length_map,List.length_cons,List.length_nil] at H0 ⊢
    have E : S.length+1+1-0=S.length+2 := by omega
    simp only [E,List.getElem?_cons_zero,Option.getD_some] at H0
    rw [show S.length+(0+1+1)=S.length+2 by omega]
    refine ⟨by omega,CQ,by omega,by omega,?_⟩
    apply ih
    · intro a M; exact Pos a (List.mem_cons_of_mem _ M)
    · intro i I
      have T := Q (i+1) (by simp only [List.length_cons]; omega)
      simpa only [List.length_cons,List.getElem?_cons_succ,
        show S.length+1+1-(i+1)=S.length+1-i by omega] using T

/-- The extra right width inserted by the first restart is the exact
payer for the next right head. No measurements of the other widths
enter this calculation. -/
theorem h452LateSecondBankRight (k a : Nat) (A : 7≤a) (H : 512*4^k+2≤2*a+4) :
    let R := [2*(a-7)+13,17]
    let F := 256*4^k-4
    let m := (1024*4^k+1-3)/2
    ClockBudget (258*4^k-4) R ∧
    clockSweep F R=[2*a+3-256*4^k,1024*4^k+1] ∧
    256*4^k+1≤2*a+3-256*4^k ∧
    7≤m ∧ 2*(m-7)+13=256*4^(k+1)-3 := by
  dsimp only
  have P : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
  refine ⟨h452LateRestartRightMinimal a k A (by omega),?_,by omega,by omega,?_⟩
  · simp only [clockSweep,List.cons.injEq,and_true]
    constructor <;> omega
  · rw [Nat.pow_succ]
    omega

/-- Express both tape guards and reverse-vector funding in terms of
the same readout. The factor can be 258 for round two or 256 for
the sharp W2 round. -/
theorem h452LateRestartFunds (b c d e z m : Nat) (S : List Nat)
    (M : 256≤m) (Z : 1≤z)
    (Pos : ∀ a ∈ b::c::d::e::S, 1≤a)
    (Widths : ∀ i : Nat, i<S.length+2 →
      m*4^(S.length+1-i)-4≤2*(((b::c::d::e::S)[i]?.getD 0)-1)) :
    let W := S.map (fun v => v+1)++[z,0]
    let D := (h452Normalize33Writes (b-1) c d (e+1) W).reverse
    h452Normalize33LeftPaid (b-1) c d (e+1) W ∧
    ∀ (i : Nat) (I : i<D.length), D[i]%2=1 ∧ m*4^i-3≤D[i] := by
  intro W D
  refine ⟨h452LateRestartLeft b c d e z S Z Pos ?_,?_⟩
  · intro i I
    have H := Widths i I
    have K := h452Normalize33ReserveClosed (S.length+1-i)
    have G := Nat.mul_le_mul_right ((4:Nat)^(S.length+1-i)) M
    have F : 1≤(4:Nat)^(S.length+1-i) := Nat.one_le_pow _ _ (by decide)
    exact Nat.max_le.mpr ⟨by omega,by omega⟩
  · intro i I
    let V := b::c::d::e::S
    let n := S.length+2
    have L : (V.take n).length=n := by simp [V,n]; omega
    have E : D=((V.take n).map (fun v => 2*(v-1)+1)).reverse := by
      rw [show D=(h452Normalize33Writes (b-1) c d (e+1) (S.map (fun v => v+1)++[z,0])).reverse by rfl,
        h452LateRestartWrites]
    have LD : D.length=n := by simp only [E,List.length_reverse,List.length_map,L]
    let j := n-1-i
    have J : j<n := by omega
    have VJ : j<V.length := by simp [j,V,n]; omega
    have U : D[i]'I=2*(V[j]'VJ-1)+1 := by
      have Index := List.getElem_reverse (l:=(V.take n).map (fun v => 2*(v-1)+1))
        (i:=i) (by rwa [←E])
      simp only [←E] at Index
      have JJ : n-1-i<(V.take n).length := by omega
      simpa only [List.length_map,L,List.getElem_map,List.getElem_take,j] using Index
    have K : S.length+1-j=i := by dsimp [j,n] at *; omega
    have H := Widths j J
    change m*4^(S.length+1-j)-4≤2*(V[j]?.getD 0-1) at H
    rw [K,List.getElem?_eq_getElem VJ,Option.getD_some] at H
    rw [U]
    have F : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
    have G := Nat.mul_le_mul_right ((4:Nat)^i) M
    omega

/-- A retained wall pays both restart deposit thresholds at the same
age. This is the numerical contract used to transport the first
reversal's indexed reserves through the next two rounds. -/
theorem h452LateTwoRestartRetained (i w : Nat)
    (E : w%2=0) (B : 128*4^(i+1)+2≤w) :
    let a := (w-4)/2
    let w₂ := w-64*4^(i+1)
    let b := (w₂-4)/2
    258*4^i-4≤2*(a-1) ∧
    64*4^(i+1)+2≤w₂ ∧ w₂%2=0 ∧
    256*4^i-4≤2*(b-1) ∧ 1≤b := by
  dsimp only
  rw [Nat.pow_succ] at B ⊢
  have P : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
  omega

/-- At the final extra deposit (age zero), the W2 exit only requires
the consumed half-width plus one to reach 32, not 33. -/
theorem h452LateThirdLastDeposit (w : Nat) (E : w%2=0) (B : 130≤w) :
    32≤((w-64-4)/2)+1 := by omega

#print axioms h452LateTwoRestartRetained
#print axioms h452LateThirdLastDeposit
#print axioms h452LateRestartFunds
#print axioms h452LateSecondBankRight
#print axioms h452LateRestartWrites
#print axioms h452LateRestartLeft
end BB6.H452
