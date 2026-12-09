import H452NextLateAllRounds
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1800000

/-- At a nonterminal column the remaining two rounds spend exactly
512 units of physical width at the first-reversal depth. -/
theorem h452LatePhysicalResidual (i w : Nat) (O : w%2=1) (H : 512*4^i+1≤w) :
    2*((w-3)/2+1-256*4^i)+2=w+1-512*4^i := by
  have P : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
  omega

/-- Pull the returned physical width back through the reversal's
chronological index. In the actual output this is the slot immediately
after the donor head at i=0. -/
theorem h452LateDonorChronologicalWidth (Q : List Nat)
    (Bound : ∀ i (I : i+1<Q.length), Q[i]'(by omega)%2=1 ∧ 512*4^i+1≤Q[i]'(by omega))
    (i : Nat) (I : i+1<Q.length) :
    let M := (Q.reverse.map (fun x => (x-3)/2)).drop 1
    let V := h452LateDebitWithCredit 1 256 M
    2*(V[i]?.getD 0)+2=Q[Q.length-2-i]?.getD 0+1-512*4^(Q.length-2-i) := by
  intro M V
  have ML : M.length=Q.length-1 := by simp [M]
  have IM : i<M.length := by omega
  have IC : i+1<(Q.reverse.map (fun x => (x-3)/2)).length := by simp; omega
  have IV : Q.length-2-i<Q.length := by omega
  have jE : Q.length-1-(1+i)=Q.length-2-i := by omega
  have MR : M[i]?.getD 0=(Q[Q.length-2-i]'IV-3)/2 := by
    change ((Q.reverse.map (fun x => (x-3)/2)).drop 1)[i]?.getD 0=_
    rw [List.getElem?_drop,List.getElem?_eq_getElem (by simpa only [Nat.add_comm] using IC),Option.getD_some]
    simp only [List.getElem_map,List.getElem_reverse,jE]
  have H := h452LateDebitWithCreditAt 1 256 M i IM
  rw [ML,show Q.length-1-1-i=Q.length-2-i by omega,MR] at H
  change V[i]?.getD 0=_ at H
  rw [H,List.getElem?_eq_getElem IV,Option.getD_some]
  have B := Bound (Q.length-2-i) (by omega)
  exact h452LatePhysicalResidual _ _ B.1 B.2

/-- The tight three-round budget 48 does not imply the next ordinary
guard. These equalities are indexed in the original exposed strip
rather than the reverse presentation of the donor. -/
theorem h452LateExposedAfterRoundBudget (j i u : Nat)
    (w : Nat) (Eq : w=2*u+4-48*4^(j+i)) :
    ((224*4^(j+i)+2≤w) ↔ 272*4^(j+i)≤2*u+2) ∧
    ((304*4^(j+i)+2≤w) ↔ 352*4^(j+i)≤2*u+2) := by
  rw [Eq]
  omega

/-- The physical-width formula for an inherited right column. Here k
is the *counted* number of deposits, one more than the Lean advances. -/
theorem h452LatePhysicalOriginalRight (k i w : Nat) :
    let first := w-(64*4^k-4)*4^i
    first-512*4^(k-1+i)=w-(192*4^k-4)*4^i ∨ k=0 := by
  intro first
  by_cases K : k=0
  · exact Or.inr K
  · left
    have B : (512:Nat)*4^(k-1+i)=128*4^(k+i) := by
      conv => rhs; rw [show k+i=(k-1+i)+1 by omega,Nat.pow_succ]
      omega
    rw [B]
    have P : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
    have E : (192*4^k-4)*4^i=(64*4^k-4)*4^i+128*4^(k+i) := by
      have F : (192:Nat)*4^k-4=(64*4^k-4)+128*4^k := by omega
      rw [F,Nat.add_mul,Nat.mul_assoc,←Nat.pow_add]
    rw [E]
    dsimp only [first]
    omega

theorem h452LatePhysicalOriginalDeposit (i w : Nat) :
    w-(256*4^i-4)-512*4^i=w-(768*4^i-4) := by
  have P : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
  omega

/-- At the repair minimum this exposed word becomes W2 and is not
eligible for even the following ordinary debit. -/
theorem h452LateExactMinimumSpendsExposed (j i u : Nat)
    (M : 2*u+2=48*4^(j+i)) :
    2*u+4-48*4^(j+i)=2 ∧ ¬(224*4^(j+i)+2≤2*u+4-48*4^(j+i)) := by
  have P : 1≤(4:Nat)^(j+i) := Nat.one_le_pow _ _ (by decide)
  omega

private theorem h452LateHeadArithmetic (x w g r : Nat)
    (O : x%2=1) (G : 1≤g) (Hi : 2*g+2≤x+1) (Size : r≤g) (Flux : x=w+(g-r)) :
    2*((x-3)/2+1-g)+1=w-r-g := by omega

/-- Exact head balance at the normalized donor, measured in physical
widths. The final right terminal bank supplies it entirely. -/
theorem h452LateDonorHeadPhysical (D R : List Nat) (N : R≠[])
    (B : ClockBudget (192*4^(D.length+1)-4) R)
    (Paid : 4^R.length+16*4^(R.length+(D.length+1))+2≤R.getLast?.getD 0+1) :
    let Q := sweepOlderPrefix 252 (h452Normalize33Age 0 D)++
      clockSweep (64*4^(D.length+1)-4) R
    let h := (Q.getLast?.getD 0-3)/2+1-64*4^Q.length
    2*h+1=R.getLast?.getD 0-4^R.length-16*4^(R.length+D.length+1) := by
  intro Q h
  let k := D.length+1
  let f := 64*4^k-4
  have LR := List.length_pos_iff.mpr N
  have LQ : Q.length=D.length+R.length := by
    simp only [Q,List.length_append,clockSweep_length,h452SweepOlderPrefixLength,h452LateAgeLength]
  have Case := h452LateFirstTerminalBudget D R N B Paid
  change Q.getLast?.getD 0%2=1 ∧ 32*4^(Q.length+1)+2≤Q.getLast?.getD 0+1 at Case
  have FL : Q.getLast?.getD 0=R.getLast?.getD 0+f*4^(R.length-1) := by
    change ((sweepOlderPrefix 252 (h452Normalize33Age 0 D))++clockSweep f R).getLast?.getD 0=_
    rw [List.getLast?_append,dTwoFloorSweepLast]
    rcases E : R.getLast? with _ | w
    · exact (N (List.getLast?_eq_none_iff.mp E)).elim
    · rfl
  have QE : k+(R.length-1)=Q.length := by dsimp only [k]; omega
  have P : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
  have RF : f*4^(R.length-1)=64*4^Q.length-4^R.length := by
    dsimp only [f]
    rw [Nat.sub_mul,Nat.mul_assoc,←Nat.pow_add,QE,
      show (4:Nat)*4^(R.length-1)=4^R.length by
        conv => rhs; rw [show R.length=(R.length-1)+1 by omega,Nat.pow_succ]
        exact Nat.mul_comm _ _]
  have Size : (64:Nat)*4^Q.length≥4^R.length := by
    have H : (4:Nat)^R.length≤4^Q.length := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have T : (16:Nat)*4^(R.length+D.length+1)=64*4^Q.length := by
    rw [show R.length+D.length+1=Q.length+1 by omega,Nat.pow_succ]
    omega
  have O : Q.getLast?.getD 0 % 2=1 := Case.1
  have Hi : 128*4^Q.length+2≤Q.getLast?.getD 0+1 := by
    have G := Case.2
    change 32*4^(Q.length+1)+2≤Q.getLast?.getD 0+1 at G
    rw [Nat.pow_succ] at G
    omega
  rw [RF] at FL
  rw [T]
  change 2*((Q.getLast?.getD 0-3)/2+1-64*4^Q.length)+1=_
  have P0 : 1≤(4:Nat)^Q.length := Nat.one_le_pow _ _ (by decide)
  exact h452LateHeadArithmetic _ _ _ _ O (by omega) (by omega) Size FL

/-- The nonterminal physical balance splits into original right
widths and original left deposits. The chronological donor order
reverses this combined bank. -/
theorem h452LateDonorColumnPhysical (D R : List Nat) (N : R≠[])
    (B : ClockBudget (192*4^(D.length+1)-4) R)
    (Paid : ∀ (i : Nat) (I : i<D.length), D[i]%2=1 ∧ 192*4^(i+1)-3≤D[i])
    (i : Nat) (I : i+1<D.length+R.length) :
    let V := sweepOlderPrefix 252 (h452Normalize33Age 0 D)++
      clockSweep (64*4^(D.length+1)-4) R
    let M := (V.reverse.map (fun x => (x-3)/2)).drop 1
    let Out := h452LateDebitWithCredit 1 256 M
    2*(Out[D.length+R.length-2-i]?.getD 0)+2=
      (if i<D.length then D[i]?.getD 0+1-(768*4^i-4)
       else R[i-D.length]?.getD 0+1-(192*4^(D.length+1)-4)*4^(i-D.length)) := by
  intro V M Out
  let A := sweepOlderPrefix 252 (h452Normalize33Age 0 D)
  let f := 64*4^(D.length+1)-4
  have LA : A.length=D.length := by simp only [A,h452SweepOlderPrefixLength,h452LateAgeLength]
  have LV : V.length=D.length+R.length := by
    change (A++clockSweep f R).length=_
    simp only [List.length_append,LA,clockSweep_length]
  have S := h452LateFirstSurvivors D R N B Paid
  let j := D.length+R.length-2-i
  have J : j+1<V.length := by omega
  have E := h452LateDonorChronologicalWidth V S j J
  have EE : V.length-2-j=i := by dsimp only [j]; omega
  change 2*Out[j]?.getD 0+2=V[V.length-2-j]?.getD 0+1-512*4^(V.length-2-j) at E
  rw [EE] at E
  change 2*Out[j]?.getD 0+2=_
  rw [E]
  by_cases K : i<D.length
  · rw [ite_eq_left K]
    have IA : i<A.length := by omega
    change (A++clockSweep f R)[i]?.getD 0+1-512*4^i=_
    rw [List.getElem?_append_left IA,List.getElem?_eq_getElem IA,Option.getD_some,
      h452LateAgedWritesAt D i K,List.getElem?_eq_getElem K,Option.getD_some]
    have G := (Paid i K).2
    have H : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
    rw [Nat.pow_succ] at G
    omega
  · rw [ite_eq_right K]
    let r := i-D.length
    have Rnr : r+1<R.length := by dsimp only [r]; omega
    have AR : A.length≤i := by omega
    change (A++clockSweep f R)[i]?.getD 0+1-512*4^i=
      R[r]?.getD 0+1-(192*4^(D.length+1)-4)*4^r
    rw [List.getElem?_append_right AR,LA]
    have IR : r<(clockSweep f R).length := by rw [clockSweep_length]; omega
    change (clockSweep f R)[r]?.getD 0+1-512*4^i=_
    rw [List.getElem?_eq_getElem IR,Option.getD_some,h452LateSweepNonlastRead f R r Rnr,
      List.getElem?_eq_getElem (by omega : r<R.length),Option.getD_some]
    have E : 512*4^i=512*4^(D.length+r) := by
      rw [show i=D.length+r by dsimp only [r]; omega]
    have H := h452LatePhysicalOriginalRight (D.length+1) r (R[r]'(by omega)+1)
    have PF : 1≤(4:Nat)^(D.length+1) := Nat.one_le_pow _ _ (by decide)
    have Loan : f*4^r≤R[r]'(by omega) := by
      have K := h452LateBudgetAt _ R B r Rnr
      have M := Nat.mul_le_mul_right ((4:Nat)^r) (by dsimp only [f]; omega :
        f≤192*4^(D.length+1)-4)
      omega
    rw [E]
    rcases H with H|H
    · have X : D.length+1-1+r=D.length+r := by omega
      rw [X] at H
      dsimp only [f] at Loan ⊢
      omega
    · omega

#print axioms h452LateDonorColumnPhysical
#print axioms h452LateDonorHeadPhysical
#print axioms h452LatePhysicalOriginalRight
#print axioms h452LatePhysicalOriginalDeposit
#print axioms h452LateExactMinimumSpendsExposed
#print axioms h452LateDonorChronologicalWidth
#print axioms h452LateExposedAfterRoundBudget
end BB6.H452
