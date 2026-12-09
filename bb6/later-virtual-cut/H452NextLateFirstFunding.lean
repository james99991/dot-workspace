import H452NextLateTwoRestarts
import H452NextNormalizationArithmetic
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem h452LateSweepNonlastRead (q : Nat) (R : List Nat) (i : Nat)
    (I : i+1<R.length) :
    (clockSweep q R)[i]'(by rw [clockSweep_length]; omega)=R[i]'(by omega)-q*4^i := by
  induction R generalizing q i with
  | nil => simp at I
  | cons h R ih =>
    cases R with
    | nil => simp at I
    | cons h' R =>
      cases i with
      | zero => simp [clockSweep]
      | succ i =>
        have E := ih (4*q) i (by simp only [List.length_cons] at I ⊢; omega)
        simpa only [clockSweep,List.getElem_cons_succ,Nat.pow_succ,
          show ∀ x y : Nat, 4*x*y=x*(y*4) by intros; ac_rfl] using E

theorem h452LateBudgetAt (q : Nat) (R : List Nat) (B : ClockBudget q R)
    (i : Nat) (I : i+1<R.length) : q*4^i+1≤R[i]'(by omega) := by
  induction R generalizing q i with
  | nil => simp at I
  | cons h R ih =>
    cases R with
    | nil => simp at I
    | cons h' R =>
      cases i with
      | zero => simpa only [Nat.pow_zero,Nat.mul_one,List.getElem_cons_zero] using B.2.1
      | succ i =>
        have E := ih (4*q) B.2.2 i (by simp only [List.length_cons] at I ⊢; omega)
        simpa only [List.getElem_cons_succ,Nat.pow_succ,
          show ∀ x y : Nat, 4*x*y=x*(y*4) by intros; ac_rfl] using E

theorem h452LateFirstSurvivors (D R : List Nat) (_N : R≠[])
    (B : ClockBudget (192*4^(D.length+1)-4) R)
    (Paid : ∀ (i : Nat) (I : i<D.length), D[i]%2=1 ∧ 192*4^(i+1)-1≤D[i]) :
    let V := sweepOlderPrefix 252 (h452Normalize33Age 0 D)++
      clockSweep (64*4^(D.length+1)-4) R
    ∀ (i : Nat) (I : i+1<V.length),
      V[i]'(by omega)%2=1 ∧ 512*4^i+1≤V[i]'(by omega) := by
  let A := sweepOlderPrefix 252 (h452Normalize33Age 0 D)
  let q := 64*4^(D.length+1)-4
  intro V i I
  have LA : A.length=D.length := by simp only [A,h452SweepOlderPrefixLength,h452LateAgeLength]
  have LV : V.length=D.length+R.length := by
    change (A++clockSweep q R).length=_
    simp only [List.length_append,LA,clockSweep_length]
  have LI : i<(A++clockSweep q R).length := by simp only [List.length_append,LA,clockSweep_length]; omega
  by_cases J : i<D.length
  · have K : i<A.length := by omega
    change (A++clockSweep q R)[i]'LI%2=1 ∧ 512*4^i+1≤(A++clockSweep q R)[i]'LI
    rw [List.getElem_append_left K,h452LateAgedWritesAt D i J]
    have F := Paid i J
    have H : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
    rw [Nat.pow_succ] at F
    omega
  · let j := i-D.length
    have JR : j+1<R.length := by dsimp [j]; omega
    have K : A.length≤i := by omega
    change (A++clockSweep q R)[i]'LI%2=1 ∧ 512*4^i+1≤(A++clockSweep q R)[i]'LI
    simp only [List.getElem_append_right K,LA]
    change (clockSweep q R)[j]'(by rw [clockSweep_length]; omega)%2=1 ∧
      512*4^i+1≤(clockSweep q R)[j]'(by rw [clockSweep_length]; omega)
    rw [h452LateSweepNonlastRead q R j JR]
    have Bound : (192*4^(D.length+1)-4)*4^j+1≤R[j]'(by omega) := by
      have H := h452LateBudgetAt (192*4^(D.length+1)-4) R B j JR
      exact H
    have Odd := h452BudgetAllOdd _ _ B _ (List.getElem_mem (by omega : j<R.length))
    have Pos : 1≤(4:Nat)^(D.length+1) := Nat.one_le_pow _ _ (by decide)
    have E : (192*4^(D.length+1)-4)*4^j=q*4^j+512*4^i := by
      have F : (192:Nat)*4^(D.length+1)-4=q+128*4^(D.length+1) := by dsimp [q]; omega
      rw [F,Nat.add_mul,Nat.mul_assoc,←Nat.pow_add,
        show D.length+1+j=i+1 by dsimp [j]; omega,Nat.pow_succ]
      omega
    have Even : q*4^j%2=0 := by
      have T : 4≤(64:Nat)*4^(D.length+1) := by omega
      have U : q%2=0 := by
        dsimp only [q]
        have W : (64*(4:Nat)^(D.length+1))%2=0 := by rw [Nat.mul_mod]; simp
        omega
      rw [Nat.mul_mod,U,Nat.zero_mul,Nat.zero_mod]
    rw [E] at Bound
    omega

/-- Re-express a forward reserve at its chronological position after
the reversal. The first reversed word is the separate terminal payer. -/
theorem h452LateFirstChronological (V : List Nat)
    (Bound : ∀ (i : Nat) (I : i+1<V.length), V[i]'(by omega)%2=1 ∧
      512*4^i+1≤V[i]'(by omega)) :
    let M := V.reverse.map (fun x => (x-3)/2)
    ∀ i : Nat, i+1<V.length →
      512*4^(V.length-2-i)+2≤2*(M[i+1]?.getD 0)+4 ∧ 1≤M[i+1]?.getD 0 := by
  intro M i I
  have LM : M.length=V.length := by simp [M]
  have IM : i+1<M.length := by omega
  have J : V.length-1-(i+1)+1<V.length := by omega
  have T := Bound (V.length-1-(i+1)) J
  have Eq : V.length-1-(i+1)=V.length-2-i := by omega
  rw [List.getElem?_eq_getElem IM,Option.getD_some]
  change 512*4^(V.length-2-i)+2≤2*((V.reverse.map (fun x => (x-3)/2))[i+1]'IM)+4 ∧
    1≤((V.reverse.map (fun x => (x-3)/2))[i+1]'IM)
  simp only [List.getElem_map,List.getElem_reverse]
  have Pos : 1≤(4:Nat)^(V.length-2-i) := Nat.one_le_pow _ _ (by decide)
  have Epow := congrArg (fun x : Nat => (4:Nat)^x) Eq
  rw [←Epow] at Pos ⊢
  omega

/-- The guarded first reversal supplies every numerical hypothesis of
the two-restart theorem once its two left anchors are identified. -/
theorem h452LateFirstReversalCoordinates (V : List Nat) (L : 7≤V.length)
    (Bound : ∀ (i : Nat) (I : i+1<V.length), V[i]'(by omega)%2=1 ∧
      512*4^i+1≤V[i]'(by omega))
    (Last : let w := V.getLast?.getD 0
      w%2=1 ∧ 32*4^(V.length+1)+2≤w+1) :
    let M := V.reverse.map (fun x => (x-3)/2)
    ∃ (a b c d e t : Nat) (F : List Nat),
      M=a::b::c::d::e::(F++[t]) ∧ V.length=F.length+6 ∧
      7≤a ∧ 1≤b ∧ 128≤t ∧ 512*4^(F.length+5)+2≤2*a+4 ∧
      (∀ x∈b::c::d::e::(F++[t]), 1≤x) ∧
      ∀ i : Nat, i<F.length+5 →
        512*4^(F.length+4-i)+2≤2*((b::c::d::e::(F++[t]))[i]?.getD 0)+4 := by
  intro M
  have LM : M.length=V.length := by simp [M]
  have C := h452LateFirstChronological V Bound
  change ∀ i : Nat, i+1<V.length →
    512*4^(V.length-2-i)+2≤2*(M[i+1]?.getD 0)+4 ∧ 1≤M[i+1]?.getD 0 at C
  have Head : M.head?.getD 0=(V.getLast?.getD 0-3)/2 := by
    change ((V.reverse.map (fun w => (w-3)/2)).head?).getD 0=_
    rw [List.getLast?_eq_head?_reverse,List.head?_map]
    cases V.reverse.head? with
    | none => rfl
    | some h => rfl
  rcases EM : M with _ | ⟨a,Rs⟩
  · simp [EM] at LM; omega
  rcases EB : Rs with _ | ⟨b,Rs⟩
  · simp [EM,EB] at LM; omega
  rcases EC : Rs with _ | ⟨c,Rs⟩
  · simp [EM,EB,EC] at LM; omega
  rcases ED : Rs with _ | ⟨d,Rs⟩
  · simp [EM,EB,EC,ED] at LM; omega
  rcases EE : Rs with _ | ⟨e,Rs⟩
  · simp [EM,EB,EC,ED,EE] at LM; omega
  rcases List.eq_nil_or_concat Rs with Nil | ⟨F,t,E⟩
  · simp [EM,EB,EC,ED,EE,Nil] at LM; omega
  rw [List.concat_eq_append] at E
  have Eq : M=a::b::c::d::e::(F++[t]) := by rw [EM,EB,EC,ED,EE,E]
  have Len : V.length=F.length+6 := by
    rw [←LM,Eq]
    simp
  have Fp (i : Nat) (I : i<F.length+5) :
      512*4^(F.length+4-i)+2≤2*((b::c::d::e::(F++[t]))[i]?.getD 0)+4 ∧
        1≤(b::c::d::e::(F++[t]))[i]?.getD 0 := by
    have H := C i (by omega)
    rw [Eq,List.getElem?_cons_succ,show V.length-2-i=F.length+4-i by omega] at H
    exact H
  have HB : 1≤b := (Fp 0 (by omega)).2
  have TT : (b::c::d::e::(F++[t]))[F.length+4]?.getD 0=t := by
    rw [show F.length+4=F.length+1+1+1+1 by omega]
    simp only [List.getElem?_cons_succ,List.getElem?_append_right (Nat.le_refl F.length),
      Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
  have HT1 := (Fp (F.length+4) (by omega)).1
  rw [TT,Nat.sub_self,Nat.pow_zero] at HT1
  have EHead : a=(V.getLast?.getD 0-3)/2 := by
    rw [Eq,List.head?_cons,Option.getD_some] at Head
    exact Head
  have Ro : 512*4^(F.length+5)+2≤2*a+4 := by
    obtain ⟨Odd,Tall⟩ := Last
    rw [Len,show F.length+6+1=(F.length+5)+2 by omega,Nat.pow_add,
      show (4:Nat)^2=16 by decide] at Tall
    have Pos : 1≤(4:Nat)^(F.length+5) := Nat.one_le_pow _ _ (by decide)
    omega
  have Pos : 1≤(4:Nat)^(F.length+5) := Nat.one_le_pow _ _ (by decide)
  refine ⟨a,b,c,d,e,t,F,by rw [E],Len,by omega,HB,by omega,Ro,?_,fun i I => (Fp i I).1⟩
  intro x H
  obtain ⟨i,I,J⟩ := List.getElem_of_mem H
  have B := (Fp i (by simp at I; omega)).2
  simpa only [List.getElem?_eq_getElem I,Option.getD_some,J] using B

theorem h452LateFirstTerminalBudget (D R : List Nat) (N : R≠[])
    (B : ClockBudget (192*4^(D.length+1)-4) R)
    (Paid : 4^R.length+16*4^(R.length+(D.length+1))+2≤R.getLast?.getD 0+1) :
    let V := sweepOlderPrefix 252 (h452Normalize33Age 0 D)++
      clockSweep (64*4^(D.length+1)-4) R
    let x := V.getLast?.getD 0
    x%2=1 ∧ 32*4^(V.length+1)+2≤x+1 := by
  intro V x
  let q := 64*4^(D.length+1)-4
  have E := dTwoFloorSweepLast q R
  change (clockSweep q R).getLast?=R.getLast?.map (fun c => c+q*4^(R.length-1)) at E
  have LV : V.length+1=R.length+(D.length+1) := by
    simp only [V,List.length_append,clockSweep_length,h452SweepOlderPrefixLength,h452LateAgeLength]
    omega
  have X : x=((clockSweep q R).getLast?).getD 0 := by
    change ((sweepOlderPrefix 252 (h452Normalize33Age 0 D))++clockSweep q R).getLast?.getD 0=_
    rw [List.getLast?_append,E]
    cases J : R.getLast? with
    | none => exact (N (List.getLast?_eq_none_iff.mp J)).elim
    | some w => rfl
  have Pos : 1≤(4:Nat)^(D.length+1) := Nat.one_le_pow _ _ (by decide)
  have Even : q%2=0 := by
    dsimp only [q]
    have H : (64*(4:Nat)^(D.length+1))%2=0 := by rw [Nat.mul_mod]; simp
    omega
  have K : ClockBudget 0 (clockSweep q R) :=
    clockBudgetSweep q 0 R Even
      (clockBudgetMono (by dsimp only [q]; omega) _ B)
  cases J : R.getLast? with
  | none => exact (N (List.getLast?_eq_none_iff.mp J)).elim
  | some w =>
    have E1 : (clockSweep q R).getLast?=some (w+q*4^(R.length-1)) := by simpa only [J,Option.map_some] using E
    have X1 : x=w+q*4^(R.length-1) := by rw [X,E1]; rfl
    have C := h452LateTerminalFirst (D.length+1) R.length (w+1) (List.length_pos_iff.mpr N)
      (by simpa only [J,Option.getD_some] using Paid)
    rw [X1,LV]
    exact ⟨h452BudgetAllOdd 0 _ K _ (List.mem_of_getLast? E1),by dsimp only [q]; omega⟩

#print axioms h452LateFirstTerminalBudget
#print axioms h452LateFirstReversalCoordinates
#print axioms h452LateFirstChronological
#print axioms h452LateFirstSurvivors
end BB6.H452
