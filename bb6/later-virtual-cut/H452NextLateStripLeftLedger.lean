import H452NextLateRepeatDeposit
import ThinWideLeftControls
import MixedUniformNeeds
import MixedLeftStripDouble
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- The j repeating digits keep the original widths in reverse order.
Each slot's factor-four debit is exact, and the final slot is the
original head rather than a new deposited width. -/
private theorem h452LateLedgerNil (s a f : Nat) (A : List Nat) (T U : List (TokL × Nat))
    (H : H452LeftLedgerInput s a A T [] f U) : f=a ∧ U=T := by cases H; exact ⟨rfl,rfl⟩

theorem h452LateRepeatAllSlots {n a f : Nat} {A : List Nat} {T U : List (TokL × Nat)}
    (H : H452LeftLedgerInput 4 a A T (List.replicate n 3) f U)
    (AL : n≤A.length) (A0 : 8≤a) (AE : a%2=0)
    (Paid : ∀ i (I : i<n), 4*4^i+11≤A[i]'(by omega)) :
    ∃ (h : Nat) (W : List Nat), 3≤h ∧ f=2*h+2 ∧ W.length=n ∧
      (∀ w∈W, 3≤w) ∧ U=h452MixedUniformLeftSlots W T ∧
      (∀ i : Nat, i<n → 2*((h::W)[i]?.getD 0)=
        A[n-1-i]?.getD 0-4*4^(n-1-i)-3) ∧
      (h::W)[n]?.getD 0=(a-2)/2 := by
  induction n generalizing f U with
  | zero =>
    cases H
    exact ⟨(a-2)/2,[],by omega,by omega,rfl,by simp,rfl,by omega,rfl⟩
  | succ n ih =>
    obtain ⟨K,b,c,R,V,B,Prev,Last⟩ := h452LateRepeatDeposit n (n+1) [] (by omega)
      (by simpa only [List.append_nil] using H)
    have PrevPay : ∀ i (I : i<n), 4*4^i+11≤A[i]'(by omega) := by
      intro i I
      exact Paid i (by omega)
    obtain ⟨h,W,Pos,E,WL,Good,Tape,Read,Tail⟩ := ih Prev (by omega) PrevPay
    simp only [show n+1-n-1=0 by omega,List.replicate_zero,List.nil_append] at Last
    obtain ⟨F0,U0⟩ := h452LateLedgerNil _ _ _ _ _ _ Last
    have Hn := Paid n (by omega)
    have C : 3≤c-1 := by omega
    refine ⟨c-1,h::W,C,by omega,by simp [WL],?_,?_,?_,?_⟩
    · intro w M
      rcases List.mem_cons.mp M with rfl | M
      · exact Pos
      · exact Good w M
    · rw [U0,Tape,E]
      rfl
    · intro i I
      cases i with
      | zero =>
        simpa only [List.getElem?_cons_zero,Option.getD_some,Nat.add_sub_cancel,Nat.sub_zero,
          List.getElem?_eq_getElem K] using B
      | succ i =>
        have P := Read i (by omega)
        simpa only [List.getElem?_cons_succ,show n+1-1-(i+1)=n-1-i by omega] using P
    · exact Tail

def H452StripRepeatSource (j a h : Nat) (A W : List Nat) : Prop :=
  (∀ i : Nat, i<j → 2*((h::W)[i]?.getD 0)=
    A[j-1-i]?.getD 0-4*4^(j-1-i)-3) ∧ (h::W)[j]?.getD 0=(a-2)/2

/-- Strengthen the existing controls theorem to remember the exact
input for its newest j+1 source widths. -/
theorem h452WideLeftControlsExact
    (j a f : Nat) (A : List Nat) (T U : List (TokL × Nat))
    (J : 2≤j) (LA : A.length=j+366) (BA : 8≤a) (OA : a%2=0)
    (AS : h452UniformDeposit 4 67108864 A)
    (H : H452LeftLedgerInput 4 a A T
      (List.replicate j 3++[2,3,1,3,1,0,2,0,0,2,1,1,2,2]) f U)
    (Wide : ∀ (i : Nat) (I : i<A.length), j-2≤i → i≤j+13 →
       4*4^i+8589934595≤A[i]) :
    ∃ (h : Nat) (W : List Nat), 4294967296≤h ∧ W.length=j ∧
      (∀ w∈W, 3≤w) ∧ 4294967296≤W.head?.getD 0 ∧
      H452LeftLedgerUniform 8589934594 4 (2*h+2) (h452MixedUniformLeftSlots W T)
        [2,3,1,3,1,0,2,0,0,2,1,1,2,2] f U ∧ H452StripRepeatSource j a h A W := by
  let Q : List Nat := [2,3,1,3,1,0,2,0,0,2,1,1,2,2]
  have QL : Q.length=14 := rfl
  have B : ∀ (i : Nat) (I : i<Q.length),
    A[j+i]'(by omega)%2=1 ∧ 4*4^(j+i)+8589934594+1≤A[j+i]'(by omega) := by
    intro i I
    exact ⟨(h452UniformDepositAt 4 67108864 A AS (j+i) (by omega)).1,
      Wide (j+i) (by omega) (by omega) (by omega)⟩
  have Ds : ∀ k∈Q, k≤3 := by decide
  obtain ⟨b,R,V,P,Exact,High⟩ := h452WideInputLedgerLast j a 8589934594 f A Q T U
    (by omega) H Ds B
  obtain ⟨h,W,Pos,End,L,Good,Shape,Reads,Anchor⟩ := h452LateRepeatAllSlots P (by omega) BA OA
    (by
      intro i I
      have P := (h452UniformDepositAt 4 67108864 A AS i (by omega)).2
      omega)
  rw [End,Shape] at High
  have G0 := Reads 0 (by omega)
  simp only [List.getElem?_cons_zero,Option.getD_some,Nat.sub_zero,
    List.getElem?_eq_getElem (by omega : j-1<A.length)] at G0
  have G1 := Reads 1 (by omega)
  rw [show j-1-1=j-2 by omega,List.getElem?_cons_succ,←List.head?_eq_getElem?] at G1
  simp only [List.getElem?_eq_getElem (by omega : j-2<A.length),Option.getD_some] at G1
  have P0 := Wide (j-1) (by omega) (by omega) (by omega)
  have P1 := Wide (j-2) (by omega) (by omega) (by omega)
  exact ⟨h,W,by omega,L,Good,by omega,High,Reads,Anchor⟩

def H452StripTailReads (j a : Nat) (A U : List Nat) : Prop :=
  (∀ i : Nat, i<j → 2*U[365+i]?.getD 0=
    A[j-1-i]?.getD 0-4*4^(j-1-i)-3) ∧ U[365+j]?.getD 0=(a-2)/2

theorem h452StripRepeatSourceToTail (j a h x : Nat) (A U P G W : List Nat)
    (LP : P.length=350) (LG : G.length=14) (L : U=(P++(x::G))++(h::W))
    (H : H452StripRepeatSource j a h A W) :
    H452StripTailReads j a A U := by
  have P365 : (P++(x::G)).length=365 := by simp [LP,LG]
  have Base (i : Nat) : U[365+i]?.getD 0=(h::W)[i]?.getD 0 := by
    rw [L,List.getElem?_append_right (by omega),P365,show 365+i-365=i by omega]
  exact ⟨fun i I => by rw [Base]; exact H.1 i I,by rw [Base]; exact H.2⟩

/-- All repeated deposits reduce to a single threshold on their real
second-cut input. The first three bottom source widths automatically
pass their anchor thresholds by the existing absolute reserve. -/
theorem h452StripTailFundingFromSource (j a : Nat) (A U : List Nat)
    (J : 17≤j) (LA : A.length=j+366) (LU : U.length=j+366) (AA : 12≤a)
    (AS : h452UniformDeposit 4 67108864 A) (Trace : H452StripTailReads j a A U)
    (Q : ∀ i : Nat, 11≤i → i<j → 52*4^i+1≤A[i]?.getD 0) :
    (∀ i : Nat, i<j+1 → 1≤U[365+i]?.getD 0) ∧
    (∀ i : Nat, i<j-2 → 192*4^(j-2-i)≤2*U[365+i]?.getD 0+2) ∧
    (∀ (F : List Nat) (t u v w : Nat), U.drop 369=F++[t,u,v,w] →
      128≤t ∧ 95≤u ∧ 24≤v ∧ 5≤w) := by
  have Paid (i : Nat) (I : i<j) : 52*4^i+1≤A[i]?.getD 0 := by
    by_cases M : 11≤i
    · exact Q i M I
    · have Base := (h452UniformDepositAt 4 67108864 A AS i (by omega)).2
      have P : (4:Nat)^i≤4^10 := Nat.pow_le_pow_right (by decide) (by omega)
      have V : (4:Nat)^10=1048576 := by decide
      rw [V] at P
      rw [List.getElem?_eq_getElem (by omega : i<A.length),Option.getD_some]
      omega
  refine ⟨?_,?_,?_⟩
  · intro i I
    by_cases B : i<j
    · have H := Trace.1 i B
      have G := Paid (j-1-i) (by omega)
      have K : 1≤(4:Nat)^(j-1-i) := Nat.one_le_pow _ _ (by decide)
      omega
    · have E : i=j := by omega
      rw [E,Trace.2]
      omega
  · intro i I
    have H := Trace.1 i (by omega)
    have G := Paid (j-1-i) (by omega)
    rw [show j-1-i=(j-2-i)+1 by omega,Nat.pow_succ] at H G
    omega
  · intro F t u v w E
    have LF : F.length=j-7 := by
      have K := congrArg List.length E
      simp only [List.length_drop,LU,List.length_append,List.length_cons,List.length_nil] at K
      omega
    have Read (k : Nat) (K : k<4) :
        U[365+(j-3+k)]?.getD 0=([t,u,v,w] : List Nat)[k]?.getD 0 := by
      have H := congrArg (fun A : List Nat => A[F.length+k]?.getD 0) E
      simp only [List.getElem?_drop,List.getElem?_append_right (by omega : F.length≤F.length+k),
        show F.length+k-F.length=k by omega] at H
      rwa [show 369+(F.length+k)=365+(j-3+k) by omega] at H
    have R0 := Read 0 (by decide)
    have R1 := Read 1 (by decide)
    have R2 := Read 2 (by decide)
    have R3 := Read 3 (by decide)
    simp only [Nat.add_zero,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] at R0 R1 R2 R3
    have B0 := Trace.1 (j-3) (by omega)
    have B1 := Trace.1 (j-3+1) (by omega)
    have B2 := Trace.1 (j-3+2) (by omega)
    rw [R0,show j-1-(j-3)=2 by omega] at B0
    rw [R1,show j-1-(j-3+1)=1 by omega] at B1
    rw [R2,show j-1-(j-3+2)=0 by omega] at B2
    have Strong (i : Nat) (I : i<3) : 67108865≤A[i]?.getD 0 := by
      have E := (h452UniformDepositAt 4 67108864 A AS i (by omega)).2
      rw [List.getElem?_eq_getElem (by omega : i<A.length),Option.getD_some]
      omega
    have S0 := Strong 0 (by decide)
    have S1 := Strong 1 (by decide)
    have S2 := Strong 2 (by decide)
    have Z := Trace.2
    rw [←show j-3+3=j by omega,R3] at Z
    simp only [Nat.pow_zero,Nat.pow_one,show (4:Nat)^2=16 by decide] at B0 B1 B2
    exact ⟨by omega,by omega,by omega,by omega⟩

def H452StripTailPaid (j : Nat) (U : List Nat) : Prop :=
  (∀ i : Nat, i<j+1 → 1≤U[365+i]?.getD 0) ∧
  (∀ i : Nat, i<j-2 → 192*4^(j-2-i)≤2*U[365+i]?.getD 0+2) ∧
  ∀ (F : List Nat) (t u v w : Nat), U.drop 369=F++[t,u,v,w] →
    128≤t ∧ 95≤u ∧ 24≤v ∧ 5≤w

#print axioms h452StripTailFundingFromSource
#print axioms h452StripRepeatSourceToTail
#print axioms h452WideLeftControlsExact
#print axioms h452LateRepeatAllSlots
end BB6.H452
