import H452MarkedBankOrdinaryLimit
import H452NextLateRichTied

namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem reverseConsOld {T : List Nat} (w i : Nat) (H : i<T.length) :
    (w::T).reverse[i]?=T.reverse[i]? := by
  rw [List.reverse_cons,List.getElem?_append_left (by simpa using H)]

private theorem reverseConsNew (T : List Nat) (w : Nat) :
    (w::T).reverse[T.length]?=some w := by
  rw [List.reverse_cons,List.getElem?_append_right (by simp)]
  simp

/-- Prove one full retained vector by its right-aligned credit checks. -/
theorem h452WeakOrdinaryFromDepths (k : Nat) (T : List Nat)
    (H : ∀ i, i<T.length → 56*k*4^i+2≤T.reverse[i]?.getD 0 ∧ T.reverse[i]?.getD 0%2=0) :
    h452WeakOrdinaryPrepay k T := by
  induction T with
  | nil => trivial
  | cons w T ih =>
    have D := H T.length (by simp)
    rw [reverseConsNew,Option.getD_some] at D
    refine ⟨D,ih ?_⟩
    intro i I
    have B := H i (by simp; omega)
    rwa [reverseConsOld w i I] at B

theorem h452BankPhysicalAtRight (head : Nat) (T : List Nat) (i : Nat) (I : i<T.length) :
    ((head::T)++[2]).reverse[i+1]?=T.reverse[i]? := by
  rw [List.reverse_append,List.reverse_cons,List.reverse_cons,List.reverse_nil,List.nil_append]
  rw [List.singleton_append,List.getElem?_cons_succ,List.getElem?_append_left (by simpa using I)]

private theorem headFunding (Q w : Nat) (Q0 : 1≤Q) (B : 3000000*Q≤w) :
    dTwoHeadCharge (4*Q)≤w ∧ 56*145*(64*Q)+2≤w+2-dTwoHeadCharge (4*Q) := by
  unfold dTwoHeadCharge
  omega

theorem h452OrdinaryWeakAppendOne (k : Nat) (p r : DTwoArithmetic)
    (H : dTwoCheckedOrdinaryRunWeak k p=some r) :
    dTwoCheckedOrdinaryRunWeak (k+1) p=(if r.checkWeak then some r.next else none) := by
  induction k generalizing p with
  | zero =>
    have E : p=r := Option.some.inj H
    subst r
    simp [dTwoCheckedOrdinaryRunWeak]
  | succ k ih =>
    cases E : p.checkWeak with
    | false => simp [dTwoCheckedOrdinaryRunWeak,E] at H
    | true =>
      simp only [dTwoCheckedOrdinaryRunWeak,E,ite_true] at H ⊢
      exact ih p.next H

/-- If every physical depth of the actual readout pays its 146-return
charge, then the ordinary interval really executes, with exact scale.
This theorem does not impose any unproved constraints on the 347-bank
or 15 exposed widths; the caller must supply those verified credits. -/
theorem h452RichDonorOrdinary146 (j m h : Nat) (T : List (TokL × Nat))
    (Y : H452Normalize33Tape) (W : List Nat) (u v w : Nat)
    (J : 17≤j) (WL : W.length=j-2) (RLen : Y.R.length+1=363)
    (Rd : H452LateDonorReadout Y W u v w h T)
    (Head : 3000000*4^(j+360)≤2*h+1)
    (Funds : ∀ d, 1≤d → d≤j+363 → ∃ v,
      (h452StoredPhysicalWidths ((.O,2)::(.W,2*h)::T)).reverse[d]?=some v ∧
      14*146*4^d+2≤v)
    (Cap : (h452StoredPhysicalWidths ((.O,2)::(.W,2*h)::T))[1]?=some (h452MarkedPenultWidth j))
    (At : MacroAt m ⟨.mEL,(.O,2)::(.W,2*h)::T,
      [(.W,1),(.O,1),(.W,4^(j+366)-1),(.O,1),(.W,9)]⟩) :
    ∃ p r : DTwoArithmetic, p.time=m ∧ MacroAt p.time p.config ∧
      p.tailWidths.length=j+363 ∧ p.N=4^(j+366) ∧
      p.tailWidths[0]?=some (h452MarkedPenultWidth j) ∧
      dTwoCheckedOrdinaryRunWeak 146 p=some r ∧ MacroAt r.time r.config ∧
      r.N=4^(j+512) ∧ r.checkWeak=false := by
  obtain ⟨p,Time,Start,Len,HP,Even,Widths⟩ :=
    h452MarkedReadoutArithmetic j m h T Y W u v w J WL RLen Rd At
  let Q : Nat := 4^(j+360)
  have Qp : 1≤Q := Nat.one_le_pow _ _ (by decide)
  have Pq : p.q=4*Q := by
    unfold DTwoArithmetic.q
    rw [Len,show j+363-2=(j+360)+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have Pow : (4:Nat)^p.tailWidths.length=64*Q := by
    rw [Len,show j+363=(j+360)+3 by omega,Nat.pow_add,show (4:Nat)^3=64 by decide,Nat.mul_comm]
  have H := headFunding Q p.head Qp (HP.symm ▸ Head)
  rw [←Pq,←Pow] at H
  have P : h452WeakOrdinaryPrepay 146 p.tailWidths := by
    apply h452WeakOrdinaryFromDepths
    intro i I
    obtain ⟨v,V,B⟩ := Funds (i+1) (by omega) (by omega)
    rw [Widths,h452BankPhysicalAtRight p.head p.tailWidths i I] at V
    have IL : i<p.tailWidths.reverse.length := by simpa using I
    have V0 : p.tailWidths.reverse[i]'IL=v := by
      rw [List.getElem?_eq_getElem IL,Option.some.injEq] at V
      exact V
    have B0 : v%2=0 := by
      apply Even
      rw [←V0]
      exact List.mem_reverse.mp (List.getElem_mem IL)
    rw [V,Option.getD_some]
    rw [Nat.pow_succ] at B
    have E : 14*146*(4^i*4)=56*146*4^i := by
      calc
        _ = (14*4)*146*4^i := by ac_rfl
        _ = _ := rfl
    exact ⟨by rwa [E] at B,B0⟩
  obtain ⟨r,Run⟩ := h452WeakOrdinaryPrepaidSpan 146 p (by decide) (by omega)
    (by rw [HP]; omega) H.1 H.2 P
  have N : p.N=4^(j+366) := by
    unfold DTwoArithmetic.N DTwoArithmetic.q
    rw [Len,show (1024:Nat)=4^5 by decide,←Nat.pow_add,
      show 5+(j+363-2)=j+366 by omega]
  have NR := (h452WeakOrdinaryClosedClock 146 p r (by omega) Run).2.1
  rw [N,←Nat.pow_add,show 146+(j+366)=j+512 by omega] at NR
  have PI : 0<p.tailWidths.length := by omega
  rw [Widths] at Cap
  change (p.head::(p.tailWidths++[2]))[0+1]?=some (h452MarkedPenultWidth j) at Cap
  rw [List.getElem?_cons_succ,List.getElem?_append_left PI] at Cap
  have No := h452BankOrdinaryCheckNo147 j J p Len Cap
  have App := h452OrdinaryWeakAppendOne 146 p r Run
  rw [No] at App
  have Fail : r.checkWeak=false := by cases E : r.checkWeak <;> simp [E] at App ⊢
  exact ⟨p,r,Time,Start,Len,N,Cap,Run,dTwoCheckedOrdinaryRunWeak_sound 146 p r Run Start,NR,Fail⟩

def h452LateExposedLowerRaw (j : Nat) (P Q : List Nat) (i : Nat) : Nat :=
  (if i<13 then P[j+i-1]?.getD 0-(48*4^(j+i)-1)
   else Q[i-13]?.getD 0-(64*4^(j+i)+1))

def h452LateExposedPhysicalFloor (j : Nat) (P Q : List Nat) (i : Nat) : Nat :=
  h452LateExposedLowerRaw j P Q i+2-48*4^(j+i)

/-- Join the three disjoint width ranges at the same actual output.
The caller supplies numerical reserve tests on the original raw banks,
not a replacement donor tape. -/
theorem h452RichDonorAllFunds (j x y : Nat) (P Q U Before : List Nat) (T : List (TokL × Nat))
    (Len : (h452StoredPhysicalWidths T).length=j+365)
    (Front : H452MarkedFrontBankRead j x y Q T)
    (Expo : H452MarkedExposedPhysicalRead j U T)
    (Lower : H452StripRawExposedLower j P Q U)
    (Protected : DTwoSuffixSpent 17 (j+1) Before (h452StoredPhysicalWidths T))
    (FundBack : ∀ d v, 1≤d → d≤j+1 → Before.reverse[d]?=some v →
      (17+14*146)*4^d+2≤v)
    (FundExpo : ∀ i, i<15 → 14*146*4^(j+2+i)+2≤h452LateExposedPhysicalFloor j P Q i)
    (FundFront : ∀ i, i<347 → 14*146*4^(j+17+i)+2≤h452LateBankPhysical j x y Q i) :
    ∀ d, 1≤d → d≤j+363 → ∃ v, (h452StoredPhysicalWidths T).reverse[d]?=some v ∧
      14*146*4^d+2≤v := by
  intro d D E
  by_cases L0 : d≤j+1
  · obtain ⟨u,v,S,F,Debit⟩ := Protected d D L0
    have H := FundBack d u D L0 S
    rw [Nat.pow_succ] at Debit
    have W : 17*(4^d*4)=68*4^d := by
      calc
        _ = (17*4)*4^d := by ac_rfl
        _ = _ := rfl
    rw [W] at Debit
    exact ⟨v,F,by omega⟩
  · by_cases L1 : d≤j+16
    · let i := d-(j+2)
      have I : i<15 := by dsimp [i]; omega
      have K : j+2+i=d := by dsimp [i]; omega
      have Z : d+(362-i)+1=(h452StoredPhysicalWidths T).length := by rw [Len]; omega
      have F := Expo i I
      have H := Lower i I
      change h452LateExposedLowerRaw j P Q i≤2*U[364-i]?.getD 0+2 at H
      have R := Nat.sub_le_sub_right (Nat.add_le_add_right H 2) (48*4^(j+i))
      have R' : h452LateExposedPhysicalFloor j P Q i≤2*U[364-i]?.getD 0+4-48*4^(j+i) := by
        simpa only [h452LateExposedPhysicalFloor,Nat.add_assoc] using R
      have B := FundExpo i I
      rw [K] at B
      exact ⟨_,(List.getElem?_reverse' Z).trans F,Nat.le_trans B R'⟩
    · let i := d-(j+17)
      have I : i<347 := by dsimp [i]; omega
      have K : j+17+i=d := by dsimp [i]; omega
      have Z : d+(347-i)+1=(h452StoredPhysicalWidths T).length := by rw [Len]; omega
      have F := Front i I
      have B := FundFront i I
      rw [K] at B
      exact ⟨_,(List.getElem?_reverse' Z).trans F,B⟩

#print axioms h452RichDonorAllFunds
#print axioms h452RichDonorOrdinary146
end BB6.H452
