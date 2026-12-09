import H452OrdinaryRetainedSpend

namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- All payments by the inherited widths are checked at their original depths.
The terminal two-cell marker is not in this vector. -/
def h452WeakOrdinaryPrepay (k : Nat) : List Nat → Prop
  | [] => True
  | w::T => (56*k*4^T.length+2≤w ∧ w%2=0) ∧ h452WeakOrdinaryPrepay k T

def h452WeakOrdinaryPrepayCheck (k : Nat) : List Nat → Bool
  | [] => true
  | w::T => decide (56*k*4^T.length+2≤w ∧ w%2=0) && h452WeakOrdinaryPrepayCheck k T

theorem h452WeakOrdinaryPrepayCheckIff (k : Nat) (T : List Nat) :
    h452WeakOrdinaryPrepayCheck k T = true ↔ h452WeakOrdinaryPrepay k T := by
  induction T with
  | nil => simp [h452WeakOrdinaryPrepayCheck,h452WeakOrdinaryPrepay]
  | cons w T ih =>
    simp [h452WeakOrdinaryPrepayCheck,h452WeakOrdinaryPrepay,ih]

private theorem debitLen (T : List Nat) : (dTwoDebitVector T).length=T.length := by
  induction T <;> simp [dTwoDebitVector, *]

private theorem prepayNow (k : Nat) (T : List Nat) (P : h452WeakOrdinaryPrepay (k+1) T) :
    dTwoCheckVectorWeak T=true := by
  induction T with
  | nil => rfl
  | cons w T ih =>
    obtain ⟨⟨G,Parity⟩,B⟩ := P
    have X : 56*4^T.length+2≤w := by
      have K := Nat.mul_le_mul_right (4^T.length) (show 56≤56*(k+1) by omega)
      omega
    simp [dTwoCheckVectorWeak,X,Parity,ih B]

private theorem prepayAfter (k : Nat) (T : List Nat) (P : h452WeakOrdinaryPrepay (k+1) T) :
    h452WeakOrdinaryPrepay k (dTwoDebitVector T) := by
  induction T with
  | nil => trivial
  | cons w T ih =>
    obtain ⟨⟨G,Parity⟩,B⟩ := P
    simp only [dTwoDebitVector,h452WeakOrdinaryPrepay,debitLen]
    have X : 56*(k+1)*4^T.length=56*k*4^T.length+56*4^T.length := by
      rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
    rw [X] at G
    exact ⟨⟨by omega,by omega⟩,ih B⟩

private theorem prepayGeom (p : DTwoArithmetic) (D : 9≤p.tailWidths.length) :
    p.next.q=4*p.q ∧ 4^p.next.tailWidths.length=64*p.q := by
  unfold DTwoArithmetic.q DTwoArithmetic.next
  simp only [List.length_cons,debitLen]
  rw [show p.tailWidths.length+1-2=(p.tailWidths.length-2)+1 by omega,
      show p.tailWidths.length+1=(p.tailWidths.length-2)+3 by omega,
      Nat.pow_add,Nat.pow_succ]
  constructor
  · exact Nat.mul_comm _ _
  · rw [Nat.pow_add,show (4:Nat)^3=64 by decide,Nat.mul_comm]

private theorem prepayChargeOdd (p : DTwoArithmetic) (D : 9≤p.tailWidths.length) :
    dTwoHeadCharge p.q%2=1 := by
  have P (n : Nat) : (4:Nat)^n%3=1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  have Q : 16384≤p.q := by
    unfold DTwoArithmetic.q
    exact Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega : 7≤p.tailWidths.length-2)
  have C : p.q%3=1 := P _
  unfold dTwoHeadCharge
  omega

/-- For at most 281 ordinary returns, only the original head and the
original retained widths need explicit reserves. All later minted heads
and their retired widths pay automatically until the end of this span.
This is sufficient funding for a checked span, not an all-time invariant. -/
theorem h452WeakOrdinaryPrepaidSpan (k : Nat) (p : DTwoArithmetic)
    (Bound : k≤281) (Depth : 9≤p.tailWidths.length)
    (Odd : p.head%2=1) (Head : dTwoHeadCharge p.q≤p.head)
    (Retire : 56*(k-1)*4^p.tailWidths.length+2≤p.head+2-dTwoHeadCharge p.q)
    (Tail : h452WeakOrdinaryPrepay k p.tailWidths) :
    ∃ r, dTwoCheckedOrdinaryRunWeak k p=some r := by
  induction k generalizing p with
  | zero => exact ⟨p,rfl⟩
  | succ k ih =>
    have Check : p.checkWeak=true := by
      simp [DTwoArithmetic.checkWeak,Depth,Odd,Head,prepayNow k _ Tail]
    have D : 9≤p.next.tailWidths.length := by
      simp only [DTwoArithmetic.next,List.length_cons,debitLen]
      omega
    obtain ⟨Scale,Geom⟩ := prepayGeom p Depth
    have Charge : dTwoHeadCharge p.next.q ≤ 179200*p.q := by
      rw [Scale]
      unfold dTwoHeadCharge
      omega
    have H : dTwoHeadCharge p.next.q≤p.next.head := by
      change dTwoHeadCharge p.next.q≤1179136*p.q+4824759
      omega
    have O : p.next.head%2=1 := by
      change (1179136*p.q+4824759)%2=1
      omega
    have R : 56*(k-1)*4^p.next.tailWidths.length+2≤p.next.head+2-dTwoHeadCharge p.next.q := by
      rw [Geom]
      change 56*(k-1)*(64*p.q)+2≤1179136*p.q+4824759+2-dTwoHeadCharge p.next.q
      rw [show 56*(k-1)*(64*p.q)=(56*64*(k-1))*p.q by ac_rfl]
      have K := Nat.mul_le_mul_right p.q (show 56*64*(k-1)≤999936 by omega)
      omega
    have P : h452WeakOrdinaryPrepay k p.next.tailWidths := by
      have Z := prepayChargeOdd p Depth
      change h452WeakOrdinaryPrepay k ((p.head+2-dTwoHeadCharge p.q)::dTwoDebitVector p.tailWidths)
      simp only [h452WeakOrdinaryPrepay,debitLen]
      have C : (p.head+2-dTwoHeadCharge p.q)%2=0 := by omega
      exact ⟨⟨by simpa only [Nat.succ_sub_one] using Retire,C⟩,prepayAfter k _ Tail⟩
    obtain ⟨r,E⟩ := ih p.next (by omega) D O H R P
    exact ⟨r,by simpa only [dTwoCheckedOrdinaryRunWeak,Check,ite_true] using E⟩

private theorem prepayUndo (k : Nat) (T : List Nat) (C : dTwoCheckVectorWeak T=true)
    (P : h452WeakOrdinaryPrepay k (dTwoDebitVector T)) :
    h452WeakOrdinaryPrepay (k+1) T := by
  induction T with
  | nil => trivial
  | cons w T ih =>
    simp only [dTwoCheckVectorWeak,Bool.and_eq_true,decide_eq_true_eq] at C
    simp only [dTwoDebitVector,h452WeakOrdinaryPrepay,debitLen] at P ⊢
    have X : 56*(k+1)*4^T.length=56*k*4^T.length+56*4^T.length := by
      rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
    rw [X]
    exact ⟨⟨by have A := C.1.1; have B := P.1.1; omega,C.1.2⟩,ih C.2 P.2⟩

private theorem prepayOnce (T : List Nat) (C : dTwoCheckVectorWeak T=true) :
    h452WeakOrdinaryPrepay 1 T := by
  induction T with
  | nil => trivial
  | cons w T ih =>
    simp only [dTwoCheckVectorWeak,Bool.and_eq_true,decide_eq_true_eq] at C
    exact ⟨by simpa only [Nat.mul_one] using C.1,ih C.2⟩

/-- Prepayment is an exact characterization on nonempty bounded
intervals. A missing payment identifies a real weak-checker failure,
rather than merely failure of a sufficient estimate. -/
theorem h452WeakOrdinaryPrepaidIff (k : Nat) (p : DTwoArithmetic) (B : k+1≤281) :
    (∃ r, dTwoCheckedOrdinaryRunWeak (k+1) p=some r) ↔
      9≤p.tailWidths.length ∧ p.head%2=1 ∧ dTwoHeadCharge p.q≤p.head ∧
        56*k*4^p.tailWidths.length+2≤p.head+2-dTwoHeadCharge p.q ∧
        h452WeakOrdinaryPrepay (k+1) p.tailWidths := by
  constructor
  · intro Ex
    induction k generalizing p with
    | zero =>
      obtain ⟨r,H⟩ := Ex
      cases C : p.checkWeak with
      | false => simp [dTwoCheckedOrdinaryRunWeak,C] at H
      | true =>
        simp only [DTwoArithmetic.checkWeak,Bool.and_eq_true,decide_eq_true_eq] at C
        obtain ⟨⟨Depth,Odd,Pay⟩,V⟩ := C
        refine ⟨Depth,Odd,Pay,?_,prepayOnce _ V⟩
        simp only [Nat.mul_zero,Nat.zero_mul,Nat.zero_add]
        omega
    | succ k ih =>
      obtain ⟨r,H⟩ := Ex
      cases C : p.checkWeak with
      | false => simp [dTwoCheckedOrdinaryRunWeak,C] at H
      | true =>
        have E : dTwoCheckedOrdinaryRunWeak (k+1) p.next=some r := by
          simpa only [dTwoCheckedOrdinaryRunWeak,C,ite_true] using H
        have I := (ih p.next (by omega) ⟨r,E⟩).2.2.2.2
        simp only [DTwoArithmetic.checkWeak,Bool.and_eq_true,decide_eq_true_eq] at C
        obtain ⟨⟨Depth,Odd,Pay⟩,V⟩ := C
        change h452WeakOrdinaryPrepay (k+1)
          ((p.head+2-dTwoHeadCharge p.q)::dTwoDebitVector p.tailWidths) at I
        simp only [h452WeakOrdinaryPrepay,debitLen] at I
        exact ⟨Depth,Odd,Pay,I.1.1,prepayUndo (k+1) _ V I.2⟩
  · rintro ⟨Depth,Odd,Pay,R,T⟩
    exact h452WeakOrdinaryPrepaidSpan _ p B Depth Odd Pay (by simpa only [Nat.succ_sub_one] using R) T

private theorem spanTriangular (k : Nat) :
    k*(k-1)+2*k=(k+1)*k := by
  cases k with
  | zero => rfl
  | succ k =>
    change (k+1)*k+2*(k+1)=((k+1)+1)*(k+1)
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

/-- Whole-span clock and scale, without simulating the intermediate
tapes. The equation is multiplied by three to avoid division. -/
theorem h452WeakOrdinaryClosedClock (k : Nat) (p r : DTwoArithmetic)
    (Depth : 9≤p.tailWidths.length)
    (Run : dTwoCheckedOrdinaryRunWeak k p=some r) :
    r.tailWidths.length=p.tailWidths.length+k ∧ r.N=4^k*p.N ∧
      3*r.time+29988*p.N =
        3*p.time+29988*r.N+252*k*(p.tailWidths.length+2)+126*k*(k-1)+411752790*k := by
  induction k generalizing p with
  | zero =>
    have E : p=r := Option.some.inj Run
    subst r
    simp
  | succ k ih =>
    cases C : p.checkWeak with
    | false => simp [dTwoCheckedOrdinaryRunWeak,C] at Run
    | true =>
      simp only [dTwoCheckedOrdinaryRunWeak,C,ite_true] at Run
      have L : p.next.tailWidths.length=p.tailWidths.length+1 := by
        simp only [DTwoArithmetic.next,List.length_cons,debitLen]
      have D : 9≤p.next.tailWidths.length := by omega
      obtain ⟨Len,Scale,Clock⟩ := ih p.next D Run
      have N : p.next.N=4*p.N := by
        unfold DTwoArithmetic.N
        rw [(prepayGeom p Depth).1]
        ac_rfl
      refine ⟨by omega,?_,?_⟩
      · rw [Scale,N,Nat.pow_succ,Nat.mul_assoc]
      · have P : p.next.time=p.time+(29988*p.N+84*(p.tailWidths.length+2)+137250930) := rfl
        let l := p.tailWidths.length+2
        have L' : p.next.tailWidths.length+2=l+1 := by dsimp [l]; omega
        have W : 252*k*(l+1)=252*k*l+252*k := by rw [Nat.mul_add,Nat.mul_one]
        have W' : 252*(k+1)*l=252*k*l+252*l := by
          calc
            _ = (252*k+252)*l := congrArg (fun u : Nat => u*l) (by omega)
            _ = _ := Nat.add_mul _ _ _
        have K : 126*(k+1)*((k+1)-1)=126*k*(k-1)+252*k := by
          have F := congrArg (fun u : Nat => 126*u) (spanTriangular k)
          simp only [Nat.mul_add,←Nat.mul_assoc] at F
          rw [Nat.add_sub_cancel]
          exact F.symm
        rw [N,P,L',W] at Clock
        change 3*r.time+29988*p.N=3*p.time+29988*r.N+
          252*(k+1)*l+126*(k+1)*((k+1)-1)+411752790*(k+1)
        rw [W',K]
        change 3*r.time+29988*(4*p.N)=
          3*(p.time+(29988*p.N+84*l+137250930))+29988*r.N+
            (252*k*l+252*k)+126*k*(k-1)+411752790*k at Clock
        omega

private theorem weakAfterTwo (k : Nat) (p r : DTwoArithmetic)
    (Run : dTwoCheckedOrdinaryRunWeak (k+2) p=some r) :
    dTwoCheckedOrdinaryRunWeak k p.next.next=some r := by
  change (if p.checkWeak then
    (if p.next.checkWeak then dTwoCheckedOrdinaryRunWeak k p.next.next else none)
    else none)=some r at Run
  split at Run <;> try contradiction
  split at Run <;> first | exact Run | contradiction

/-- Exact reserve of a minted ordinary head at retirement. -/
theorem h452MintedRetirementExact (p : DTwoArithmetic) (Depth : 9≤p.tailWidths.length) :
    6*(p.next.head+2-dTwoHeadCharge p.next.q)=11728*(512*p.q)+30500212 := by
  have Q : 16384≤p.q := by
    unfold DTwoArithmetic.q
    exact Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega : 7≤p.tailWidths.length-2)
  have P (n : Nat) : (4:Nat)^n%3=1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  have Mod : p.q%3=1 := P _
  rw [(prepayGeom p Depth).1]
  change 6*(1179136*p.q+4824759+2-dTwoHeadCharge (4*p.q))=11728*(512*p.q)+30500212
  unfold dTwoHeadCharge
  omega

#print axioms h452MintedRetirementExact

private theorem finalOfReverseCons (w : Nat) (T : List Nat) :
    (w::T).reverse[T.length]?.getD 0=w := by
  rw [List.reverse_cons,List.getElem?_append_right (by simp)]
  simp

private theorem h452MintedRetiredRead (p : DTwoArithmetic) :
    let i := p.tailWidths.length+1
    i<p.next.next.tailWidths.length ∧
      p.next.next.tailWidths.reverse[i]?.getD 0=p.next.head+2-dTwoHeadCharge p.next.q := by
  dsimp only
  let i := p.tailWidths.length+1
  have L : p.next.tailWidths.length=i := by simp [i,DTwoArithmetic.next,debitLen]
  have L2 : p.next.next.tailWidths.length=p.next.tailWidths.length+1 := by
    change ((p.next.head+2-dTwoHeadCharge p.next.q)::dTwoDebitVector p.next.tailWidths).length=_
    simp only [List.length_cons,debitLen]
  refine ⟨by omega,?_⟩
  have E : i=(dTwoDebitVector p.next.tailWidths).length := by rw [debitLen,L]
  change ((p.next.head+2-dTwoHeadCharge p.next.q)::dTwoDebitVector p.next.tailWidths).reverse[i]?.getD 0=_
  rw [E]
  exact finalOfReverseCons _ _

#print axioms h452MintedRetiredRead

/-- The first head minted by a weak ordinary block has an exact
transfer law: birth, retirement, and a checked number of payments.
This allows arbitrary initial widths when the actual block is checked. -/
theorem h452FirstMintedExactAge (age : Nat) (p r : DTwoArithmetic)
    (Depth : 9≤p.tailWidths.length)
    (Run : dTwoCheckedOrdinaryRunWeak (age+2) p=some r) :
    let i := p.tailWidths.length+1
    let E := 512*p.q
    i<r.tailWidths.length ∧
      6*(r.tailWidths.reverse[i]?.getD 0)+42*age*E=11728*E+30500212 := by
  dsimp only
  let i := p.tailWidths.length+1
  let E := 512*p.q
  have B : dTwoCheckedOrdinaryRunWeak age p.next.next=some r := weakAfterTwo age p r Run
  obtain ⟨I,At⟩ := h452MintedRetiredRead p
  obtain ⟨Length,Out⟩ := h452OrdinaryRetainedRunExact age p.next.next r B i I
  have Retired := h452MintedRetirementExact p Depth
  obtain ⟨_,Geom⟩ := prepayGeom p Depth
  have Pow : (4:Nat)^i=64*p.q := by simpa [i,DTwoArithmetic.next,debitLen] using Geom
  have Price : 56*4^i=7*E := by rw [Pow]; dsimp [E]; omega
  let t := r.tailWidths.reverse[i]?.getD 0
  change i<r.tailWidths.length ∧ 6*t+42*age*E=11728*E+30500212
  change p.next.next.tailWidths.reverse[i]?.getD 0=t+age*(56*4^i) at Out
  rw [Price,At] at Out
  have Scaled : 6*(t+age*(7*E))=11728*E+30500212 := by
    rw [←Out]
    exact Retired
  have Units : 6*(age*(7*E))=42*age*E := by
    calc
      _ = (6*7)*age*E := by ac_rfl
      _ = _ := rfl
  rw [Nat.mul_add,Units] at Scaled
  exact ⟨Length,Scaled⟩

/-- The weaker ordinary checker also has an absolute end:
the first minted rail cannot pay 280 post-retirement debits. -/
theorem h452WeakOrdinaryNoAge280 (age : Nat) (p : DTwoArithmetic)
    (Depth : 9≤p.tailWidths.length) (Age : 280≤age) :
    dTwoCheckedOrdinaryRunWeak (age+2) p=none := by
  cases Run : dTwoCheckedOrdinaryRunWeak (age+2) p with
  | none => rfl
  | some r =>
    have F := (h452FirstMintedExactAge age p r Depth Run).2
    have Q : 16384≤p.q := by
      unfold DTwoArithmetic.q
      exact Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega : 7≤p.tailWidths.length-2)
    have G := Nat.mul_le_mul_right (512*p.q) (show 11760≤42*age by omega)
    change 6*(r.tailWidths.reverse[p.tailWidths.length+1]?.getD 0)+42*age*(512*p.q)=
      11728*(512*p.q)+30500212 at F
    exact False.elim (by omega)

#print axioms h452WeakOrdinaryNoAge280
theorem h452MarkedBirthAge279 (e t : Nat)
    (Paid : 6*t+42*279*e=11728*e+30500212) :
    6*t=10*e+30500212 := by omega

#print axioms h452FirstMintedExactAge
#print axioms h452MarkedBirthAge279
#print axioms h452WeakOrdinaryClosedClock
#print axioms h452WeakOrdinaryPrepaidIff
#print axioms h452WeakOrdinaryPrepaidSpan
end BB6.H452
