import H452NextLateSecondJoin
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452LateAgedWritesAt (D : List Nat) (i : Nat) (I : i<D.length) :
    let A := sweepOlderPrefix 252 (h452Normalize33Age 0 D)
    A[i]'(by rw [h452SweepOlderPrefixLength,h452LateAgeLength]; exact I)=D[i]-(256*4^i-4) := by
  intro A
  have IA : i<(h452Normalize33Age 0 D).length := by rwa [h452LateAgeLength]
  rw [h452LateSweepPrefixDebit _ _ _ IA,h452LateAgeAt 0 i D I,Nat.zero_add,Nat.sub_sub]
  have K := h452Normalize33ReserveClosed i
  have P : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
  omega

/-- Reversal, aging, and reversal restore the chronological order.
Read the exact half-width at each third-round inherited deposit. -/
theorem h452LateAgedRestartRead (offset b c d e z : Nat) (S : List Nat) (i : Nat)
    (I : i<S.length+2) :
    let W := S.map (fun v => v+1)++[z,0]
    let D := (h452Normalize33Writes (b-1) c d (e+1) W).reverse
    let A := sweepOlderPrefix 252 (h452Normalize33Age 0 D)
    let P := A.reverse.map (fun v => (v-offset)/2)
    P[i]?.getD 0=(2*(((b::c::d::e::S)[i]?.getD 0)-1)+1-
      (256*4^(S.length+1-i)-4)-offset)/2 := by
  intro W D A P
  let V := b::c::d::e::S
  let J := S.length+2
  have VV : i<V.length := by simp [V]; omega
  have TL : (V.take J).length=J := by simp [V,J]; omega
  have ED : D=((V.take J).map (fun v => 2*(v-1)+1)).reverse := by
    change (h452Normalize33Writes (b-1) c d (e+1)
      (S.map (fun v => v+1)++[z,0])).reverse=_
    rw [h452LateRestartWrites]
  have DL : D.length=J := by simp only [ED,List.length_reverse,List.length_map,TL]
  have AL : A.length=J := by rw [show A=sweepOlderPrefix 252 (h452Normalize33Age 0 D) by rfl,
    h452SweepOlderPrefixLength,h452LateAgeLength,DL]
  have PL : P.length=J := by simp only [P,List.length_map,List.length_reverse,AL]
  let q := J-1-i
  have Q : q<D.length := by omega
  have QA : q<A.length := by omega
  have DP : D[q]'Q=2*(V[i]'VV-1)+1 := by
    have H := List.getElem_reverse (l:=(V.take J).map (fun v => 2*(v-1)+1)) (i:=q) (by rwa [←ED])
    simp only [←ED,List.length_map,TL] at H
    have G : J-1-q=i := by dsimp [q]; omega
    simpa only [List.getElem_map,List.getElem_take,G] using H
  have AP : A[q]'QA=D[q]'Q-(256*4^q-4) := h452LateAgedWritesAt D q Q
  have PP : i<P.length := by omega
  rw [List.getElem?_eq_getElem PP,Option.getD_some]
  change ((A.reverse.map (fun v => (v-offset)/2))[i]'PP)=_ 
  simp only [List.getElem_map,List.getElem_reverse,AL]
  change (A[q]'QA-offset)/2=_
  rw [AP,DP,List.getElem?_eq_getElem VV,Option.getD_some]
  rfl

theorem h452LateThirdInheritedRead (b c d e z : Nat) (S : List Nat) (i : Nat)
    (I : i<S.length+2) :
    let W := S.map (fun v => v+1)++[z,0]
    let D := (h452Normalize33Writes (b-1) c d (e+1) W).reverse
    let A := sweepOlderPrefix 252 (h452Normalize33Age 0 D)
    let P := A.reverse.map (fun v => (v-3)/2)
    P[i]?.getD 0=(2*(((b::c::d::e::S)[i]?.getD 0)-1)+1-
      (256*4^(S.length+1-i)-4)-3)/2 :=
  h452LateAgedRestartRead 3 b c d e z S i I

theorem h452LateThirdInheritedFunds (b c d e z : Nat) (S : List Nat) (i : Nat)
    (I : i<S.length+2)
    (B : 512*4^(S.length+1-i)+2≤2*((b::c::d::e::S)[i]?.getD 0)+4) :
    let W := S.map (fun v => v+1)++[z,0]
    let D := (h452Normalize33Writes (b-1) c d (e+1) W).reverse
    let A := sweepOlderPrefix 252 (h452Normalize33Age 0 D)
    let P := A.reverse.map (fun v => (v-3)/2)
    256*4^(S.length+1-i)-4≤2*(P[i]?.getD 0-1) ∧ 1≤P[i]?.getD 0 := by
  intro W D A P
  let v := (b::c::d::e::S)[i]?.getD 0
  let q := S.length+1-i
  have E := h452LateThirdInheritedRead b c d e z S i I
  change P[i]?.getD 0=(2*(v-1)+1-(256*4^q-4)-3)/2 at E
  change 512*4^q+2≤2*v+4 at B
  have Q : 1≤(4:Nat)^q := Nat.one_le_pow _ _ (by decide)
  change 256*4^q-4≤2*(P[i]?.getD 0-1) ∧ 1≤P[i]?.getD 0
  rw [E]
  exact ⟨by omega,by omega⟩

/-- Scale a chronological debit against the age measured from the far
end of the same packet. The order of the surviving slots is unchanged. -/
def h452LateDebitByAge (fee : Nat) (P : List Nat) : List Nat :=
  (List.range P.length).map (fun i => P[i]?.getD 0-fee*4^(P.length-1-i))

theorem h452LateDebitByAgeLength (fee : Nat) (P : List Nat) :
    (h452LateDebitByAge fee P).length=P.length := by simp [h452LateDebitByAge]

theorem h452LateDebitByAgeAt (fee : Nat) (P : List Nat) (i : Nat) (I : i<P.length) :
    (h452LateDebitByAge fee P)[i]?.getD 0=P[i]?.getD 0-fee*4^(P.length-1-i) := by
  simp only [h452LateDebitByAge,List.getElem?_map,List.getElem?_range I,Option.map_some,Option.getD_some]

/-- Every second-round deposited control is read in its original
order, minus exactly one 128-unit half-width debit at that age. -/
theorem h452LateSecondDepositsExact (b c d e z : Nat) (S : List Nat)
    (Paid : ∀ i : Nat, i<S.length+2 →
      512*4^(S.length+1-i)+2≤2*((b::c::d::e::S)[i]?.getD 0)+4) :
    let W := (S.map (fun v => v+1))++[z,0]
    let D := (h452Normalize33Writes (b-1) c d (e+1) W).reverse
    let A := sweepOlderPrefix 252 (h452Normalize33Age 0 D)
    let P := (b::c::d::e::S).take (S.length+2)
    A.reverse.map (fun v => (v-3)/2)=h452LateDebitByAge 128 P := by
  intro W D A P
  have PL : P.length=S.length+2 := by simp [P]; omega
  have E : D=(P.map (fun v => 2*(v-1)+1)).reverse := by
    change (h452Normalize33Writes (b-1) c d (e+1) (S.map (fun v => v+1)++[z,0])).reverse=_
    rw [h452LateRestartWrites]
  have L : (A.reverse.map (fun v => (v-3)/2)).length=P.length := by
    simp only [List.length_map,List.length_reverse,A,h452SweepOlderPrefixLength,h452LateAgeLength,E]
  apply List.ext_getElem?
  intro i
  by_cases I : i<P.length
  · have R := h452LateAgedRestartRead 3 b c d e z S i (by omega)
    change (A.reverse.map (fun v => (v-3)/2))[i]?.getD 0= _ at R
    have H := Paid i (by omega)
    have PP : P[i]?.getD 0=(b::c::d::e::S)[i]?.getD 0 := by
      have LL : i<S.length+2 := by omega
      simp only [P,List.getElem?_take,LL,ite_true]
    have K := h452LateDebitByAgeAt 128 P i I
    rw [PP,PL,show S.length+2-1-i=S.length+1-i by omega] at K
    have P0 : 1≤(4:Nat)^(S.length+1-i) := Nat.one_le_pow _ _ (by decide)
    have W : (A.reverse.map (fun v => (v-3)/2))[i]?.getD 0=(h452LateDebitByAge 128 P)[i]?.getD 0 := by
      rw [R,K]
      omega
    have IL : i<(A.reverse.map (fun v => (v-3)/2)).length := by omega
    have IR : i<(h452LateDebitByAge 128 P).length := by rwa [h452LateDebitByAgeLength]
    rw [List.getElem?_eq_getElem IL,List.getElem?_eq_getElem IR]
    simpa only [List.getElem?_eq_getElem IL,List.getElem?_eq_getElem IR,Option.getD_some,
      Option.some.injEq] using W
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by rw [h452LateDebitByAgeLength]; omega)]

/-- The extra +1 is added before truncating a debit. This distinction
is required at the sharp point where the final physical width is W2. -/
def h452LateDebitWithCredit (credit fee : Nat) (P : List Nat) : List Nat :=
  (List.range P.length).map (fun i => P[i]?.getD 0+credit-fee*4^(P.length-1-i))

theorem h452LateDebitWithCreditLength (credit fee : Nat) (P : List Nat) :
    (h452LateDebitWithCredit credit fee P).length=P.length := by simp [h452LateDebitWithCredit]

theorem h452LateDebitWithCreditAt (credit fee : Nat) (P : List Nat) (i : Nat) (I : i<P.length) :
    (h452LateDebitWithCredit credit fee P)[i]?.getD 0=P[i]?.getD 0+credit-fee*4^(P.length-1-i) := by
  simp only [h452LateDebitWithCredit,List.getElem?_map,List.getElem?_range I,Option.map_some,Option.getD_some]

theorem h452LateThirdDepositsExact (b c d e z : Nat) (S : List Nat)
    (Paid : ∀ i : Nat, i<S.length+2 →
      256*4^(S.length+1-i)-4≤2*(((b::c::d::e::S)[i]?.getD 0)-1)) :
    let W := (S.map (fun v => v+1))++[z,0]
    let D := (h452Normalize33Writes (b-1) c d (e+1) W).reverse
    let A := sweepOlderPrefix 252 (h452Normalize33Age 0 D)
    let P := (b::c::d::e::S).take (S.length+2)
    A.reverse.map (fun v => (v-1)/2)=h452LateDebitWithCredit 1 128 P := by
  intro W D A P
  have PL : P.length=S.length+2 := by simp [P]; omega
  have E : D=(P.map (fun v => 2*(v-1)+1)).reverse := by
    change (h452Normalize33Writes (b-1) c d (e+1) (S.map (fun v => v+1)++[z,0])).reverse=_
    rw [h452LateRestartWrites]
  have L : (A.reverse.map (fun v => (v-1)/2)).length=P.length := by
    simp only [List.length_map,List.length_reverse,A,h452SweepOlderPrefixLength,h452LateAgeLength,E]
  apply List.ext_getElem?
  intro i
  by_cases I : i<P.length
  · have R := h452LateAgedRestartRead 1 b c d e z S i (by omega)
    change (A.reverse.map (fun v => (v-1)/2))[i]?.getD 0= _ at R
    have H := Paid i (by omega)
    have PP : P[i]?.getD 0=(b::c::d::e::S)[i]?.getD 0 := by
      have LL : i<S.length+2 := by omega
      simp only [P,List.getElem?_take,LL,ite_true]
    have K := h452LateDebitWithCreditAt 1 128 P i I
    rw [PP,PL,show S.length+2-1-i=S.length+1-i by omega] at K
    have P0 : 1≤(4:Nat)^(S.length+1-i) := Nat.one_le_pow _ _ (by decide)
    have W : (A.reverse.map (fun v => (v-1)/2))[i]?.getD 0=(h452LateDebitWithCredit 1 128 P)[i]?.getD 0 := by
      rw [R,K]
      omega
    have IL : i<(A.reverse.map (fun v => (v-1)/2)).length := by omega
    have IR : i<(h452LateDebitWithCredit 1 128 P).length := by rwa [h452LateDebitWithCreditLength]
    rw [List.getElem?_eq_getElem IL,List.getElem?_eq_getElem IR]
    simpa only [List.getElem?_eq_getElem IL,List.getElem?_eq_getElem IR,Option.getD_some,
      Option.some.injEq] using W
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by rw [h452LateDebitWithCreditLength]; omega)]

theorem h452LateDoubleDebit (a : Nat) (P : List Nat)
    (Head : 128*4^P.length≤a)
    (Fund : ∀ i : Nat, i<P.length → 128*4^(P.length-1-i)≤P[i]?.getD 0) :
    h452LateDebitWithCredit 1 128 ((a-128*4^P.length)::h452LateDebitByAge 128 P)=
      (a+1-256*4^P.length)::h452LateDebitWithCredit 1 256 P := by
  let Q := (a-128*4^P.length)::h452LateDebitByAge 128 P
  have QL : Q.length=P.length+1 := by simp only [Q,List.length_cons,h452LateDebitByAgeLength]
  have TL : (h452LateDebitWithCredit 1 128 Q).length=P.length+1 := by
    rw [h452LateDebitWithCreditLength,QL]
  have PL : (h452LateDebitWithCredit 1 256 P).length=P.length := h452LateDebitWithCreditLength _ _ _
  apply List.ext_getElem?
  intro i
  cases i with
  | zero =>
    have H := h452LateDebitWithCreditAt 1 128 Q 0 (by omega)
    have HQ : Q[0]?.getD 0=a-128*4^P.length := rfl
    simp only [HQ,QL,Nat.add_sub_cancel,Nat.sub_zero] at H
    change (h452LateDebitWithCredit 1 128 Q)[0]?=some (a+1-256*4^P.length)
    rw [List.getElem?_eq_getElem (by omega : 0<(h452LateDebitWithCredit 1 128 Q).length)]
    simp only [List.getElem?_eq_getElem (by omega : 0<(h452LateDebitWithCredit 1 128 Q).length),
      Option.getD_some] at H
    congr 1
    omega
  | succ i =>
    change (h452LateDebitWithCredit 1 128 Q)[i+1]?=(h452LateDebitWithCredit 1 256 P)[i]?
    by_cases I : i<P.length
    · have R := h452LateDebitWithCreditAt 1 128 Q (i+1) (by omega)
      have D := h452LateDebitByAgeAt 128 P i I
      have E := h452LateDebitWithCreditAt 1 256 P i I
      have B := Fund i I
      simp only [Q,QL,List.getElem?_cons_succ,Nat.add_sub_cancel,
        show P.length-(i+1)=P.length-1-i by omega] at R
      rw [D] at R
      rw [List.getElem?_eq_getElem (by omega : i+1<(h452LateDebitWithCredit 1 128 Q).length),
        Option.getD_some] at R
      rw [List.getElem?_eq_getElem (by omega : i<(h452LateDebitWithCredit 1 256 P).length),
        Option.getD_some] at E
      rw [List.getElem?_eq_getElem (by omega : i+1<(h452LateDebitWithCredit 1 128 Q).length),
        List.getElem?_eq_getElem (by omega : i<(h452LateDebitWithCredit 1 256 P).length)]
      congr 1
      omega
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

#print axioms h452LateDoubleDebit
#print axioms h452LateThirdDepositsExact
#print axioms h452LateSecondDepositsExact
#print axioms h452LateThirdInheritedFunds
#print axioms h452LateAgedWritesAt
#print axioms h452LateThirdInheritedRead
end BB6.H452
