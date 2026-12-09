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
theorem h452LateThirdInheritedRead (b c d e z : Nat) (S : List Nat) (i : Nat)
    (I : i<S.length+2) :
    let W := S.map (fun v => v+1)++[z,0]
    let D := (h452Normalize33Writes (b-1) c d (e+1) W).reverse
    let A := sweepOlderPrefix 252 (h452Normalize33Age 0 D)
    let P := A.reverse.map (fun v => (v-3)/2)
    P[i]?.getD 0=(2*(((b::c::d::e::S)[i]?.getD 0)-1)+1-
      (256*4^(S.length+1-i)-4)-3)/2 := by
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
  change ((A.reverse.map (fun v => (v-3)/2))[i]'PP)=_ 
  simp only [List.getElem_map,List.getElem_reverse,AL]
  change (A[q]'QA-3)/2=_
  rw [AP,DP,List.getElem?_eq_getElem VV,Option.getD_some]
  rfl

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

#print axioms h452LateThirdInheritedFunds
#print axioms h452LateAgedWritesAt
#print axioms h452LateThirdInheritedRead
end BB6.H452
