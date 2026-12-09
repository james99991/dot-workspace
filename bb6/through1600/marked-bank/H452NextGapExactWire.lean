import H452NextGapFullWire
import H452NextGapCombinedInterior

namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def H452GapWireSourceRead (j : Nat) (raw : Nat → Nat) (W : List Nat) : Prop :=
  W.length=344 ∧ ∀ i : Nat, i<344 →
    W[i]?.getD 0=raw i-64*4^(j+15+i)+2

theorem h452GapRetiredInteriorSourceExact (j p w a b i raw : Nat) (A R : List Nat)
    (I : i<A.length) (J : 17≤j) (Q : 128*4^(j+17+i)-1≤raw)
    (Read : A[i]=2340267520*4^i+(raw-64*4^(j+17+i))+2)
    (O : A[i]%2=1)
    (B : h452NormalizeTallRunBudget 344 a (p::(sweepOlderPrefix 2340267456 A++w::R)))
    (L : 346≤(p::(sweepOlderPrefix 2340267456 A++w::R)).length) (Pos : i≤340) :
    let V := ((h452TallRetired 344 a b (p::(sweepOlderPrefix 2340267456 A++w::R))).drop 1).map (fun v => 2*v+3)
    V[i+2]?.getD 0=raw-64*4^(j+17+i)+2 := by
  intro V
  have H0 := h452CombinedRawPayer j i raw J Q
  have H : 2340267520*4^i+h452CombinedGapBill j (i+2)≤A[i] := by omega
  have Small : 3074958752*4^(i+2)+1≤h452CombinedGapBill j (i+2) := by
    unfold h452CombinedGapBill
    rw [Nat.add_mul]
    omega
  have F := h452TallPaidFromProtected p w i A R I (by omega)
  have PP : 23≤h452TallPaidAt (p::(sweepOlderPrefix 2340267456 A++w::R)) (i+1) := by
    have H0 : 1≤(4:Nat)^(i+2) := Nat.one_le_pow _ _ (by decide)
    rw [F]
    omega
  have PO : h452TallPaidAt (p::(sweepOlderPrefix 2340267456 A++w::R)) (i+1)%2=1 := by
    rw [F]
    have K : (2340267520*4^i:Nat)%2=0 := by rw [Nat.mul_mod]; simp
    omega
  have E := h452GapRetiredPacketAt 344 a b (p::(sweepOlderPrefix 2340267456 A++w::R)) B L
    (i+1) (by omega) PP PO
  change V[i+2]?.getD 0=_ at E
  rw [E,F]
  omega
theorem h452StartupWireReadFromProtected (j r25 r27 r29 : Nat) (A R : List Nat) (rawAt : Nat → Nat)
    (J : 17≤j) (LA : A.length=344) (LR : 2≤R.length)
    (Healthy : h452NormalizeTallHealth 2340267520 (A++(2340267520*4^A.length+9)::R))
    (First : 2*(r27+2074350285-1+2)+3=rawAt 0-64*4^(j+15)+2)
    (Second : 2*r29+3709900431-16=rawAt 1-64*4^(j+16)+2)
    (Exact : ∀ (i : Nat) (I : i≤341), 128*4^(j+17+i)-1≤rawAt (i+2) ∧
      A[i]'(by omega)=2340267520*4^i+(rawAt (i+2)-64*4^(j+17+i))+2 ∧ A[i]'(by omega)%2=1) :
    H452GapWireSourceRead j rawAt (h452StartupWirePacket r25 r27 r29 A R) := by
  let a := r27+2074350285
  let b := r25+2129200304
  let p := 2*r29+3709900431
  let A' := sweepOlderPrefix 2340267456 A
  let R' := clockSweep (2340267456*4^(A.length+1)) R
  let w := 64*4^A.length-25
  let V := p::(A'++w::R')
  have NR : R≠[] := by intro X; simp [X] at LR
  obtain ⟨_,U,S,LU,LS,E,OK⟩ := h452NormalizeStartupProtected 2340267456 A R (by decide) NR Healthy
  have E1 := h452StartupOlderPrefixExact _ _ _ A R U S LU E
  have E2 := h452StartupOlderTailExact _ _ _ A R U S NR LU E
  have AL : A'.length=344 := by simp [A',h452SweepOlderPrefixLength,LA]
  have RL : R'.length=R.length := clockSweep_length _ _
  have Len : 346≤V.length := by simp [V,AL,RL]; omega
  have G : h452NormalizeTallHealth 16 ((p::A')++(16*4^((p::A').length)+9)::R') := by
    have H : 16*4^((p::A').length)=64*4^U.length := by
      simp only [List.length_cons,Nat.pow_succ,A',h452SweepOlderPrefixLength,LU]
      omega
    change U=A' at E1
    change S=R' at E2
    rw [H,←E1,←E2]
    cases U <;> exact ⟨by dsimp [p]; omega,by dsimp [p]; omega,OK⟩
  have B : h452NormalizeTallRunBudget 344 a V := by
    have H : (p::A').length=344+1 := by simp [AL]
    have K := h452NormalizeTallRunToMarked 344 a (p::A') R' H
      (by intro Z; simp [Z] at RL; omega) (by dsimp [a]; omega) G
    have X : 16*4^((p::A').length)-25=w := by
      simp only [w,List.length_cons,Nat.pow_succ,A',h452SweepOlderPrefixLength]
      omega
    simpa only [X,V,List.cons_append] using K
  let W := (h452TallRetired 344 a b V).tail
  let y := ((h452TallPaidAt V 342-21)/2-1)+2
  have WL : W.length=343 := by
    have E := (h452TallRetiredShape 344 a b V [] B).1
    simp only [W,List.length_tail,E]
  have Wire : h452StartupWirePacket r25 r27 r29 A R=(W++[y]).map (fun v => 2*v+3) := by
    simp only [h452StartupWirePacket,V,a,b,p,A',R',w,W,y,LA]
  rw [Wire]
  refine ⟨by simp [WL],?_⟩
  intro i I
  have Read (i : Nat) (I : i<343) :
      ((W++[y]).map (fun v => 2*v+3))[i]?.getD 0 =
        (((h452TallRetired 344 a b V).drop 1).map (fun v => 2*v+3))[i]?.getD 0 := by
    rw [List.map_append,List.getElem?_append_left (by simp [WL]; omega),List.drop_one]
  rcases (show i=0 ∨ i=1 ∨ (∃ h : Nat, h≤340 ∧ i=h+2) ∨ i=343 by
    by_cases H : 2≤i ∧ i<343
    · exact Or.inr (Or.inr (Or.inl ⟨i-2,by omega,by omega⟩))
    · omega) with rfl | rfl | ⟨h,Hh,rfl⟩ | rfl
  · rw [Read 0 (by decide)]
    -- The second deposit writes the initial a control minus one.
    have P : (((h452TallRetired 344 a b V).drop 1).map (fun v => 2*v+3))[0]?.getD 0=2*(a-1+2)+3 := by
      have N : (clockSweep 48 (A'++w::R')).length= A'.length+1+R'.length := by
        simp [clockSweep_length,RL]; omega
      obtain ⟨x,z,S,E⟩ : ∃ x z S, clockSweep 48 (A'++w::R')=x::z::S := by
        cases H : clockSweep 48 (A'++w::R') with
        | nil => simp [H,AL] at N; omega
        | cons x L =>
          cases L with
          | nil => simp [H,AL] at N; omega
          | cons z S => exact ⟨x,z,S,rfl⟩
      cases H : A' with
      | nil => simp [H] at AL
      | cons q Q =>
        dsimp only [V]
        rw [H,List.cons_append]
        rw [H,List.cons_append] at E
        simp only [h452TallRetired,E,List.drop_succ_cons,List.drop_zero,List.map_cons,List.getElem?_cons_zero,Option.getD_some]
    rw [P]
    simpa only [Nat.add_zero] using First
  · rw [Read 1 (by decide)]
    have P0 : h452TallPaidAt V 0=p := h452TallPaidSeed _ _
    have E := h452GapRetiredPacketAt 344 a b V B Len 0 (by decide)
      (by rw [P0]; dsimp [p]; omega) (by rw [P0]; dsimp [p]; omega)
    rw [E]
    simpa only [h452TallPaidAt,V,List.getElem?_cons_zero,Option.getD_some,Nat.pow_zero,Nat.sub_self,Nat.mul_zero,Nat.sub_zero,p,show j+15+1=j+16 by omega] using Second
  · rw [Read _ (by omega)]
    obtain ⟨P,E,O⟩ := Exact h (by omega)
    rw [show j+15+(h+2)=j+17+h by omega]
    exact h452GapRetiredInteriorSourceExact j p w a b h (rawAt (h+2)) A R' (by omega) J P E O B Len Hh
  · rw [List.map_append,List.getElem?_append_right (by simp [WL]),List.length_map,WL]
    simp only [Nat.sub_self,List.map_cons,List.map_nil,List.getElem?_cons_zero,Option.getD_some]
    obtain ⟨P,E,O⟩ := Exact 341 (by decide)
    change 128*4^(j+17+341)-1≤rawAt 343 at P
    change A[341]'(by omega)=2340267520*4^341+(rawAt 343-64*4^(j+17+341))+2 at E
    have H0 := h452CombinedRawPayer j 341 (rawAt 343) J P
    change h452CombinedGapBill j 343≤_ at H0
    have Paid : 2340267520*4^341+h452CombinedGapBill j 343≤A[341]'(by omega) := by omega
    have Cut := h452TallPaidFromProtected p w 341 A R' (by omega) (by omega)
    change h452TallPaidAt V 342=A[341]'(by omega)-2340267520*4^341+16 at Cut
    have M : (2340267520*4^341:Nat)%2=0 := by decide +kernel
    have Small : 7≤h452CombinedGapBill j 343 := by
      have X : 1≤(4:Nat)^343 := Nat.one_le_pow _ _ (by decide)
      unfold h452CombinedGapBill
      rw [Nat.add_mul]
      omega
    have P23 : 23≤h452TallPaidAt V 342 := by omega
    have PO : h452TallPaidAt V 342%2=1 := by omega
    change 2*(((h452TallPaidAt V 342-21)/2-1)+2)+3=rawAt 343-64*4^(j+15+343)+2
    rw [h452GapDecodedPayer _ P23 PO,Cut,show j+15+343=j+17+341 by omega]
    have K : A[341]'(by omega)-2340267520*4^341=rawAt 343-64*4^(j+17+341)+2 := by
      rw [E]
      omega
    rw [K]
    omega
private theorem h452GapRawSlotPos (d raw bonus slot : Nat)
    (D : 1≤d) (R : 128*d-1≤raw)
    (S : slot=((raw-60*d+bonus+2)-4*d-3)/2) : 1≤slot := by omega

private theorem h452GapDecodeFull (s w c : Nat)
    (O : s%2=1) (L : 4294967295≤s) (E : s=2*w+3-c) :
    2*((s-4294967295)/2)+4294967295=2*w+3-c := by omega

private theorem h452GapProtectedOdd (raw debit top z : Nat)
    (O : raw%2=1) (D : debit%2=0) (T : top%2=0) (P : debit≤raw)
    (E : z=top+(raw-debit)+2) : z%2=1 := by omega


theorem h452GapRawWireSourceRead (j a b p x y z u s t : Nat) (U R A B Q : List Nat)
    (J : 17≤j) (LU : 366≤U.length) (LR : R.length=364) (LA : A.length=344) (LB : B.length=7)
    (Full : (h452NormalizeStripResult a b ((U.take 366).map (fun v => v-1)) [2*p+1,9]).2.2.1=x::y::z::u::R)
    (Exact : ((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14=
      A++(2340267520*4^A.length-25)::B)
    (Healthy : h452NormalizeTallHealth 2340267520 (A++(2340267520*4^A.length+9)::B))
    (LQ : Q.length=347)
    (Raw : ∀ (r : Nat) (r0 : 2≤r) (r1 : r≤345),
      128*4^(j+13+r)-1≤Q[r]'(by omega) ∧ Q[r]'(by omega)%2=1)
    (Slots : ∀ (r : Nat) (r0 : 2≤r) (r1 : r≤345),
      U[351-r]?.getD 0=((Q[r]'(by omega)-60*4^(j+13+r)+76250534*4^r+2)-4*4^(j+13+r)-3)/2)
    (Odd : ∀ i : Nat, i<14 →
      (((2*s+7)::(2*t+7)::clockSweep 512 R)[i]?.getD 0)%2=1 ∧
      4294967295≤((2*s+7)::(2*t+7)::clockSweep 512 R)[i]?.getD 0) :
    let S := (2*s+7)::(2*t+7)::clockSweep 512 R
    H452GapWireSourceRead j (fun i => Q[i+2]?.getD 0) (h452StartupWirePacket ((S[11]?.getD 0-4294967295)/2)
      ((S[12]?.getD 0-4294967295)/2) ((S[13]?.getD 0-4294967295)/2) A B) := by
  intro S
  let r25 := (S[11]?.getD 0-4294967295)/2
  let r27 := (S[12]?.getD 0-4294967295)/2
  let r29 := (S[13]?.getD 0-4294967295)/2
  change H452GapWireSourceRead j (fun i => Q[i+2]?.getD 0) (h452StartupWirePacket r25 r27 r29 A B)
  have UR (r : Nat) (H : r=2 ∨ r=3) :
      1≤U[351-r]'(by omega) := by
    have E := Slots r (by omega) (by omega)
    rw [List.getElem?_eq_getElem (by omega),Option.getD_some] at E
    have P := (Raw r (by omega) (by omega)).1
    have L : 1≤(4:Nat)^(j+13+r) := Nat.one_le_pow _ _ (by decide)
    exact h452GapRawSlotPos _ _ _ _ L P E
  have P27 := h452GapStartupTwoReads a b p x y z u s t U R LU LR Full 14 (by decide)
    (by simpa only [show (363:Nat)-14=351-2 by decide] using UR 2 (Or.inl rfl))
  have P29 := h452GapStartupTwoReads a b p x y z u s t U R LU LR Full 15 (by decide)
    (by simpa only [show (363:Nat)-15=351-3 by decide] using UR 3 (Or.inr rfl))
  have E27 : S[12]?.getD 0=2*U[349]'(by omega)+3-1073741824 := P27
  have E29 : S[13]?.getD 0=2*U[348]'(by omega)+3-4294967296 := P29
  have D27 := Odd 12 (by decide)
  have D29 := Odd 13 (by decide)
  change S[12]?.getD 0%2=1 ∧ 4294967295≤S[12]?.getD 0 at D27
  change S[13]?.getD 0%2=1 ∧ 4294967295≤S[13]?.getD 0 at D29
  have F27 : 2*r27+4294967295=2*U[349]'(by omega)+3-1073741824 := h452GapDecodeFull _ _ _ D27.1 D27.2 E27
  have F29 : 2*r29+4294967295=2*U[348]'(by omega)+3-4294967296 := h452GapDecodeFull _ _ _ D29.1 D29.2 E29
  have Slot0 := Slots 2 (by decide) (by decide)
  have Slot1 := Slots 3 (by decide) (by decide)
  rw [List.getElem?_eq_getElem (by omega : 351-2<U.length),Option.getD_some] at Slot0
  rw [List.getElem?_eq_getElem (by omega : 351-3<U.length),Option.getD_some] at Slot1
  apply h452StartupWireReadFromProtected j r25 r27 r29 A B _ J LA (by omega) Healthy
  · have R0 := Raw 2 (by decide) (by decide)
    have D0 : 1≤(4:Nat)^(j+15) := Nat.one_le_pow _ _ (by decide)
    have E0 : 2*(r27+2074350285-1+2)+3=Q[2]'(by omega)-64*4^(j+15)+2 := by
      change U[349]'(by omega)=((Q[2]'(by omega)-60*4^(j+15)+1220008544+2)-4*4^(j+15)-3)/2 at Slot0
      have P := R0.1
      have O := R0.2
      omega
    simpa only [Nat.zero_add,List.getElem?_eq_getElem (by omega : 2<Q.length),Option.getD_some] using E0
  · have R1 := Raw 3 (by decide) (by decide)
    have D1 : 1≤(4:Nat)^(j+16) := Nat.one_le_pow _ _ (by decide)
    have E1 : 2*r29+3709900431-16=Q[3]'(by omega)-64*4^(j+16)+2 := by
      change U[348]'(by omega)=((Q[3]'(by omega)-60*4^(j+16)+4880034176+2)-4*4^(j+16)-3)/2 at Slot1
      have P := R1.1
      have O := R1.2
      omega
    simpa only [show (1:Nat)+2=3 by decide,List.getElem?_eq_getElem (by omega : 3<Q.length),Option.getD_some] using E1
  · intro i I
    have RL : i+4<347 := by omega
    obtain ⟨Cred,Parity⟩ := Raw (i+4) (by omega) (by omega)
    rw [show j+13+(i+4)=j+17+i by omega] at Cred
    have Slot := Slots (i+4) (by omega) (by omega)
    have E := h452GapProtectedRead a b p x y z u s t U R LU LR Full i (by omega)
    rw [Exact,List.getElem?_append_left (by omega : i<A.length),
      List.getElem?_eq_getElem (by omega : i<A.length),Option.getD_some] at E
    rw [show 351-(i+4)=347-i by omega,List.getElem?_eq_getElem (by omega : 347-i<U.length),Option.getD_some] at Slot
    have Protected := h452GapActualProtected j i _ _ _ Cred Parity Slot E
    have Qread : Q[i+2+2]?.getD 0=Q[i+4]'(by omega) := by
      calc
        _ = Q[i+4]?.getD 0 := congrArg (fun k : Nat => Q[k]?.getD 0) (by omega)
        _ = _ := by rw [List.getElem?_eq_getElem (by omega : i+4<Q.length),Option.getD_some]
    rw [Qread]
    refine ⟨Cred,Protected,?_⟩
    have P0 : (2340267520*4^i:Nat)%2=0 := by rw [Nat.mul_mod]; simp
    apply h452GapProtectedOdd _ _ _ _ Parity (by rw [Nat.mul_mod]; simp) P0 _ Protected
    have H : 1≤(4:Nat)^(j+17+i) := Nat.one_le_pow _ _ (by decide)
    omega
#print axioms h452GapRetiredInteriorSourceExact
#print axioms h452StartupWireReadFromProtected
#print axioms h452GapRawWireSourceRead
end BB6.H452
