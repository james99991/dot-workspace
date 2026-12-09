import H452NextGapWirePay
import H452NextGapActualSlots
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem h452GapRawSlotPos (d raw bonus slot : Nat)
    (D : 1≤d) (R : 128*d-1≤raw)
    (S : slot=((raw-60*d+bonus+2)-4*d-3)/2) : 1≤slot := by omega

private theorem h452GapDecodeFull (s w c : Nat)
    (O : s%2=1) (L : 4294967295≤s) (E : s=2*w+3-c) :
    2*((s-4294967295)/2)+4294967295=2*w+3-c := by omega

private theorem h452GapProtectedOdd (raw debit top z : Nat)
    (O : raw%2=1) (D : debit%2=0) (T : top%2=0) (P : debit≤raw)
    (E : z=top+(raw-debit)+2) : z%2=1 := by omega

theorem h452GapRawWirePayment (j a b p x y z u s t : Nat) (U R A B Q : List Nat)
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
    H452GapWirePaid j (h452StartupWirePacket ((S[11]?.getD 0-4294967295)/2)
      ((S[12]?.getD 0-4294967295)/2) ((S[13]?.getD 0-4294967295)/2) A B) := by
  intro S
  let r25 := (S[11]?.getD 0-4294967295)/2
  let r27 := (S[12]?.getD 0-4294967295)/2
  let r29 := (S[13]?.getD 0-4294967295)/2
  change H452GapWirePaid j (h452StartupWirePacket r25 r27 r29 A B)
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
  have Wall := h452GapStartupWallLower r27 r29 _ _ F27 F29
  have Slot0 := Slots 2 (by decide) (by decide)
  have Slot1 := Slots 3 (by decide) (by decide)
  rw [List.getElem?_eq_getElem (by omega : 351-2<U.length),Option.getD_some] at Slot0
  rw [List.getElem?_eq_getElem (by omega : 351-3<U.length),Option.getD_some] at Slot1
  apply h452StartupWirePaidFromProtected j r25 r27 r29 A B J LA (by omega) Healthy
  · exact h452GapFirstCombinedRaw j 0 2 _ _ _ _ J (by decide) (by decide)
      (Raw 2 (by decide) (by decide)).1 rfl Slot0 Wall.1
  · exact h452GapFirstCombinedRaw j 1 3 _ _ _ _ J (by decide) (by decide)
      (Raw 3 (by decide) (by decide)).1 rfl Slot1 Wall.2
  · intro i I
    have RL : i+4<347 := by omega
    obtain ⟨Cred,Parity⟩ := Raw (i+4) (by omega) (by omega)
    rw [show j+13+(i+4)=j+17+i by omega] at Cred
    have Slot := Slots (i+4) (by omega) (by omega)
    have E := h452GapProtectedRead a b p x y z u s t U R LU LR Full i (by omega)
    rw [Exact,List.getElem?_append_left (by omega : i<A.length),
      List.getElem?_eq_getElem (by omega : i<A.length),Option.getD_some] at E
    rw [show 351-(i+4)=347-i by omega,List.getElem?_eq_getElem (by omega : 347-i<U.length),Option.getD_some] at Slot
    have Protected := h452GapActualProtected j i _ _ _ I J Cred Parity Slot E
    refine ⟨Q[i+4]'(by omega),Cred,Protected,?_⟩
    have P0 : (2340267520*4^i:Nat)%2=0 := by rw [Nat.mul_mod]; simp
    apply h452GapProtectedOdd _ _ _ _ Parity (by rw [Nat.mul_mod]; simp) P0 _ Protected
    have H : 1≤(4:Nat)^(j+17+i) := Nat.one_le_pow _ _ (by decide)
    omega

#print axioms h452GapRawWirePayment
end BB6.H452
