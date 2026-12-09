import H452NextGapCombinedInterior
import H452NextGapFirstCombined
import H452NextGapStartupCombinedReads
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def H452GapWirePaid (j : Nat) (W : List Nat) : Prop :=
  W.length=344 ∧ (∀ i : Nat, i<344 →
    h452CombinedGapBill j i≤W[i]?.getD 0 ∧ W[i]?.getD 0%2=1)

theorem h452StartupWirePaidFromProtected (j r25 r27 r29 : Nat) (A R : List Nat)
    (J : 17≤j) (LA : A.length=344) (LR : 2≤R.length)
    (Healthy : h452NormalizeTallHealth 2340267520 (A++(2340267520*4^A.length+9)::R))
    (First : h452CombinedGapBill j 0≤2*(r27+2074350285-1+2)+3)
    (Second : h452CombinedGapBill j 1≤2*r29+3709900431-16)
    (Exact : ∀ (i : Nat) (I : i≤341), ∃ raw : Nat,
      128*4^(j+17+i)-1≤raw ∧
      A[i]'(by omega)=2340267520*4^i+(raw-64*4^(j+17+i))+2 ∧ A[i]'(by omega)%2=1) :
    H452GapWirePaid j (h452StartupWirePacket r25 r27 r29 A R) := by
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
  have Exists : i<((W++[y]).map (fun v => 2*v+3)).length := by simp [WL]; omega
  have Odd : ((W++[y]).map (fun v => 2*v+3))[i]?.getD 0%2=1 := by
    rw [List.getElem?_eq_getElem Exists,Option.getD_some,List.getElem_map]
    omega
  refine ⟨?_,Odd⟩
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
    exact First
  · rw [Read 1 (by decide)]
    have P0 : h452TallPaidAt V 0=p := h452TallPaidSeed _ _
    have E := h452GapRetiredPacketAt 344 a b V B Len 0 (by decide)
      (by rw [P0]; dsimp [p]; omega) (by rw [P0]; dsimp [p]; omega)
    rw [E]
    simpa only [h452TallPaidAt,V,List.getElem?_cons_zero,Option.getD_some,Nat.pow_zero,Nat.sub_self,Nat.mul_zero,Nat.sub_zero,p] using Second
  · rw [Read _ (by omega)]
    obtain ⟨raw,P,E,O⟩ := Exact h (by omega)
    exact (h452GapRetiredInteriorCombined j p w a b h raw A R' (by omega) J P E O B Len Hh).1
  · rw [List.map_append,List.getElem?_append_right (by simp [WL]),List.length_map,WL]
    simp only [Nat.sub_self,List.map_cons,List.map_nil,List.getElem?_cons_zero,Option.getD_some]
    obtain ⟨raw,P,E,O⟩ := Exact 341 (by decide)
    have H0 := h452CombinedRawPayer j 341 raw J P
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
    change h452CombinedGapBill j 343≤2*(((h452TallPaidAt V 342-21)/2-1)+2)+3
    rw [h452GapDecodedPayer _ P23 PO]
    omega

#print axioms h452StartupWirePaidFromProtected
end BB6.H452
