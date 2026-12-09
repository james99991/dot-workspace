import MixedZeroWritten
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 65536

theorem h452O2PrefixHeadPenultimate (a : Nat) (S P : List Nat) (b c : Nat) :
    (h452O2Prefix a (S++[b,c]) P).head? = some (2*b+3) := by
  induction S generalizing a P with
  | nil => simp [h452O2Prefix]
  | cons h S ih =>
    simp only [List.cons_append,h452O2Prefix]
    exact ih _ _

/-- The extra word immediately before the 14 new peel words comes
from the first older debit, not the last tracked zero-band slot. -/
theorem h452LateZeroBridge (j a c r r3 k : Nat) (A Z S R P K : List Nat)
    (I : j+14<A.length) (NZ : S≠[]) (Slope : k+1≤4*4^(j+14))
    (ZEq : Z=sweepOlderPrefix (4*4^(j+14)-(k+1)) (A.drop (j+14)))
    (Rev : Z.reverse=P++S)
    (Head : h452O2Prefix a (dTwoPostPeelSlots (S++[c])) K = r::R)
    (O : S.getLast?.getD 0 %2=1)
    (F : 5≤S.getLast?.getD 0)
    (H : 2*r3+k=r) (Pos : 1≤r3) :
    r3-1=(A[j+14]'I-4*4^(j+14)-3)/2 := by
  rcases List.eq_nil_or_concat S with Nil | ⟨V,b,E⟩
  · exact (NZ Nil).elim
  rw [List.concat_eq_append] at E
  have B : S.getLast?.getD 0=b := by simp [E]
  have C : Z[0]?.getD 0=b := by
    have L := congrArg List.getLast? (Rev.trans (congrArg (fun l => P++l) E))
    simp [List.getLast?_eq_head?_reverse] at L
    rw [←List.head?_eq_getElem?,L]
    rfl
  have D : Z[0]?.getD 0=A[j+14]'I-(4*4^(j+14)-(k+1)) := by
    have N : 0<(A.drop (j+14)).length := by simp only [List.length_drop]; omega
    rw [ZEq,List.getElem?_eq_getElem (by rw [h452SweepOlderPrefixLength]; exact N),
      h452SweepOlderPrefixAt _ _ _ N,List.getElem_drop]
    simp only [Nat.add_zero,Nat.pow_zero,Nat.mul_one,Option.getD_some]
  have Q := congrArg List.head? Head
  have Slots : dTwoPostPeelSlots (S++[c]) =
      V.map (fun x => (x-5)/2)++[(b-5)/2,(c-5)/2] := by
    simp [E,dTwoPostPeelSlots]
  rw [Slots,h452O2PrefixHeadPenultimate,List.head?_cons,Option.some.injEq] at Q
  rw [B] at O F
  omega

/-- The first genuinely old source has 64 powers left after the
worst recorded debit; the exposed prefix needs only 48. -/
theorem h452LateZeroBridgeFunds (i raw c A slot : Nat)
    (Q : 128*4^i-1≤raw) (C : raw-32*4^i≤c)
    (Read : A=c-28*4^i) (Slot : slot=(A-4*4^i-3)/2) :
    48*4^i≤2*slot+2 := by
  have P : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
  omega

theorem h452LateZeroBridgeSlope (j : Nat) : 305002135+1≤(4:Nat)*4^(j+14) := by
  have E : 305002135+1≤(4:Nat)*4^14 := by decide +kernel
  exact Nat.le_trans E (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (by omega)))

#print axioms h452LateZeroBridgeFunds
#print axioms h452LateZeroBridge
end BB6.H452
