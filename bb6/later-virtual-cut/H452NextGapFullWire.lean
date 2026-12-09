import H452NextGapWireRaw
import H452NextGapCombinedEdges
import H452NextTallPaid
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def H452GapFullWirePaid (j : Nat) (W : List Nat) : Prop :=
  H452GapWirePaid j W.dropLast ∧ h452CombinedGapBill j 344≤W.getLast?.getD 0 ∧ W.getLast?.getD 0%2=1

theorem h452GapStartupDonorExact (j y r25 r27 r29 : Nat) (A R : List Nat)
    (LA : A.length=344) (Y : 16*4^(j+360)≤y)
    (E : A[342]'(by omega)=2340267520*4^342+(2*y-16*4^(j+360)+1)) :
    (h452StartupFullPacket r25 r27 r29 A R).getLast?.getD 0=2*y-16*4^(j+360)+1 := by
  let V := (2*r29+3709900431)::(sweepOlderPrefix 2340267456 A ++ (64*4^A.length-25)::clockSweep (2340267456*4^(A.length+1)) R)
  have Cut := h452TallPaidFromProtected (2*r29+3709900431) (64*4^A.length-25) 342 A
    (clockSweep (2340267456*4^(A.length+1)) R) (by omega) (by rw [E]; omega)
  change h452TallPaidAt V 343=_ at Cut
  simp only [h452StartupFullPacket,List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.getD_some]
  change 2*((h452TallPaidAt V (A.length-1)-21)/2)+5=_
  rw [LA,show (344:Nat)-1=343 by decide,Cut,E]
  have Pos : 1≤(4:Nat)^(j+360) := Nat.one_le_pow _ _ (by decide)
  generalize 4^(j+360)=Q at Y Pos ⊢
  generalize (2340267520:Nat)*4^342=C
  omega

theorem h452GapRawFullWirePayment (j y0 a b p x y z u s t : Nat) (U R A B Q : List Nat)
    (J : 17≤j) (LU : 366≤U.length) (LR : R.length=364) (LA : A.length=344) (LB : B.length=7)
    (Full : (h452NormalizeStripResult a b ((U.take 366).map (fun v => v-1)) [2*p+1,9]).2.2.1=x::y::z::u::R)
    (Exact : ((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14=
      A++(2340267520*4^A.length-25)::B)
    (Healthy : h452NormalizeTallHealth 2340267520 (A++(2340267520*4^A.length+9)::B))
    (LQ : Q.length=347)
    (Raw : ∀ (r : Nat) (r0 : 2≤r) (r1 : r≤345),
      128*4^(j+13+r)-1≤Q[r]'(by omega) ∧ Q[r]'(by omega)%2=1)
    (Slots : ∀ (r : Nat) (r0 : 2≤r) (r1 : r≤346),
      U[351-r]?.getD 0=((Q[r]'(by omega)-60*4^(j+13+r)+76250534*4^r+2)-4*4^(j+13+r)-3)/2)
    (Odd : ∀ i : Nat, i<14 →
      (((2*s+7)::(2*t+7)::clockSweep 512 R)[i]?.getD 0)%2=1 ∧
      4294967295≤((2*s+7)::(2*t+7)::clockSweep 512 R)[i]?.getD 0)
    (Y : 16*4^(j+360)≤y0) (End : Q[346]'(by omega)=2*y0-1) :
    let S := (2*s+7)::(2*t+7)::clockSweep 512 R
    H452GapFullWirePaid j (h452StartupFullPacket ((S[11]?.getD 0-4294967295)/2)
      ((S[12]?.getD 0-4294967295)/2) ((S[13]?.getD 0-4294967295)/2) A B) := by
  intro S
  let r25 := (S[11]?.getD 0-4294967295)/2
  let r27 := (S[12]?.getD 0-4294967295)/2
  let r29 := (S[13]?.getD 0-4294967295)/2
  change H452GapFullWirePaid j (h452StartupFullPacket r25 r27 r29 A B)
  have Prior := h452GapRawWirePayment j a b p x y z u s t U R A B Q J LU LR LA LB Full Exact Healthy LQ Raw
    (fun r H K => Slots r H (by omega)) Odd
  have Slot := Slots 346 (by decide) (by decide)
  have E := h452GapProtectedRead a b p x y z u s t U R LU LR Full 342 (by decide)
  rw [Exact,List.getElem?_append_left (by omega : 342<A.length),
      List.getElem?_eq_getElem (by omega : 342<A.length),Option.getD_some] at E
  rw [List.getElem?_eq_getElem (by omega : 351-346<U.length),Option.getD_some] at Slot
  have Pow : (4:Nat)^(j+360)=4^(j+17+342)*4 := by
    calc
      (4:Nat)^(j+360) = 4^((j+17+342)+1) := congrArg (fun n : Nat => (4:Nat)^n) (by omega)
      _ = 4^(j+17+342)*4 := Nat.pow_succ 4 _
  have Cred : 128*4^(j+17+342)-1≤Q[346]'(by omega) := by rw [End]; rw [Pow] at Y; omega
  have Pos : 1≤(4:Nat)^(j+360) := Nat.one_le_pow _ _ (by decide)
  have Par : Q[346]'(by omega)%2=1 := by rw [End]; omega
  have Z := h452GapActualProtected j 342 _ _ _ Cred Par Slot E
  have Read : A[342]'(by omega)=2340267520*4^342+(2*y0-16*4^(j+360)+1) := by
    rw [End] at Z
    rw [Pow] at Y ⊢
    generalize 4^(j+17+342)=D at Y Z ⊢
    generalize (2340267520:Nat)*4^342=C at Z ⊢
    omega
  have EI := h452GapStartupDonorExact j y0 r25 r27 r29 A B LA Y Read
  refine ⟨?_,?_,?_⟩
  · simpa only [h452StartupFullPacket, List.dropLast_append_cons, List.dropLast_singleton, List.append_nil] using Prior
  · rw [EI]
    exact h452CombinedLateDonor j y0 J Y
  · rw [EI]
    omega

#print axioms h452GapStartupDonorExact
#print axioms h452GapRawFullWirePayment
end BB6.H452
