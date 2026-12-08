import H452NextGapCutReads
import H452NextGapStartupCombinedReads
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- At the actual predonor-producing cut, raw position r resides in
slot 351-r. This keeps the original width, not just its lower bound. -/
theorem h452GapActualPredonorSlots
    (j u v c t : Nat) (A Z S R U T Qraw : List Nat)
    (LR : R.length=351) (LS : S.length=350) (LA : A.length=j+366)
    (LQ : Qraw.length=352)
    (EZ : Z=sweepOlderPrefix (4*4^(j+14)-305002136) (A.drop (j+14)))
    (Rev : Z.reverse=u::v::S)
    (F : h452O2Prefix ((v-5)/2) (dTwoPostPeelSlots (S++[c])) [u]=t::R)
    (Odd : ∀ (i : Nat) (I : i<Z.reverse.length), 1≤i → i<351 → Z.reverse[i]%2=1 ∧ 5≤Z.reverse[i])
    (UE : U=((sweepOlderPrefix 1220008536 R).reverse.drop 1).map (fun v => (v-3)/2)++T)
    (Read : ∀ (r : Nat) (r0 : 3≤r) (r1 : r≤346),
      A[j+13+r]'(by omega)=Qraw[r]'(by omega)-60*4^(j+13+r)+76250534*4^r+2)
    (r : Nat) (r0 : 3≤r) (r1 : r≤346) :
    U[351-r]?.getD 0=
      ((Qraw[r]'(by omega)-60*4^(j+13+r)+76250534*4^r+2)-4*4^(j+13+r)-3)/2 := by
  have E := h452GapPredonorRead j u v c t A Z S R U T LR LS LA EZ Rev F Odd UE (351-r) (by omega)
  have H : j+365-(351-r+1)=j+13+r := by omega
  have K : A[j+365-(351-r+1)]'(by omega)=A[j+13+r]'(by omega) :=
    (show ∀ x y : Nat, ∀ I : x<A.length, ∀ J : y<A.length, x=y → A[x]'I=A[y]'J by intro x y I J E; subst y; rfl) _ _ _ _ H
  rw [K,H,Read r r0 r1] at E
  exact E

/-- Arithmetic directly from the actual predonor formula. The old raw
read has odd stored parity, so the two half-width decoders cancel exactly. -/
theorem h452GapActualProtected (j i raw slot va : Nat)
    (_I : i≤341) (_J : 17≤j) (Q : 128*4^(j+17+i)-1≤raw) (Odd : raw%2=1)
    (U : slot=((raw-60*4^(j+13+(i+4))+76250534*4^(i+4)+2)
       -4*4^(j+13+(i+4))-3)/2)
    (V : va=2*(slot-1)+5-17179869184*4^i) :
    va=2340267520*4^i+(raw-64*4^(j+17+i))+2 := by
  let D := (4:Nat)^(j+17+i)
  let B := (4:Nat)^i
  have E : 76250534*4^(i+4)=19520136704*B := by
    dsimp only [B]
    rw [Nat.pow_add,Nat.mul_comm (4^i),←Nat.mul_assoc]
  rw [show j+13+(i+4)=j+17+i by omega,E] at U
  change 128*D-1≤raw at Q
  change slot=((raw-60*D+19520136704*B+2)-4*D-3)/2 at U
  change va=2*(slot-1)+5-17179869184*B at V
  change va=2340267520*B+(raw-64*D)+2
  have DB : 1≤D := Nat.one_le_pow _ _ (by decide)
  have BB : 1≤B := Nat.one_le_pow _ _ (by decide)
  omega

theorem h452GapProtectedSlotsRead (a b p x y z u s t j i : Nat) (U R Qraw : List Nat)
    (LU : 366≤U.length) (Len : R.length=364) (LQ : Qraw.length=352)
    (Full : (h452NormalizeStripResult a b ((U.take 366).map (fun v => v-1)) [2*p+1,9]).2.2.1=x::y::z::u::R)
    (I : i≤341) (J : 17≤j)
    (Q : 128*4^(j+17+i)-1≤Qraw[i+4]'(by omega)) (Odd : Qraw[i+4]'(by omega)%2=1)
    (Slot : U[351-(i+4)]?.getD 0=
      ((Qraw[i+4]'(by omega)-60*4^(j+13+(i+4))+76250534*4^(i+4)+2)-4*4^(j+13+(i+4))-3)/2) :
    ((((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14)[i]?).getD 0 =
      2340267520*4^i+(Qraw[i+4]'(by omega)-64*4^(j+17+i))+2 := by
  have E := h452GapProtectedRead a b p x y z u s t U R LU Len Full i (by omega)
  rw [show 351-(i+4)=347-i by omega,List.getElem?_eq_getElem (by omega),Option.getD_some] at Slot
  exact h452GapActualProtected j i _ _ _ I J Q Odd Slot E

#print axioms h452GapActualPredonorSlots
#print axioms h452GapActualProtected
#print axioms h452GapProtectedSlotsRead
end BB6.H452
