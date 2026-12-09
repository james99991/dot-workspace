import H452MarkedFullOrdinary
import H452OrdinaryOffsetReadout

namespace BB6.H452
set_option maxHeartbeats 0

/-- Each of the 15 exposed widths keeps its source-based lower bound
less the exact debit of the checked ordinary span. The relation is
on the same donor tape, not on a prepared replacement packet. -/
theorem h452ExposedFloorAfterOrdinary (j n : Nat)
    (P Q U : List Nat) (T : List (TokL × Nat)) (p r : DTwoArithmetic)
    (Len : p.tailWidths.length = j+363)
    (Shape : h452StoredPhysicalWidths T = (p.head::p.tailWidths)++[2])
    (Expo : H452MarkedExposedPhysicalRead j U T)
    (Lower : H452StripRawExposedLower j P Q U)
    (Run : dTwoCheckedOrdinaryRunWeak n p = some r)
    (i : Nat) (I : i<15) :
    let d := j+1+i
    d < r.tailWidths.length ∧
    h452LateExposedPhysicalFloor j P Q i - n*(56*4^d) ≤ r.tailWidths.reverse[d]?.getD 0 := by
  let d := j+1+i
  have K : d < p.tailWidths.length := by dsimp [d]; omega
  have L : (h452StoredPhysicalWidths T).length = j+365 := by
    rw [Shape]
    simp only [List.length_append,List.length_cons,List.length_nil,Len]
  have Pos : (d+1)+(362-i)+1 = (h452StoredPhysicalWidths T).length := by
    rw [L]
    dsimp [d]
    omega
  have X := (List.getElem?_reverse' Pos).trans (Expo i I)
  rw [Shape,h452BankPhysicalAtRight p.head p.tailWidths d K] at X
  have X0 := congrArg (fun z : Option Nat => z.getD 0) X
  have B := Lower i I
  change h452LateExposedLowerRaw j P Q i ≤ 2*U[364-i]?.getD 0+2 at B
  have F : h452LateExposedPhysicalFloor j P Q i ≤ p.tailWidths.reverse[d]?.getD 0 := by
    simp only [Option.getD_some] at X0
    rw [X0]
    unfold h452LateExposedPhysicalFloor
    exact Nat.sub_le_sub_right (by omega) _
  obtain ⟨R,Y⟩ := h452OrdinaryRetainedRunExact n p r Run d K
  change d < r.tailWidths.length ∧ h452LateExposedPhysicalFloor j P Q i - n*(56*4^d) ≤ r.tailWidths.reverse[d]?.getD 0
  exact ⟨R,by omega⟩

private theorem exposedHeadFunding (Q w : Nat) (Q0 : 1≤Q) (B : 3000000*Q≤w) :
    dTwoHeadCharge (4*Q)≤w ∧ 56*145*(64*Q)+2≤w+2-dTwoHeadCharge (4*Q) := by
  unfold dTwoHeadCharge
  omega

theorem h452RichDonorOrdinary146WithShape (j m h : Nat) (T : List (TokL × Nat))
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
      r.N=4^(j+512) ∧ r.checkWeak=false ∧
      h452StoredPhysicalWidths ((.O,2)::(.W,2*h)::T) = (p.head::p.tailWidths)++[2] := by
  obtain ⟨p,Time,Start,Len,HP,Even,Widths⟩ :=
    h452MarkedReadoutArithmetic j m h T Y W u v w J WL RLen Rd At
  let Q : Nat := 4^(j+360)
  have Qp : 1≤Q := Nat.one_le_pow _ _ (by decide)
  have Pq : p.q=4*Q := by
    unfold DTwoArithmetic.q
    rw [Len,show j+363-2=(j+360)+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have Pow : (4:Nat)^p.tailWidths.length=64*Q := by
    rw [Len,show j+363=(j+360)+3 by omega,Nat.pow_add,show (4:Nat)^3=64 by decide,Nat.mul_comm]
  have H := exposedHeadFunding Q p.head Qp (HP.symm ▸ Head)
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
  exact ⟨p,r,Time,Start,Len,N,Cap,Run,dTwoCheckedOrdinaryRunWeak_sound 146 p r Run Start,NR,Fail,Widths⟩

#print axioms h452RichDonorOrdinary146WithShape
#print axioms h452ExposedFloorAfterOrdinary
end BB6.H452
