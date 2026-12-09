import H452NextLateBankTied
import H452MarkedBankArithmetic
import H452WeakOrdinaryPrepay

namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem bankTurnPass (A : List Nat) (Tail : List (TokL × Nat)) :
    h452LateWideTurnStack A Tail=passWidthStack (A.map (fun v => 2*v+1)) Tail := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change (.W,2*a+1)::(.Z,1)::h452LateWideTurnStack A Tail =
      (.W,2*a+1)::(.Z,1)::passWidthStack (A.map (fun v => 2*v+1)) Tail
    rw [ih]

private theorem bankPhysicalPass (A : List Nat) :
    h452StoredPhysicalWidths (passWidthStack A passBase)=A.map (·+1)++[2] := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change (a+1)::h452StoredPhysicalWidths (passWidthStack A passBase) =
      (a+1)::(A.map (·+1)++[2])
    rw [ih]

private theorem bankRawEq (j : Nat) :
    h452MarkedPenultWidth j=MarkedBankArithmetic.h452MarkedPenultWidth j := rfl

theorem h452MarkedDefinedPrice (j : Nat) (J : 17≤j) :
    14*146*4^(j+363)+2≤h452MarkedPenultWidth j ∧
      h452MarkedPenultWidth j<14*147*4^(j+363)+2 := by
  rw [bankRawEq]
  exact MarkedBankArithmetic.h452MarkedPenultChargeExact j J

private theorem bankOrdinaryCheckNo147 (j : Nat) (J : 17≤j) (p : DTwoArithmetic)
    (L : p.tailWidths.length=j+363)
    (W : p.tailWidths[0]?=some (h452MarkedPenultWidth j)) :
    dTwoCheckedOrdinaryRunWeak 147 p=none := by
  cases E : dTwoCheckedOrdinaryRunWeak 147 p with
  | none => rfl
  | some z =>
    have H := ((h452WeakOrdinaryPrepaidIff 146 p (by decide)).mp ⟨z,E⟩).2.2.2.2
    cases C : p.tailWidths with
    | nil => simp [C] at W
    | cons w T =>
      have P : w=h452MarkedPenultWidth j := by simpa [C] using W
      have N : T.length+1=j+363 := by simpa [C] using L
      have A : 56*147*4^T.length+2≤w := by rw [C] at H; exact H.1.1
      have B := (h452MarkedDefinedPrice j J).2
      have D : 14*147*4^(j+363)=56*147*4^T.length := by
        rw [←N,Nat.pow_succ]
        calc
          _ = (14*4)*147*4^T.length := by ac_rfl
          _ = _ := rfl
      rw [D] at B
      omega

/-- Turn the exact mark-donor readout into a weak ordinary input.
The first inherited width makes a 147-return weak ordinary
certificate impossible. It does not show the first 146 pay in full. -/
theorem h452MarkedReadoutOrdinaryLimit (j m h : Nat) (T : List (TokL × Nat))
    (Y : H452Normalize33Tape) (W : List Nat) (u v w : Nat)
    (J : 17≤j) (WL : W.length=j-2) (RLen : Y.R.length+1=363)
    (Rd : H452LateDonorReadout Y W u v w h T)
    (F : (h452StoredPhysicalWidths ((.O,2)::(.W,2*h)::T))[1]?=some (h452MarkedPenultWidth j))
    (At : MacroAt m ⟨.mEL,(.O,2)::(.W,2*h)::T,
      [(.W,1),(.O,1),(.W,4^(j+366)-1),(.O,1),(.W,9)]⟩) :
    ∃ p : DTwoArithmetic, p.time=m ∧ MacroAt p.time p.config ∧
      p.tailWidths.length=j+363 ∧ p.tailWidths[0]?=some (h452MarkedPenultWidth j) ∧
      dTwoCheckedOrdinaryRunWeak 147 p=none := by
  let V := h452LateDonorOutColumns Y W++[u-96,v-24,w-6]
  let p : DTwoArithmetic := ⟨m,2*h+1,V.map (fun z => 2*z+2)⟩
  have OL : (h452LateDonorOutColumns Y W).length=W.length+Y.R.length := by
    have Len (a b c d : Nat) (A : List Nat) : (h452Normalize33Writes a b c d A).length=A.length := by
      induction A generalizing a b c d with
      | nil => rfl
      | cons h A ih => simp only [h452Normalize33Writes,List.length_cons,ih]
    simp only [h452LateDonorOutColumns,h452LateDebitWithCreditLength,List.length_drop,List.length_map,
      List.length_reverse,List.length_append,clockSweep_length,h452SweepOlderPrefixLength,h452LateAgeLength,
      Len,List.length_cons]
    omega
  have LV : V.length=j+363 := by simp only [V,List.length_append,List.length_cons,List.length_nil,OL]; omega
  have LP : p.tailWidths.length=j+363 := by simpa only [p,List.length_map] using LV
  have DL : (h452Normalize33Writes Y.a Y.b Y.c Y.d W).reverse.length=W.length := by
    have H (a b c d : Nat) (A : List Nat) : (h452Normalize33Writes a b c d A).length=A.length := by
      induction A generalizing a b c d with
      | nil => rfl
      | cons h A ih => simp only [h452Normalize33Writes,List.length_cons,ih]
    simp only [List.length_reverse,H]
  have RT : T=(.Z,1)::h452LateWideTurnStack (h452LateDonorOutColumns Y W++[u-96,v-24])
      [(.W,2*(w-6)+1),(.Z,1),(.W,1),(.O,1)] := by
    simpa only [h452LateDonorOutColumns,DL] using Rd.2
  have TT : T=(.Z,1)::passWidthStack (V.map (fun x => 2*x+1)) passBase := by
    rw [RT,←bankTurnPass]
    simp only [V,h452LateWideTurnStack,List.append_assoc,List.foldr_append,List.foldr_cons,List.foldr_nil,passBase]
  have NP : p.N=4^(j+366) := by
    unfold DTwoArithmetic.N DTwoArithmetic.q
    rw [LP,show (1024:Nat)=4^5 by decide,←Nat.pow_add,
      show 5+(j+363-2)=j+366 by omega]
  have M : p.tailWidths.map (fun x => x-1)=V.map (fun x => 2*x+1) := by
    simp only [p,List.map_map,Function.comp_def,show ∀ x : Nat, 2*x+2-1=2*x+1 by intro; omega]
  have PT : MacroAt p.time p.config := by
    unfold DTwoArithmetic.config dTwoLogical
    rw [NP,M,←TT]
    simpa only [p,show 2*h+1-1=2*h by omega] using At
  have H' : (h452StoredPhysicalWidths ((.O,2)::(.W,2*h)::T)) =
      (2*h+1)::(p.tailWidths++[2]) := by
    rw [TT]
    change (2*h+1)::h452StoredPhysicalWidths (passWidthStack (V.map (fun x => 2*x+1)) passBase)=_
    rw [bankPhysicalPass,List.map_map]
    rfl
  have N0 : 0<p.tailWidths.length := by omega
  rw [H',List.getElem?_cons_succ,List.getElem?_append_left N0] at F
  exact ⟨p,rfl,PT,LP,F,bankOrdinaryCheckNo147 j J p LP F⟩

#print axioms h452MarkedDefinedPrice
#print axioms h452MarkedReadoutOrdinaryLimit
end BB6.H452
