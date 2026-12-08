import OrdinaryWeak
namespace BB6.H452
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def dTwoCheckVectorWeak : List Nat → Bool
  | [] => true
  | v::T => decide (56*4^T.length+2≤v ∧ v%2=0) && dTwoCheckVectorWeak T

theorem dTwoCheckVectorWeakSoundWeak (T : List Nat) (h : dTwoCheckVectorWeak T=true) :
    dTwoVectorGuardWeak T := by
  induction T with
  | nil => trivial
  | cons v T ih =>
    simp only [dTwoCheckVectorWeak,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1,ih h.2⟩

def DTwoArithmetic.checkWeak (p : DTwoArithmetic) : Bool :=
  decide (9≤p.tailWidths.length ∧ p.head%2=1 ∧ dTwoHeadCharge p.q≤p.head) &&
    dTwoCheckVectorWeak p.tailWidths

theorem DTwoArithmetic.next_soundWeak (p : DTwoArithmetic) (hc : p.checkWeak=true)
    (H : MacroAt p.time p.config) : MacroAt p.next.time p.next.config := by
  simp only [DTwoArithmetic.checkWeak,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨depth,odd,pay⟩,vec⟩ := hc
  have K := dTwoOrdinaryWidthsWeak p.head p.tailWidths depth
    (dTwoCheckVectorWeakSoundWeak _ vec) odd pay H
  have L (T : List Nat) : (dTwoDebitVector T).length=T.length := by
    induction T <;> simp [dTwoDebitVector, *]
  have scale : p.next.N=4*p.N := by
    unfold DTwoArithmetic.N DTwoArithmetic.q DTwoArithmetic.next
    simp only [List.length_cons,L]
    rw [show p.tailWidths.length+1-2=(p.tailWidths.length-2)+1 by omega,Nat.pow_succ]
    ac_rfl
  change MacroAt p.next.time (dTwoLogical p.next.N
    (1179136*p.q+4824759-1)
    (((p.head+2-dTwoHeadCharge p.q)::dTwoDebitVector p.tailWidths).map (fun v => v-1)))
  rw [scale]
  simp only [List.map_cons,dTwoDebitVectorStored]
  rw [show 1179136*p.q+4824759-1=1179136*p.q+4824758 by omega,
    show p.head+2-dTwoHeadCharge p.q-1=p.head+1-dTwoHeadCharge p.q by omega]
  exact K

/-- Executable certificate condition: fail at the first unmet guard
    rather than truncating width arithmetic into a false result. -/
def dTwoCheckedOrdinaryRunWeak : Nat → DTwoArithmetic → Option DTwoArithmetic
  | 0,p => some p
  | k+1,p => if p.checkWeak then dTwoCheckedOrdinaryRunWeak k p.next else none

theorem dTwoCheckedOrdinaryRunWeak_sound (k : Nat) (p r : DTwoArithmetic)
    (cert : dTwoCheckedOrdinaryRunWeak k p=some r) (H : MacroAt p.time p.config) :
    MacroAt r.time r.config := by
  induction k generalizing p with
  | zero =>
    have e : p=r := Option.some.inj cert
    exact e ▸ H
  | succ k ih =>
    cases hc : p.checkWeak
    · simp [dTwoCheckedOrdinaryRunWeak,hc] at cert
    · simp [dTwoCheckedOrdinaryRunWeak,hc] at cert
      exact ih p.next cert (p.next_soundWeak hc H)

#print axioms dTwoCheckedOrdinaryRunWeak_sound
end

end BB6.H452
