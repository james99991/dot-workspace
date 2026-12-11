import F321HFReverseBits
import F321HFReverseMassBudget

namespace BB6.F321

private theorem hfEvenWidthKeepsOdd (l : HFReverseLedger) (b : HFBlock)
    (even : l.delta%2=0) (odd : l.alpha%2=1) :
    (hfReversePush l b).delta%2=0 ∧ (hfReversePush l b).alpha%2=1 := by
  cases b with
  | high n =>
    change (2^n*l.delta)%2=0 ∧ l.alpha%2=1
    exact ⟨by rw [Nat.mul_mod,even,Nat.mul_zero,Nat.zero_mod],odd⟩
  | far n =>
    change (4^n*l.delta)%2=0 ∧ (l.alpha+l.delta*(4^n-1))%2=1
    exact ⟨by rw [Nat.mul_mod,even,Nat.mul_zero,Nat.zero_mod],
      by rw [Nat.add_mod l.alpha (l.delta*(4^n-1)),Nat.mul_mod l.delta,odd,even,
        Nat.zero_mul,Nat.zero_mod,Nat.add_zero]⟩

private theorem hfEvenWidthOddFold (bs : List HFBlock) (l : HFReverseLedger)
    (even : l.delta%2=0) (odd : l.alpha%2=1) :
    (bs.foldl hfReversePush l).delta%2=0 ∧ (bs.foldl hfReversePush l).alpha%2=1 := by
  induction bs generalizing l with
  | nil => exact ⟨even,odd⟩
  | cons a rest ih =>
    rw [List.foldl_cons]
    obtain ⟨ed,oa⟩ := hfEvenWidthKeepsOdd l a even odd
    exact ih _ ed oa

theorem hfAlphaOddFromFirstReverseFar {m : Nat} {rest : List HFBlock}
    (mp : 0<m) :
    (hfReverseFold (.far m::rest)).alpha%2=1 := by
  unfold hfReverseFold
  rw [List.foldl_cons]
  have F : 4^m%2=0 := by
    have mE : m=(m-1)+1 := by omega
    rw [mE,Nat.pow_succ,Nat.mul_mod]
    simp
  have E : (hfReversePush hfReverseSeed (.far m)).delta%2=0 := by
    simpa [hfReversePush,hfReverseSeed] using F
  have O : (hfReversePush hfReverseSeed (.far m)).alpha%2=1 := by
    simp only [hfReversePush,hfReverseSeed,Nat.one_mul,Nat.zero_add]
    have Q : 1≤4^m := Nat.pow_pos (by decide)
    omega
  exact (hfEvenWidthOddFold rest _ E O).2

/-- In a canonical word with a terminal High block, its generated
base L is odd as well as a positive multiple of three. -/
theorem hfCanonicalTerminalBaseOdd {g : Nat} {inner : List HFBlock}
    (canonical : HFBackGroups (.high g::inner) false) :
    (hfReverseFold inner).alpha%2=1 := by
  cases canonical with
  | high _ tail =>
    cases tail with
    | single pos => exact hfAlphaOddFromFirstReverseFar pos
    | far pos _ => exact hfAlphaOddFromFirstReverseFar pos

#print axioms hfCanonicalTerminalBaseOdd
end BB6.F321
