import F321G12TerminalFarOlderMiddle

set_option maxHeartbeats 600000
namespace BB6.F321

private theorem terminalGapThreeEqualNoPhase {h i c D : Nat}
    (even : h%2=0) (phase : c=1 ∨ c=2)
    (lo : 2*2^h<D) (hi : D<3*2^h)
    (form : D=(c+3)*2^i) (d3 : D%3=2) : False := by
  have imin : h≤i+1 := by
    by_cases H : i+2≤h
    · have M := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) H
      rw [Nat.pow_add] at M
      change 2^i*4≤2^h at M
      rcases phase with rfl|rfl <;> omega
    · omega
  have imax : i<h := by
    by_cases H : h≤i
    · have M := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) H
      rcases phase with rfl|rfl <;> omega
    · omega
  have dep : i+1=h := by omega
  have P : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  rw [form,Nat.mul_mod,powerTwoModThree,ite_eq_right (by omega : i%2≠0)] at d3
  rcases phase with rfl|rfl <;> omega

/-- At the older-Middle higher one-Far gap-three anchor, peel its
forced Equal and maximal Far tower. The odd source cannot have
been reached by a pure High history from phase one or two. -/
theorem terminalGapThreeEqualNoPureHigh {h b V Q : Nat}
    (hh : h%2=0) (big : 1000000*(h+1000)<2^h)
    (lo : 13*2^h<20*V) (hi : 3*V<2*2^h)
    (L : 25*Q+3*V=8*2^h+33)
    (mass : b+h+14=V+8*Q)
    (b24 : b%24=8) (R : CounterReach b 1) :
    ∃ a k U p d : Nat,
      CounterReach a a ∧ b=2*a+4 ∧ a+2=4^(k+1)*U ∧ U%2=1 ∧
      CounterReach p d ∧ p+2=U ∧
      (∀ {old phase i : Nat}, (phase=1 ∨ phase=2) →
        HFBlockReal (.high i) (old,phase) (p,d) → False) := by
  obtain ⟨a,A,B⟩ := phaseOneEightForcesEqual R b24
  have wide : 129*2^h<100*(a+2) ∧ 100*(a+2)<131*2^h := by omega
  have ae : a%2=0 := by omega
  have ap : 2<a := by omega
  obtain ⟨k,q,_,P⟩ := authenticEvenSecondValuation A ae
  let U := 2*q+1
  obtain ⟨p,d,F,Px,M⟩ := peelFarTower (k+1) A ap ae P
  have pos : 1≤U := by dsimp [U]; omega
  have UL : 4*U≤a+2 := by
    have H := Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) (show 1≤k+1 by omega)
    have G := Nat.mul_le_mul_right U H
    rw [←P] at G
    exact G
  have K : k+1<h := by
    by_cases bad : h≤k+1
    · have H := Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) bad
      have E := Nat.le_mul_of_pos_right (4^(k+1)) pos
      rw [←P] at E
      -- Use a strict extra factor of two at every positive h.
      have hp : h=1+(h-1) := by
        by_cases zero : h=0
        · subst h
          change 1000000*(0+1000)<1 at big
          omega
        · omega
      have Z : 2*2^h≤4^h := by
        conv => lhs; rhs; rw [hp]
        conv => rhs; rw [hp]
        rw [Nat.pow_add,Nat.pow_add]
        have F := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by decide : (2:Nat)≤4) (h-1))
        simpa only [←Nat.mul_assoc] using F
      omega
    · omega
  have pol := authenticCounterPolarity F
  unfold CounterPolarity at pol
  have Dlo : 2*2^h<d+3 := by dsimp [U] at Px UL; omega
  have Dhi : d+3<3*2^h := by omega
  have D3 : (d+3)%3=2 := by omega
  refine ⟨a,k,U,p,d,A,B,P,by dsimp [U]; omega,F,Px,?_⟩
  intro old c i phase E
  have D := (hfHighBlockEdges E).2
  change d+3=2^i*(c+3) at D
  rw [Nat.mul_comm] at D
  exact terminalGapThreeEqualNoPhase hh phase Dlo Dhi D D3

#print axioms terminalGapThreeEqualNoPureHigh
/-- Lift the Equal/old-Far obstruction from its arithmetic
interface to the exact guarded higher one-Far route. The input
window and phase residues come from the terminal-Far older
Middle ledger. -/
theorem terminalGapThreeOlderMiddleNoPureHigh {h x y b i : Nat} {s : Nat×Nat}
    (hh : h%24=12) (big : 1000000*(h+1000)<2^h)
    (lo : 13*2^h<20*(x+2)) (hi : 3*(x+2)<2*2^h)
    (V24 : (x+2)%24=18) (X3 : (y+3)%3=1)
    (B : CounterReach b 1)
    (dep : i+1=h) (H : HFBlockReal (.high i) (b,1) s)
    (R : HFReverseRun [.high 3,.far 1] (x,y) s) :
    ∃ a k U p d : Nat,
      CounterReach a a ∧ b=2*a+4 ∧ a+2=4^(k+1)*U ∧ U%2=1 ∧
      CounterReach p d ∧ p+2=U ∧
      (∀ {old phase i : Nat}, (phase=1 ∨ phase=2) →
        HFBlockReal (.high i) (old,phase) (p,d) → False) := by
  obtain ⟨Q,_,P,L⟩ := hfTerminalHighLedger R
  change y+3=8*Q at P
  change 25*Q+3*(x+2)=4*hfD s+33 at L
  have D := (hfHighBlockEdges H).2
  change hfD s=2^i*4 at D
  have pe : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  have DP : 4*hfD s=8*2^h := by
    rw [D,pe]
    calc
      4*(2^i*4) = (4*4)*2^i := by ac_rfl
      _ = (8*2)*2^i := rfl
      _ = 8*(2^i*2) := by ac_rfl
  rw [DP] at L
  have M := (hfReverseFoldSound R).1
  change hfSum s+9=x+y+5 at M
  have N := (hfHighBlockEdges H).1
  change b+1+5+i=hfSum s at N
  have mass : b+1+i+3+11=(x+2)+(y+3) := by omega
  have b24 := olderMiddleHigherGapSourceResidues dep hh (Or.inl rfl : (3:Nat)=3 ∨ 3=5)
    V24 X3 (show y+3=2^3*Q by exact P) mass
  have even : h%2=0 := by omega
  have m : b+h+14=(x+2)+8*Q := by omega
  exact terminalGapThreeEqualNoPureHigh even big lo hi L m (by omega) B

#print axioms terminalGapThreeOlderMiddleNoPureHigh
end BB6.F321
