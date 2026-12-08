import MixedShortPrefixUniform
namespace BB6.H452
set_option maxHeartbeats 1500000
theorem h452AgedShortPrefixTerminalMargin (e p : Nat) (ps P : List Nat)
    (H : h452UniformDeposit (dTwoShortWithResidual 42 ps.length) e P)
    (W : h452ShortUniformWrites 42 e p ps) :
    h452UniformDeposit 32 e (sweepOlderPrefix 10 (h452AgedShortPrefix p ps P)) :=
  h452UniformSpend 42 10 e _ (by decide) (h452AgedShortPrefixUniform 42 e p ps P H W) (by decide)

theorem h452CalibratedPeelPrefixMargin (e p : Nat) (ps P R cS : List Nat) (N : R≠[])
    (H : h452UniformDeposit (dTwoShortWithResidual 42 ps.length) e P)
    (W : h452ShortUniformWrites 42 e p ps)
    (C : cS=clockSweep 10 (agedShortChainResult p ps (P++R)).2.1) :
    h452UniformDeposit 32 e (cS.take (ps.length+P.length)) := by
  obtain ⟨S,NS,E⟩ := h452AgedShortPrefixIndependent p ps P R N
  rw [C,E,h452ClockSweepPrefix _ _ _ NS]
  have K (s : Nat) (V : List Nat) : (sweepOlderPrefix s V).length=V.length := by
    induction V generalizing s with
    | nil => rfl
    | cons h V ih=>simp only [sweepOlderPrefix,List.length_cons,ih]
  have L : (sweepOlderPrefix 10 (h452AgedShortPrefix p ps P)).length=ps.length+P.length := by
    rw [K,h452AgedShortPrefixLength]
  rw [←L,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  exact h452AgedShortPrefixTerminalMargin e p ps P H W


#print axioms h452CalibratedPeelPrefixMargin
end BB6.H452
