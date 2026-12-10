import H452OrdinaryForecast
namespace BB6.H452

/-- All reserve quotients after a checked ordinary span. The new
bank is determined by age; the old bank is updated by one uniform
subtraction. This is a geometric rescaling invariant for ordinary
steps, not a result about the intervening repair branches. -/
theorem h452FreshOrdinaryOutput (n : Nat) (p r : DTwoArithmetic)
    (H : H452FreshDonorShape p) (Run : dTwoCheckedOrdinaryRunWeak n p=some r) :
    dTwoReserveVector r.tailWidths =
      (List.range n).map (fun i => 3909-14*i) ++
      (dTwoReserveVector p.tailWidths).map (fun v => v-14*n) := by
  induction n generalizing p with
  | zero =>
    have E : p=r := Option.some.inj Run
    subst r
    simp
  | succ n ih =>
    cases G : p.checkWeak with
    | false => simp [dTwoCheckedOrdinaryRunWeak,G] at Run
    | true =>
      simp only [dTwoCheckedOrdinaryRunWeak,G,ite_true] at Run
      rw [ih p.next (h452FreshDonorShapeNext p H G) Run,h452FreshDonorQuotientNext p H G]
      rw [List.range_succ]
      simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append,List.map_map]
      congr 2
      apply List.map_congr_left
      intro v _
      change v-14-14*n=v-14*(n+1)
      omega

#print axioms h452FreshOrdinaryOutput
end BB6.H452
