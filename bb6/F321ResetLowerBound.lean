import F321LastReset
import F321ShortCoverage

namespace BB6.F321.PreparedWords

/-- This is unconditional about the authentic counter seed:
any terminal event needs at least eleven H/F moves after its
last Equal or Middle reset. It is not a verdict on whether such
a longer suffix ever occurs. -/
theorem everyAuthenticStopHasAtLeast11 {e : Nat} (r : CounterReach (e+1) e) :
    ∃ x y a d w, CounterReach x y ∧ IsReset x y ∧
      step x y=some (a,d) ∧ 11≤w.length ∧ Trail w a d (e+1) e :=
  everyAuthenticStopHasLongSuffix coverage10 r

#print axioms everyAuthenticStopHasAtLeast11
end BB6.F321.PreparedWords
