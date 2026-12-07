
private theorem clockQuietJoin {Q : List (TokL × Nat)} {n k k2 : Nat}
    (h : ClockQuiet Q n k) (h2 : ClockQuiet Q (n+k) k2) : ClockQuiet Q n (k+k2) := by
  intro i hi s hs
  by_cases hk : i≤k
  · exact h i hk s hs
  · have ht : (n+k)+(i-k)=n+i := by omega
    exact h2 (i-k) (by omega) s (ht.symm ▸ hs)
