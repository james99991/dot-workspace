import F321ShortBlocks

namespace BB6.F321.PreparedWords
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem coverage10 : allCovered 10 []=true := by decide

theorem noShortBlockAfterAuthenticReset {w a d b e}
    (h : Terminal w b e) (l : w.length≤10)
    (r : CounterReach a d) (stepAtReset : step a d=some (b,e))
    (kind : a=d ∨ (a<d ∧ d≤3*a)) : False := by
  obtain ⟨phase,sh⟩ := resetImageShape stepAtReset kind
  exact noShortBlockFromListedReset coverage10 h l phase sh (.next r stepAtReset)

#print axioms coverage10
#print axioms noShortBlockAfterAuthenticReset
end BB6.F321.PreparedWords
