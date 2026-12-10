import H452SymbolicContextReplay
namespace BB6.H452.Symbolic

/-- Extending the left context of a successful accelerated B step
changes only the untouched suffix of its result. -/
theorem core_addLeftContext (u : SL) {s t : SymConfig} {k : Nat}
    (H : core s=some (k,t)) :
    core (addLeftContext u s)=some (k,addLeftContext u t) := by
  unfold core at H
  split at H
  · simp only [addLeftContext,List.cons_append]
    rw [core]
    have J := congrArg (Option.map (fun p : Nat × SymConfig => (p.1,addLeftContext u p.2))) H
    rw [← coreFinish_addLeftContext] at J
    simpa only [addLeftContext,List.cons_append,Option.map_some] using J
  · simp only [addLeftContext,List.cons_append]
    rw [core]
    have J := congrArg (Option.map (fun p : Nat × SymConfig => (p.1,addLeftContext u p.2))) H
    rw [← coreFinish_addLeftContext] at J
    simpa only [addLeftContext,List.cons_append,Option.map_some] using J
  · contradiction

#print axioms core_addLeftContext
end BB6.H452.Symbolic
