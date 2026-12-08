section
/-- Once a terminal packet has the computed inherited suffix and
a paid right vector, the existing redistribution reaches the first
ordinary peel. Its reverse guard uses only spare old-tail reserve. -/
theorem bBuriedFloorTerminalIntoRestart {n : Nat}
    (p u c : Nat) (ps P R S : List Nat)
    (L : 3≤R.length) (LP : P.length=15)
    (B : ClockBudget 0 (c::S))
    (BT : ClockBudget 2
      (clockSweep (1122497440+dTwoShortWithResidual 10 ps.length*4^15) R))
    (E : clockSweep 10 (agedShortChainResult p ps (P++clockSweep 1122497440 R)).2.1=c::S)
    (H : MacroAt n ⟨.mBR,[(.O,1),(.W,2*u+1),(.Z,0),(.W,0),(.Z,0),(.O,0)],
                 (.W,c+1)::corePack S⟩) :
    ∃ (x y z : Nat) (T : List Nat),
      MacroAt (n+(7*(c::S).length+226))
        ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*y+1)::(.O,0)::(.W,2*z)::
          (.Z,1)::passWidthStack (T++[2*u+1]) [(.W,1),(.O,1)],
          [(.O,0),(.Z,0),(.O,0),(.W,2*x+1),(.O,1),(.W,9)]⟩ := by
  have N : R≠[] := by intro Z; simp [Z] at L
  have ET := dTwoFloorTerminalOldTail p ps P R N LP
  dsimp only at ET
  rw [E] at ET
  obtain ⟨x,y,z,T,Q⟩ := dTwoFloorTerminalReverse (c::S) R (ps.length+15) _ L
    (by omega) ET (by rwa [ET])
  exact ⟨x,y,z,T,(bAgedTerminalRedistributeRestart u c x y z S T B Q H).2⟩

#print axioms bBuriedFloorTerminalIntoRestart
end
