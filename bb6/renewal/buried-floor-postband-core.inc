section
set_option maxHeartbeats 600000
private theorem h452CorePackAppend (A R : List Nat) :
    corePack (A++R)=corePack A++corePack R := by
  induction A with
  | nil => rfl
  | cons c A ih => simp only [List.cons_append,corePack,ih]

theorem bH452MixedShortPrefix {n : Nat} (a p u spent after k : Nat) (P Q R : List Nat)
    (T : List (TokL × Nat))
    (NR : R≠[])
    (B : ClockBudget 2 ((p::P)++clockSweep spent R))
    (E : dTwoFloorDepositSweep 2 (p::P)=u::Q)
    (A : spent+2*4^(p::P).length=after) (K : P.length=k)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,a)::T,
      (.O,0)::(.Z,0)::(.O,0)::(.W,p)::(corePack P++corePack (clockSweep spent R))⟩) :
    MacroAt (n+shortCount (R.length+k))
      ⟨.mBR,(.O,1)::(.W,a+1)::T,(.W,u+1)::(corePack Q++corePack (clockSweep after R))⟩ := by
  have B' : ClockBudget 2 (p::(P++clockSweep spent R)) := B
  have H' : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,a)::T,
      oddRelayFeed (p::(P++clockSweep spent R))⟩ := by
    simpa only [oddRelayFeed,h452CorePackAppend] using H
  have C := bBuriedFloorShortCore a p (P++clockSweep spent R) T B' H'
  have NR' : clockSweep spent R≠[] := by
    intro Z
    have L := clockSweep_length spent R
    rw [Z] at L
    exact NR (List.length_eq_zero_iff.mp L.symm)
  have D : clockSweep 2 (p::(P++clockSweep spent R))=(u::Q)++clockSweep after R := by
    rw [←List.cons_append,dTwoFloorSweepPrefix _ _ _ NR',E,clockSweep_add,A]
  have L : (P++clockSweep spent R).length=R.length+k := by
    rw [List.length_append,clockSweep_length,K,Nat.add_comm]
  rw [D,L] at C
  simpa only [List.cons_append,dTwoBuriedCoreOutput,h452CorePackAppend] using C

theorem bH452MixedTallPrefix {n : Nat} (a p u spent after k : Nat) (P Q R : List Nat)
    (T : List (TokL × Nat))
    (NR : R≠[])
    (B : ClockBudget 4 ((p::P)++clockSweep spent R))
    (E : dTwoFloorDepositSweep 4 (p::P)=u::Q)
    (A : spent+4*4^(p::P).length=after) (K : P.length=k)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
      (.O,0)::(.Z,0)::(.O,0)::(.W,p)::(corePack P++corePack (clockSweep spent R))⟩) :
    MacroAt (n+coreCount (R.length+k))
      ⟨.mBR,(.O,1)::(.W,a+1)::T,(.W,u+1)::(corePack Q++corePack (clockSweep after R))⟩ := by
  have B' : ClockBudget 4 (p::(P++clockSweep spent R)) := B
  have H' : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
      oddRelayFeed (p::(P++clockSweep spent R))⟩ := by
    simpa only [oddRelayFeed,h452CorePackAppend] using H
  have C := bBuriedFloorTallCore a p (P++clockSweep spent R) T B' H'
  have NR' : clockSweep spent R≠[] := by
    intro Z
    have L := clockSweep_length spent R
    rw [Z] at L
    exact NR (List.length_eq_zero_iff.mp L.symm)
  have D : clockSweep 4 (p::(P++clockSweep spent R))=(u::Q)++clockSweep after R := by
    rw [←List.cons_append,dTwoFloorSweepPrefix _ _ _ NR',E,clockSweep_add,A]
  have L : (P++clockSweep spent R).length=R.length+k := by
    rw [List.length_append,clockSweep_length,K,Nat.add_comm]
  rw [D,L] at C
  simpa only [List.cons_append,dTwoBuriedCoreOutput,h452CorePackAppend] using C

#print axioms bH452MixedShortPrefix
#print axioms bH452MixedTallPrefix
end

section
/-- Generic affine proofs keep the long certificate independent
of a tactic's treatment of large closed arithmetic. -/
theorem h452MixedDepositRail (q c x : Nat) (O : c%2=1) (B : q+1≤c) :
    (2*x+c)%2=1 ∧ q+1≤2*x+c := by omega

theorem h452MixedAffineSub (x v q u : Nat) (E : q+u=v) :
    2*x+v-q=2*x+u := by omega

#print axioms h452MixedDepositRail
#print axioms h452MixedAffineSub
end

section
/-- Reduce one explicit rail without unfolding the downstream
weighted arithmetic in the kernel. -/
theorem h452MixedDepositBudgetCons (q k w : Nat) (P : List Nat)
    (E : 4*q=k) (O : w%2=1 ∧ q+1≤w) (B : dTwoFloorDepositBudget k P) :
    dTwoFloorDepositBudget q (w::P) :=
  ⟨O.1,O.2,E.symm ▸ B⟩

theorem h452MixedDepositSweepCons (q k w u : Nat) (P Q : List Nat)
    (E : 4*q=k) (W : w-q=u) (B : dTwoFloorDepositSweep k P=Q) :
    dTwoFloorDepositSweep q (w::P)=u::Q := by
  change (w-q)::dTwoFloorDepositSweep (4*q) P=u::Q
  rw [E,W,B]

#print axioms h452MixedDepositBudgetCons
#print axioms h452MixedDepositSweepCons
end
