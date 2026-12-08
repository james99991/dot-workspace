section

/-- Fixed bias measured in the repeated shallow-depletion corridor. -/
def dTwoShallowDeficit : Nat := 15250102*4^280+22

/-- A width of 4D−δ passes the full ordinary debit but fails
the stronger f=28 guard. The putative ordinary return leaves exactly
D/2−δ, already below the next first-arc guard at the same coordinate.
This proves the arithmetic trigger, not that the weaker sweep succeeds. -/
theorem dTwoShallowTriggerArithmetic (D δ w : Nat)
    (Q : D%4=0) (H : δ+2≤D/2) (W : w+δ=4*D) :
    7*D/2+2≤w ∧
    4*w<19*D+8 ∧
    (w-7*D/2)+δ=D/2 ∧
    w-7*D/2<D+2 := by omega

/-- In the studied geometric shape, old left word 2 becomes word 3
and retains its debit scale when the regular return adds one word. -/
theorem dTwoShallowTriggerScale (N : Nat) :
    4*N/4^4=N/4^3 := by omega

#print axioms dTwoShallowTriggerArithmetic
#print axioms dTwoShallowTriggerScale
end
