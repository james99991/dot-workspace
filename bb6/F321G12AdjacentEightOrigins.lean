import F321G12TwoFarAdjacentVal

set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem adjacentHighOnlySecond {old c t a d : Nat}
    (good : ∀ i<t, highBlockGood old c i)
    (out : run t (old,c)=some (a,d)) :
    d+3=(c+3)*2^t := by
  have E := highGuardBlock t old c good
  dsimp only at E
  rw [out] at E
  simp only [Option.some.injEq,Prod.mk.injEq] at E
  have L := Nat.mul_le_mul_left (c+3) (show 1≤2^t from Nat.pow_pos (by decide))
  rw [Nat.mul_one] at L
  omega

private theorem noResetPowerBand {h t c X : Nat}
    (hc : c=1 ∨ c=2) (lo : 5*2^h<4*X) (hi : X<2*2^h)
    (form : X=(c+3)*2^t) : False := by
  by_cases q : t+2≤h
  · have R := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q
    rw [Nat.pow_add] at R
    change 2^t*4≤2^h at R
    rcases hc with rfl|rfl <;> omega
  · have R := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) (show h≤t+1 by omega)
    rw [Nat.pow_succ] at R
    rcases hc with rfl|rfl <;> omega

private theorem farParentEightBand {a d b U h : Nat}
    (P0 : 4≤2^h) (lo : 5*2^h<8*U) (hi : 3*U<2*2^h)
    (form : b+2=4*U) (ab : b=4*a+6) (rd : d-3*a=2) :
    5*2^h<4*(d+3) ∧ d+3<2*2^h := by omega

/-- Neither a Far nor a Middle origin of this phase-two anchor
can be reached using only High moves from an authentic reset shape. -/
theorem nineG12AdjacentEightNoPureHighOrigin
    {h j i b v y p U W old c t a d : Nat}
    (hh : h=20892+32256*j)
    (dep : i+1=h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (e : 3*U+12289*W=8*2^h+60)
    (route : TwoFarSource b 2 i 0 8 v y)
    (hc : c=1 ∨ c=2) (even : old%2=0) (prev : CounterReach old c)
    (good : ∀ s<t, highBlockGood old c s)
    (out : run t (old,c)=some (a,d))
    (endStep : step a d=some (b,2)) : False := by
  obtain ⟨Uold,form,Um,lo,hi,direct⟩ :=
    nineG12OlderAdjacentEightNoDirectAncestor hh dep hu pFrom pm e route
  have P0 : 4≤2^h := Nat.pow_le_pow_right (by decide : 1≤(2:Nat))
    (show 2≤h by clear hu e pFrom route; omega)
  clear hu e pFrom route hh dep pm
  unfold step at endStep
  split at endStep
  · simp only [Option.some.injEq,Prod.mk.injEq] at endStep
    omega
  · split at endStep
    · contradiction
    · split at endStep
      · simp at endStep
      · split at endStep
        · simp only [Option.some.injEq,Prod.mk.injEq] at endStep
          obtain ⟨L,H⟩ := farParentEightBand P0 lo hi form endStep.1.symm endStep.2
          exact noResetPowerBand hc L H (adjacentHighOnlySecond good out)
        · split at endStep
          · rename_i evenGap
            simp only [Option.some.injEq,Prod.mk.injEq] at endStep
            have au : a+2=Uold := by omega
            have Uodd : Uold%2=1 := by omega
            have M : a+2≤d ∧ d≤3*a := by omega
            have DS := directNecessary (j:=0) prev hc even au Uodd good out
              (by intro j E; omega) (show run 0 (a,d)=some (a,d) from rfl) M
            exact direct ⟨old,c,t,d+3,prev,DS⟩
          · simp at endStep

#print axioms nineG12AdjacentEightNoPureHighOrigin
end BB6.F321
