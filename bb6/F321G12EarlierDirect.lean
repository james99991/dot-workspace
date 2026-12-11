import F321G12OlderHighCut

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem g12MiddleFirstRes {h j p v U Y : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Y)
    (mid : p=4*v+6) : (v+2)%16=8 := by
  have H := nineUres hh hu
  clear hu
  omega

private theorem olderFarOneWindow {h c n Z : Nat}
    (he : h%2=0) (hc : c=1 ∨ c=2)
    (shape : Z=(c+3)*2^n) (lo : 2^h<Z) (hi : 2*Z<5*2^h)
    (phase : Z%3=1) : False := by
  rcases hc with rfl|rfl
  · change Z=4*2^n at shape
    have Q := phase
    rw [shape,Nat.mul_mod,powerTwoModThree] at Q
    have e : n%2=0 := by
      by_cases m : n%2=0
      · exact m
      · simp [m] at Q
    by_cases small : n+2≤h
    · have P := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) small
      rw [Nat.pow_add] at P
      change 2^n*4≤2^h at P
      omega
    · have large : h≤n := by omega
      have P := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) large
      omega
  · change Z=5*2^n at shape
    have Q := phase
    rw [shape,Nat.mul_mod,powerTwoModThree] at Q
    have e : n%2=1 := by
      by_cases m : n%2=0
      · simp [m] at Q
      · omega
    by_cases small : n+3≤h
    · have P := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) small
      rw [Nat.pow_add] at P
      change 2^n*8≤2^h at P
      omega
    · have large : h≤n+1 := by omega
      have P := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) large
      rw [Nat.pow_succ] at P
      omega


private theorem olderFarOneBand {P v a d y W h : Nat}
    (big : 1000*(h+1000)<P)
    (wSmall : 1000*W<P)
    (mass : 12*v+W+3*h+27=8*P)
    (vf : v=4*a+6) (df : d+3=y+3+3*a)
    (mid : v<y ∧ y≤3*v) :
    P<d+3 ∧ 2*(d+3)<5*P := by
  have B : 5*P<8*v := by omega
  have C : 3*v<2*P := by omega
  exact ⟨by omega,by omega⟩

/-- At g=12, an earlier interval with all Highs before all
Fars can reach the Middle only with zero Far moves. The
first shifted counter has exact valuation 3, so at most one
Far can fit; the one-Far band contains no correct phase power. -/
theorem nineG12EarlierDirectFarCount {h j p b c n t a d v y U Y : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Y)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (eq : 3*U+12289*Y=8*2^h+60)
    (hc : c=1 ∨ c=2)
    (older : CounterReach v y)
    (hg : ∀ i<n, highBlockGood b c i) (runH : run n (b,c)=some (a,d))
    (fg : ∀ i<t, farBlockGood a d i) (runF : run t (a,d)=some (v,y)) :
    t=0 := by
  have N := g12MiddleFirstRes hh hu pFrom mid.1
  have R := nineG12PhaseOneMod24 hh hu pFrom eq
  have V6 : v%6=0 := by clear hu eq pFrom; omega
  have pol := authenticCounterPolarity older
  unfold CounterPolarity at pol
  have Yphase : y%3=1 := by clear hu eq pFrom; omega
  have mass := nineG12MiddleMass pFrom mid.1 eq
  have hmin : 32≤h := by clear hu eq pFrom; omega
  have pow := powerDominates hmin
  have wy : 12289*Y≤8*2^h+60 := by clear hu pFrom; omega
  have Wsmall : 1000*Y<2^h := by clear hu eq pFrom; omega
  clear hu eq pFrom
  have Fy := farGuardBlock t a d fg
  dsimp only at Fy
  rw [runF] at Fy
  simp only [Option.some.injEq,Prod.mk.injEq] at Fy
  have Pr : v+2=(a+2)*4^t := by
    have P := Nat.mul_le_mul_left (a+2) (show 1≤4^t from Nat.pow_pos (by decide))
    simp only [Nat.mul_one] at P
    omega
  have one : t≤1 := by
    by_cases H : 2≤t
    · have E : t=2+(t-2) := by omega
      have Q : 4^t=16*4^(t-2) := by
        calc
          _ = 4^(2+(t-2)) := congrArg (fun q : Nat => (4:Nat)^q) E
          _ = _ := by rw [Nat.pow_add] <;> rfl
      rw [Q,←Nat.mul_assoc,Nat.mul_comm (a+2) 16,Nat.mul_assoc] at Pr
      rw [Pr,Nat.mul_mod_right] at N
      contradiction
    · omega
  by_cases z : t=0
  · exact z
  · have et : t=1 := by omega
    simp only [et,Nat.pow_one] at Pr
    have V : v=4*a+6 := by omega
    have Yy : y+3+3*a=d+3 := by
      simp only [et,Nat.pow_one] at Fy
      rw [←Pr] at Fy
      omega
    have dPhase : (d+3)%3=1 := by omega
    have Hy := highGuardBlock n b c hg
    dsimp only at Hy
    rw [runH] at Hy
    simp only [Option.some.injEq,Prod.mk.injEq] at Hy
    have Zn : d+3=(c+3)*2^n := by
      have P := Nat.mul_le_mul_left (c+3) (show 1≤2^n from Nat.pow_pos (by decide))
      simp only [Nat.mul_one] at P
      omega

    obtain ⟨lo,hi⟩ := olderFarOneBand pow Wsmall mass V Yy.symm ⟨mid.2.1,mid.2.2.1⟩
    exact False.elim (olderFarOneWindow (h:=h) (show h%2=0 by omega) hc Zn lo hi dPhase)

theorem nineG12EarlierDirectCut {h j p b c n t a d v y U Y : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Y)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (eq : 3*U+12289*Y=8*2^h+60)
    (hc : c=1 ∨ c=2)
    (older : CounterReach v y)
    (hg : ∀ i<n, highBlockGood b c i) (runH : run n (b,c)=some (a,d))
    (fg : ∀ i<t, farBlockGood a d i) (runF : run t (a,d)=some (v,y))
    (previous : CounterReach b c) :
    t=0 ∧ (j%49156=4456 ∨ j%49156=24219) ∧
    (j%64=0 ∨ j%64=4 ∨ j%64=15 ∨ j%64=16 ∨ j%64=19 ∨ j%64=20 ∨
     j%64=27 ∨ j%64=31 ∨ j%64=32 ∨ j%64=35 ∨ j%64=39 ∨ j%64=43 ∨
     j%64=48 ∨ j%64=51 ∨ j%64=55) := by
  have K := nineG12EarlierDirectFarCount hh hu pFrom mid eq hc older hg runH fg runF
  have ee : run n (b,c)=some (v,y) := by
    have H : some (a,d)=some (v,y) := by simpa only [K,run] using runF
    exact runH.trans H
  exact ⟨K,nineG12OlderHighCut hh hu pFrom mid eq hc older hg ee previous⟩

#print axioms nineG12EarlierDirectCut

#print axioms nineG12EarlierDirectFarCount
end BB6.F321
