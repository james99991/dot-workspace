import F321G12ReverseEdgeCuts
import F321G12LeadingTowerPhase

set_option maxHeartbeats 600000
namespace BB6.F321

private theorem g12SingleFarCoordinates {a d v y : Nat}
    (b : HFBlockReal (.far 1) (a,d) (v,y)) :
    v+2=4*(a+2) ∧ d+3+6=y+3+3*(a+2) := by
  have out := b.2
  change run 1 (a,d)=some (v,y) at out
  have E := hfFarBlockEdges b
  change a+d+5+6=v+y+5 ∧ 4*(d+3)+6*4=(y+3)+3*(v+y+5) at E
  have G := farGuardBlock 1 a d b.1
  dsimp only at G
  rw [out] at G
  simp only [Option.some.injEq,Prod.mk.injEq] at G
  omega

private theorem g12TerminalFarScaleBounds {P h U Y V A D : Nat}
    (power : 1000000*(h+1000)<P)
    (uLo : 5*P<4*U) (_uHi : 99*U<128*P)
    (bank : 3*U+12289*Y=8*P+60)
    (mass : 12*V+Y+3*h+3=8*P)
    (Aform : V=4*A) (band : 7*A-4≤D ∧ D+9≤15*A) :
    P<D ∧ 2*D<5*P := by
  have small : 2800*(Y+3*h+3)<P := by omega
  omega

private theorem g12TerminalFarScale {h j p U Y v A D : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Y) (pm : p=4*v+6)
    (e : 3*U+12289*Y=8*2^h+60)
    (Aform : v+2=4*A) (band : 7*A-4≤D ∧ D+9≤15*A) :
    2^h<D ∧ 2*D<5*2^h := by
  have hm : 64≤h := by clear hu e pFrom; omega
  have power := adjacentAncestryPower hm
  obtain ⟨lo,hi,_⟩ := nineUBounds hu (powerDominates (Nat.le_trans (by decide : 32≤64) hm))
  have M := nineG12MiddleMass pFrom pm e
  have M' : 12*(v+2)+Y+3*h+3=8*2^h := by clear hu e pFrom hh; omega
  exact g12TerminalFarScaleBounds power lo hi e M' Aform band

private theorem g12TerminalFarPhase {p v y : Nat}
    (P : p%24=6) (pm : p=4*v+6) (oddGap : (y-v)%2=1)
    (vl : v<y) (reach : CounterReach v y) : (y+3)%3=1 := by
  have pol := authenticCounterPolarity reach
  unfold CounterPolarity at pol
  omega

/-- Strip the unique final Far before this G12 Middle. The remaining
endpoint lies in the exact High-exit window, not at either phase power. -/
theorem nineG12SplitTerminalFar {h j p U Y v y m : Nat}
    {rest : List HFBlock} {s : Nat×Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Y)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*Y=8*2^h+60)
    (reach : CounterReach v y) (mp : 0<m)
    (R : HFReverseRun (.far m::rest) (v,y) s) :
    m=1 ∧ ∃ a d, HFReverseRun rest (a,d) s ∧
      v+2=4*(a+2) ∧ d+3+6=y+3+3*(a+2) ∧
      (a+2)%4=2 ∧ (d+3)%3=1 ∧
      7*(a+2)-4≤d+3 ∧ d+3+9≤15*(a+2) ∧
      2^h<d+3 ∧ 2*(d+3)<5*2^h := by
  have lm := nineG12TerminalFarSingle hh hu pFrom mid.1 mp R
  subst m
  have P := nineG12PhaseOneMod24 hh hu pFrom e
  have modPhase := g12TerminalFarPhase P mid.1 mid.2.2.2 mid.2.1 reach
  have Ur := nineUres hh hu
  have hv : (v+2)%16=8 := by have M := mid.1; clear hu e; omega
  cases R with
  | @cons _ _ _ a _ F T =>
    obtain ⟨fa,fd⟩ := g12SingleFarCoordinates F
    have B : 7*(a.1+2)-4≤a.2+3 ∧ a.2+3+9≤15*(a.1+2) := by
      have lo := mid.2.1
      have hi := mid.2.2.1
      clear hu e pFrom
      omega
    obtain ⟨lo,hi⟩ := g12TerminalFarScale hh hu pFrom mid.1 e fa B
    refine ⟨rfl,a.1,a.2,T,fa,fd,?_,?_,B.1,B.2,lo,hi⟩
    · clear hu pFrom e; omega
    · clear hu pFrom e; omega

private theorem g12BetweenPhasePowers {h i c D : Nat}
    (he : h%2=0) (phase : c=1 ∨ c=2)
    (lo : 2^h<D) (hi : 2*D<5*2^h)
    (form : D=(c+3)*2^i) (D3 : D%3=1) : False := by
  have imin : h≤i+2 := by
    by_cases H : i+3≤h
    · have M := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) H
      rw [Nat.pow_add] at M
      change 2^i*8≤2^h at M
      rcases phase with rfl|rfl <;> omega
    · omega
  have imax : i<h := by
    by_cases H : h≤i
    · have M := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) H
      rcases phase with rfl|rfl <;> omega
    · omega
  rw [form,Nat.mul_mod,powerTwoModThree] at D3
  rcases (show i+2=h ∨ i+1=h by omega) with deep|deep
  · have P : 2^h=2^i*4 := by rw [←deep,Nat.pow_add] <;> rfl
    have I : i%2=0 := by omega
    rw [ite_eq_left I] at D3
    rcases phase with rfl|rfl <;> omega
  · have P : 2^h=2^i*2 := by rw [←deep,Nat.pow_succ]
    have I : i%2≠0 := by omega
    rw [ite_eq_right I] at D3
    rcases phase with rfl|rfl <;> omega

/-- An older G12 Middle ending in Far cannot be reached by any
authentic reset followed solely by High and that final Far. -/
theorem nineG12NoHighOnlyBeforeTerminalFar {h j p U Y v y old c i : Nat}
    {s : Nat×Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Y)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*Y=8*2^h+60)
    (reach : CounterReach v y) (phase : c=1 ∨ c=2)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun [.far 1] (v,y) s) : False := by
  obtain ⟨_,a,d,A,_,_,_,D3,_,_,lo,hi⟩ :=
    nineG12SplitTerminalFar hh hu pFrom mid e reach (by decide : 0<1) R
  cases A
  have D := (hfHighBlockEdges H).2
  change d+3=2^i*(c+3) at D
  rw [Nat.mul_comm] at D
  exact g12BetweenPhasePowers (by clear hu pFrom e; omega) phase lo hi D D3

#print axioms nineG12SplitTerminalFar
#print axioms nineG12NoHighOnlyBeforeTerminalFar
end BB6.F321
