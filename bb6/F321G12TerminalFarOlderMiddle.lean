import F321G12TerminalFarHigh

set_option maxHeartbeats 600000
namespace BB6.F321

private theorem terminalOldMiddleWindow {h P Bank W Z V : Nat}
    (big : 1000*(h+1000)<P)
    (_tight : 2800*(Bank+3*h+3)<P)
    (scale : 48*W+Bank+3*h+3=8*P)
    (ledger : 1537*Z+3*W=8*P+51)
    (mass : 4*V+h+18=W+512*Z) :
    13*P<20*V ∧ 3*V<2*P ∧ P<256*Z ∧ 12*V+Z+3*h+3=8*P := by
  omega

theorem terminalOlderParentFirstResidue {h j p U Bank W Z V : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Bank)
    (pForm : p+2=16*W) (mass : 4*V+h+18=W+512*Z) :
    V%8=2*(j%4) := by
  have E : U%512=(145+128*(j%4))%512 := by
    have d := congrArg (·%2048) hu
    change (258052*U+64513*h+304160)%2048=(327680*2^h)%2048 at d
    rw [Nat.mul_mod 327680 (2^h) 2048] at d
    have D : ∀ x : Nat, (258052*x)%2048=4*(x%512) := by
      intro x
      rw [Nat.mul_mod 258052 x 2048]
      change (4*(x%2048))%2048=4*(x%512)
      have M : (x%2048)%512=x%512 := Nat.mod_mod_of_dvd _ (by decide)
      omega
    rw [Nat.add_mod (258052*U+64513*h) 304160 2048,
      Nat.add_mod (258052*U) (64513*h) 2048,D,Nat.mul_mod 64513 h 2048] at d
    have H : h%2048=(412+1536*(j%4))%2048 := by omega
    rw [H] at d
    have jcase : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
    clear hu pFrom pForm mass
    rcases jcase with J|J|J|J <;> rw [J] at d ⊢ <;> omega
  have J : h%512=412 := by clear hu pFrom pForm mass E; omega
  have K : 16*W+h+21=U+4096*Bank := by clear hu hh mass E J; omega
  have R : (16*W+h+21)%512=U%512 := by
    rw [K,Nat.add_mod,Nat.mul_mod]
    simp
  have Wmod : (16*(W%32)+433)%512=U%512 := by
    clear hu pFrom pForm mass E K hh
    omega
  have Wm : W%32=(14+8*(j%4))%32 := by
    clear hu pFrom pForm mass K hh R J
    omega
  have H32 : h%32=28 := by clear hu pFrom pForm mass K E R Wmod Wm; omega
  clear hu pFrom pForm hh E J K R Wmod
  omega

private theorem terminalOldPhase {b x y : Nat} (R : CounterReach x y)
    (B : b=4*x+6) (b24 : b%24=22) (E : x<y) (odd : (y-x)%2=1) : (y+3)%3=1 := by
  have pol := authenticCounterPolarity R
  unfold CounterPolarity at pol
  omega

private theorem terminalOldHighPower {h i c V X : Nat}
    (he : h%2=0) (phase : c=1 ∨ c=2)
    (lo : 13*2^h<20*V) (hi : 3*V<2*2^h)
    (band : V+2≤X ∧ X+3≤3*V)
    (form : X=(c+3)*2^i) (X3 : X%3=1) :
    i+2=h ∧ c=1 ∧ X=2^h := by
  have imin : h≤i+2 := by
    by_cases H : i+3≤h
    · have M := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) H
      rw [Nat.pow_add] at M
      change 2^i*8≤2^h at M
      rcases phase with rfl|rfl <;> omega
    · omega
  have imax : i+2≤h := by
    by_cases H : h≤i+1
    · have M := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) H
      rw [Nat.pow_succ] at M
      rcases phase with rfl|rfl <;> omega
    · omega
  have dep : i+2=h := by omega
  have P : 2^h=2^i*4 := by rw [←dep,Nat.pow_add] <;> rfl
  rw [form,Nat.mul_mod,powerTwoModThree,ite_eq_left (by omega : i%2=0)] at X3
  rcases phase with rfl|rfl <;> omega

/-- Certificate interface for the earlier Middle parent of the higher
terminal-Far route. Every input is an exact ledger or a reachable-state
guard. No assumption is made that the prepared path is blank-rooted. -/
theorem nineG12TerminalOlderMiddleCuts {h j p U Bank W Z b x y : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Bank) (pForm : p+2=16*W)
    (bank : 3*U+12289*Bank=8*2^h+60)
    (ledger : 1537*Z+3*W=8*2^h+51)
    (anchor : b+h+20=W+512*Z)
    (B : b=4*x+6) (b24 : b%24=22)
    (mid : x<y ∧ y≤3*x ∧ (y-x)%2=1)
    (reach : CounterReach x y) :
    (x+2)%8=2*(j%4) ∧ (y+3)%3=1 ∧
    13*2^h<20*(x+2) ∧ 3*(x+2)<2*2^h ∧ 2^h<256*Z ∧
    12*(x+2)+Z+3*h+3=8*2^h := by
  have hm : 64≤h := by clear hu bank pFrom; omega
  have big := powerDominates (Nat.le_trans (by decide : 32≤64) hm)
  have veryBig := adjacentAncestryPower hm
  obtain ⟨ul,uh,_⟩ := nineUBounds hu big
  have tight : 2800*(Bank+3*h+3)<2^h := by clear hu pFrom; omega
  have scale : 48*W+Bank+3*h+3=8*2^h := by clear hu hh; omega
  have mass : 4*(x+2)+h+18=W+512*Z := by clear hu hh; omega
  obtain ⟨lo,hi,zl,E⟩ := terminalOldMiddleWindow big tight scale ledger mass
  exact ⟨terminalOlderParentFirstResidue hh hu pFrom pForm mass,
    terminalOldPhase reach B b24 mid.1 mid.2.2,lo,hi,zl,E⟩

/-- A nonempty terminal Far is impossible on either odd index class.
A High-only path from an authentic reset is impossible on classes
1 and 2 modulo 4. In all remaining High-only cases the source phase
and exact length are forced. -/
theorem terminalOlderMiddleNoSimpleParent {h j x y : Nat}
    (hh : h=20892+32256*j) (R8 : (x+2)%8=2*(j%4))
    (X3 : (y+3)%3=1)
    (lo : 13*2^h<20*(x+2)) (hi : 3*(x+2)<2*2^h)
    (mid : x<y ∧ y≤3*x ∧ (y-x)%2=1) :
    (∀ m : Nat, 0<m → ∀ {s}, HFBlockReal (.far m) s (x,y) → j%2=0) ∧
    (∀ {old c i : Nat}, (c=1 ∨ c=2) → CounterReach old c →
      HFBlockReal (.high i) (old,c) (x,y) →
      i+2=h ∧ c=1 ∧ (j%4=0 ∨ j%4=3)) := by
  constructor
  · intro m mp s F
    have M := (farGuardBlock m s.1 s.2 F.1)
    rw [F.2] at M
    simp only [Option.some.injEq,Prod.mk.injEq] at M
    have P : 4^m=4*4^(m-1) := by
      conv => lhs; rw [show m=m-1+1 by omega,Nat.pow_succ,Nat.mul_comm]
    rw [P] at M
    have Q : (x+2)%4=0 := by
      obtain ⟨A,_⟩ := M
      have pos : 2≤(s.1+2)*(4*4^(m-1)) := by
        have pow := Nat.pow_pos (a:=4) (n:=m-1) (by decide)
        have E := Nat.le_mul_of_pos_right (s.1+2) (show 0<4*4^(m-1) from Nat.mul_pos (by decide) pow)
        omega
      have E : x+2=4*((s.1+2)*4^(m-1)) := by
        rw [←show (s.1+2)*(4*4^(m-1))=4*((s.1+2)*4^(m-1)) by ac_rfl]
        omega
      rw [E,Nat.mul_mod_right]
    omega
  · intro old c i phase prev H
    obtain ⟨S,P⟩ := hfHighBlockEdges H
    change old+c+5+i=x+y+5 at S
    change y+3=2^i*(c+3) at P
    rw [Nat.mul_comm] at P
    obtain ⟨dep,rfl,ys⟩ := terminalOldHighPower (by omega) phase lo hi
      (by omega) P X3
    have oldNot : old≠1 := by
      have ip : 0<i := by clear P X3; omega
      have g := H.1 0 ip
      simp [highBlockGood] at g
      omega
    have R := phaseOneAuthenticResidues prev
    have X8 : 2^h%8=0 := by
      obtain ⟨k,K⟩ := scaleDvd (h:=h) (m:=3) (by omega)
      rw [K,Nat.mul_mod_right]
    exact ⟨dep,rfl,by omega⟩

#print axioms nineG12TerminalOlderMiddleCuts
#print axioms terminalOlderMiddleNoSimpleParent
private theorem olderMiddleHighGapMask {h i g old V X Q : Nat}
    (dep : i+1=h) (hh : h%24=12) (odd : g%2=1) (gmax : g≤8)
    (v : V%24=18) (x3 : X%3=1) (Xq : X=2^g*Q)
    (ledger : (3*2^g+1)*Q+3*V=8*2^h+3*g+24)
    (mass : old+1+i+g+11=V+X)
    (R : old%8=6 ∨ old%24=8) : g=3 ∨ g=5 := by
  have cases : g=1 ∨ g=3 ∨ g=5 ∨ g=7 := by omega
  by_cases g1 : g=1
  · subst g
    change X=2*Q at Xq
    change 7*Q+3*V=8*2^h+27 at ledger
    have Q4 : Q%4=3 := by omega
    have x8 : X%8=6 := by omega
    clear ledger
    omega
  · obtain ⟨k,K⟩ := scaleDvd (h:=g) (m:=3) (by omega)
    change 2^g=8*k at K
    have x8 : X%8=0 := by rw [Xq,K,Nat.mul_assoc,Nat.mul_mod_right]
    clear ledger Xq K
    omega

/-- On the j=1 mod 4 arm, an earlier Middle fed from the higher
initial depth by exactly one Far can only have a final High block
of length 3 or 5. This is a scale-free cut, not a replay bound. -/
theorem nineG12TerminalOlderMiddleHigherOneFar {h j x y Z old c i g : Nat}
    {s : Nat×Nat}
    (hh : h=20892+32256*j)
    (J : j%4=1) (R8 : (x+2)%8=2*(j%4))
    (V3 : (x+2)%3=0) (X3 : (y+3)%3=1)
    (hi : 3*(x+2)<2*2^h) (mid : x<y ∧ y≤3*x)
    (Zlo : 2^h<256*Z) (eq : 12*(x+2)+Z+3*h+3=8*2^h)
    (phase : c=1 ∨ c=2) (prior : CounterReach old c)
    (dep : i+1=h) (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun [.high g,.far 1] (x,y) s) :
    c=1 ∧ (g=3 ∨ g=5) := by
  obtain ⟨Q,_,qForm,L⟩ := hfTerminalHighLedger R
  change y+3=2^g*Q at qForm
  change (3*2^g+1)*Q+3*(x+2)=4*hfD s+3*g+24 at L
  have L' : 3*(y+3)+Q+3*(x+2)=4*hfD s+3*g+24 := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←qForm] at L
    omega
  have D := (hfHighBlockEdges H).2
  change hfD s=2^i*(c+3) at D
  have P : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  have Qx : Q≤y+3 := by
    have T := Nat.mul_le_mul_right Q (show 1≤2^g from Nat.pow_pos (by decide))
    rw [Nat.one_mul,←qForm] at T
    exact T
  have C : c=1 := by
    clear L qForm Zlo eq prior
    rcases phase with rfl|rfl <;> omega
  subst c
  have Dp : 4*hfD s=8*2^h := by
    rw [D,P]
    calc
      4*(2^i*4) = (4*4)*2^i := by ac_rfl
      _ = (8*2)*2^i := rfl
      _ = 8*(2^i*2) := by ac_rfl
  rw [Dp] at L L'
  have QZ : Z≤Q := by clear L qForm D Dp; omega
  have gmax : g≤8 := by
    by_cases too : 9≤g
    · have M := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) too)
      change 512*Q≤2^g*Q at M
      rw [←qForm] at M
      clear L L' D Dp
      omega
    · omega
  have E := hfReverseModThree R
  change (y+3)%3=(2^g*hfD s)%3 at E
  have io : i%2≠0 := by clear L L' D Dp; omega
  rw [D,Nat.mul_mod (2^g) _ 3,Nat.mul_mod (2^i) _ 3,
    powerTwoModThree i,ite_eq_right io,powerTwoModThree g] at E
  have odd : g%2=1 := by
    by_cases t : g%2=0
    · rw [ite_eq_left t] at E
      omega
    · omega
  have M := (hfReverseFoldSound R).1
  have S := (hfHighBlockEdges H).1
  change hfSum s+(0+g+6)=x+y+5 at M
  change old+1+5+i=hfSum s at S
  have B : old+1+i+g+11=(x+2)+(y+3) := by omega
  have priorRes := phaseOneAuthenticResidues prior
  have notSeed : old≠1 := by
    have ip : 0<i := by clear L L' D Dp; omega
    have G := H.1 0 ip
    simp [highBlockGood] at G
    omega
  exact ⟨rfl,olderMiddleHighGapMask dep (by omega) odd gmax
    (by omega) X3 qForm L B (by omega)⟩

#print axioms nineG12TerminalOlderMiddleHigherOneFar
private theorem earlierMiddleActualMass {b h i a f Z S : Nat}
    (m : S+15=a+f+5) (n : b+1+5+i=S) (z : f+3=512*Z)
    (hi : i+1=h) : b+h+20=(a+2)+512*Z := by omega

private theorem earlierMiddleActualFirst {p v a : Nat}
    (m : p=4*v+6) (n : v+2=4*(a+2)) : p+2=16*(a+2) := by omega

private theorem earlierMiddleActualModThree {x b : Nat}
    (eq : b=4*x+6) (b24 : b%24=22) : (x+2)%3=0 := by omega

/-- Feed the older-parent cuts directly from the previously
proved terminal-Far route, without a prepared-tape hypothesis.
The final assumption specifies an earlier genuine Middle. -/
theorem nineG12TerminalFarFromOlderMiddle {h j p U Bank v y b c i k x d : Nat}
    {s : Nat×Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Bank)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*Bank=8*2^h+60)
    (reach : CounterReach v y) (phase : c=1 ∨ c=2) (oldR : CounterReach b c)
    (dep : i+1=h) (kp : 0<k)
    (H : HFBlockReal (.high i) (b,c) s)
    (R : HFReverseRun [.far 1,.high k,.far 1] (v,y) s)
    (older : b=4*x+6 ∧ x<d ∧ d≤3*x ∧ (d-x)%2=1)
    (auth : CounterReach x d) :
    ∃ Z, (x+2)%8=2*(j%4) ∧ (x+2)%3=0 ∧ (d+3)%3=1 ∧
    13*2^h<20*(x+2) ∧ 3*(x+2)<2*2^h ∧ 2^h<256*Z ∧
    12*(x+2)+Z+3*h+3=8*2^h := by
  have b24 := nineG12HighTerminalFarNineSource24 hh hu pFrom mid e reach phase oldR dep kp H R
  obtain ⟨rfl,rfl⟩ := nineG12HighTerminalFarNine hh hu pFrom mid e reach phase oldR dep kp H R
  obtain ⟨_,a,f,A,va,_,_,_,_,_,_,_⟩ :=
    nineG12SplitTerminalFar hh hu pFrom mid e reach (by decide : 0<1) R
  obtain ⟨Z,_,Zeq,L⟩ := hfTerminalHighLedger A
  change f+3=512*Z at Zeq
  change 1537*Z+3*(a+2)=4*hfD s+51 at L
  have D := (hfHighBlockEdges H).2
  change hfD s=2^i*4 at D
  have P : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  have DP : 4*hfD s=8*2^h := by
    rw [D,P]
    calc
      4*(2^i*4) = (4*4)*2^i := by ac_rfl
      _ = (8*2)*2^i := rfl
      _ = 8*(2^i*2) := by ac_rfl
  rw [DP] at L
  have M := (hfReverseFoldSound A).1
  change hfSum s+15=a+f+5 at M
  have N := (hfHighBlockEdges H).1
  change b+1+5+i=hfSum s at N
  have B := earlierMiddleActualMass M N Zeq dep
  have pf := earlierMiddleActualFirst mid.1 va
  obtain ⟨r,dp,lo,hi,zl,S⟩ :=
    nineG12TerminalOlderMiddleCuts hh hu pFrom pf e L B older.1 b24 older.2 auth
  have x3 := earlierMiddleActualModThree older.1 b24
  exact ⟨Z,r,x3,dp,lo,hi,zl,S⟩

/-- The two remaining higher one-Far gaps have distinct ancestry:
the three-High case requires an Equal image (or no reachable
predecessor); the five-High case excludes every nonseed Equal. -/
theorem olderMiddleHigherGapSourceResidues {h i g old V X Q : Nat}
    (dep : i+1=h) (hh : h%24=12) (gap : g=3 ∨ g=5)
    (v : V%24=18) (x3 : X%3=1) (Xq : X=2^g*Q)
    (mass : old+1+i+g+11=V+X) :
    (g=3 ∧ old%24=8) ∨ (g=5 ∧ old%24=6) := by
  have x8 : X%8=0 := by
    rcases gap with rfl|rfl <;> change _ at Xq <;> omega
  omega

theorem olderMiddleGapFiveNotNonseedEqual {a : Nat} (R : CounterReach a a)
    (a1 : a≠1) : (2*a+4)%24≠6 := by
  have K := authenticCounterPolarity R
  unfold CounterPolarity at K
  omega

#print axioms nineG12TerminalFarFromOlderMiddle
#print axioms olderMiddleHigherGapSourceResidues
#print axioms olderMiddleGapFiveNotNonseedEqual
/-- A reachable phase-one anchor congruent to eight modulo 24
has to have come directly from Equal. Far and Middle write
2 modulo 4, and High cannot write a second coordinate of 1. -/
theorem phaseOneEightForcesEqual {b : Nat}
    (R : CounterReach b 1) (r : b%24=8) :
    ∃ a : Nat, CounterReach a a ∧ b=2*a+4 := by
  cases R with
  | root => omega
  | @next a d _ _ prev S =>
    unfold step at S
    split at S
    · simp only [Option.some.injEq,Prod.mk.injEq] at S
      omega
    · split at S
      · contradiction
      · split at S
        · rename_i eq
          subst d
          simp only [Option.some.injEq,Prod.mk.injEq] at S
          exact ⟨a,prev,S.1.symm⟩
        · split at S
          · simp only [Option.some.injEq,Prod.mk.injEq] at S
            omega
          · split at S <;> simp only [Option.some.injEq,Prod.mk.injEq] at S <;> omega

/-- This cuts every gap-three arithmetic candidate in the
valuation class v2(b)=4, not merely the tested lifts. -/
theorem phaseOneEightNotValuationFour {b : Nat}
    (R : CounterReach b 1) (r : b%24=8) : b%32≠16 := by
  intro b32
  obtain ⟨a,A,q⟩ := phaseOneEightForcesEqual R r
  have ae : a%2=0 := by omega
  obtain ⟨k,u,_,F⟩ := authenticEvenSecondValuation A ae
  cases k with
  | zero =>
    change a+2=4*(2*u+1) at F
    omega
  | succ k =>
    rw [show k+1+1=k+2 from rfl,Nat.pow_add] at F
    change a+2=(4^k*16)*(2*u+1) at F
    rw [show (4^k*16)*(2*u+1)=16*(4^k*(2*u+1)) by ac_rfl] at F
    omega

#print axioms phaseOneEightForcesEqual
#print axioms phaseOneEightNotValuationFour
end BB6.F321
