import F321G12AdjacentEightOrigins

set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace BB6.F321

theorem adjacentAncestryPower {h : Nat} (hm : 64≤h) :
    1000000*(h+1000)<2^h := by
  have P (n : Nat) : 1000000*(64+n+1000)<2^(64+n) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 64+(n+1)=64+n+1 by omega,Nat.pow_succ]
      omega
  have E := P (h-64)
  rwa [show 64+(h-64)=h by omega] at E

/-- Linear form for the odd part Uold of the earlier phase-two anchor. -/
theorem eightAnchorLinear {h i b v y Uold : Nat}
    (dep : i+1=h) (anchor : b+2=4*Uold)
    (route : TwoFarSource b 2 i 0 8 v y) :
    15364*Uold+3841*(h+24)=(v+2)+10240*2^h+79872 := by
  obtain ⟨R,Z,_,_,prod,last,first,mass⟩ := twoFarSourceCoordinates route
  change y+3=256*Z at prod
  have P : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  have L : 4*R+48=3*(v+2)+3*(y+3)+Z := by
    simpa only [Nat.pow_zero,Nat.one_mul] using last
  have F : 20*2^i+66=R+3*(v+2)+3*(y+3) := by
    change 4*(5*2^i)+24+0+42=R+3*(v+2)+3*(y+3) at first
    rw [←Nat.mul_assoc 4 5] at first
    omega
  have E : 3841*(v+2+(y+3))=(v+2)+10240*2^h+79872 := by
    clear mass anchor last first
    omega
  have Sum : v+2+(y+3)=4*Uold+(h+24) := by
    clear prod last first P E L F
    omega
  rw [Sum,Nat.mul_add,←Nat.mul_assoc 3841 4] at E
  exact E

private theorem adjacentOlderMiddleScale {h v W : Nat}
    (P : 1000000*(h+1000)<2^h) (wS : 1000*W<2^h)
    (mass : 12*v+W+3*h+27=8*2^h) :
    3*2^h<6*(v+2) ∧ 3*(v+2)<2*2^h := by omega

private theorem adjacentEarlierFinalHighLt {h g X Z : Nat}
    (H : X<2*2^h) (P : 4≤Z) (eq : X=2^g*Z) : g<h := by
  by_cases q : h≤g
  · have R := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q)
    have S := Nat.mul_le_mul_left (2^h) P
    rw [←eq] at R
    omega
  · omega

private theorem adjacentFarParentPower {h i c g U X Z : Nat}
    (P : 1000000*(h+1000)<2^h) (hc : c=1 ∨ c=2)
    (lo : 5*2^h<8*U) (hi : 3*U<2*2^h)
    (gh : g<h) (rel : X+1=3*U) (zle : Z≤X)
    (eq : 3*U+3*X+Z=4*((c+3)*2^i)+3*g+24) :
    i+1=h ∧ c=1 := by
  have Plo : 7*2^h<4*((c+3)*2^i) := by omega
  have Phi : 4*((c+3)*2^i)<10*2^h := by omega
  have L : h≤i+1 := by
    by_cases q : i+2≤h
    · have R := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q
      rw [Nat.pow_add] at R
      change 2^i*4≤2^h at R
      rcases hc with rfl|rfl <;> omega
    · omega
  have H : i<h := by
    by_cases q : h≤i
    · have R := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q
      rcases hc with rfl|rfl <;> omega
    · omega
  have dep : i+1=h := by omega
  have E : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  rcases hc with rfl|rfl
  · exact ⟨dep,rfl⟩
  · omega

private theorem adjacentFarParentNoLength {h v U X Z g : Nat}
    (P : 1000000*(h+1000)<2^h) (gh : g<h)
    (ulo : 5*2^h<8*U) (uhi : 3*U<2*2^h)
    (vLo : 3*2^h<6*(v+2)) (vHi : 3*(v+2)<2*2^h)
    (anchor : 15364*U+3841*(h+24)=(v+2)+10240*2^h+79872)
    (rel : X+1=3*U) (prod : X=2^g*Z)
    (eq : 12*U+Z=8*2^h+3*g+27) :
    False := by
  have E : 3841*Z+3*(v+2)=8*2^h+11523*(h+g)+140643 := by
    clear P ulo uhi vLo vHi rel prod
    omega
  have up : 560*Z<2^h := by clear anchor eq prod; omega
  have down : 6*2^h<3841*Z := by clear anchor eq prod; omega
  by_cases small : g≤10
  · have M := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) small)
    change 2^g*Z≤1024*Z at M
    rw [←prod] at M
    clear anchor eq prod
    omega
  · have M := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) (show 11≤g by omega))
    change 2048*Z≤2^g*Z at M
    rw [←prod] at M
    clear anchor eq prod
    omega

/-- A Far parent of the higher adjacent g=8 phase-two anchor cannot
have an earlier H^i F H^g interval from either reset phase, even
before imposing authentic reachability of that preceding reset. -/
theorem nineG12AdjacentEightNoOneFarBeforeFarParent {h j i b v y p U W old c r g a d f e' x s : Nat}
    (hh : h=20892+32256*j)
    (dep : i+1=h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (e : 3*U+12289*W=8*2^h+60)
    (route : TwoFarSource b 2 i 0 8 v y)
    (hc : c=1 ∨ c=2)
    (preH : ∀ t<r, highBlockGood old c t) (preOut : run r (old,c)=some (a,d))
    (far : 3*a+1≤d) (fed : f=4*a+6 ∧ e'=d-3*a)
    (postH : ∀ t<g, highBlockGood f e' t) (postOut : run g (f,e')=some (x,s))
    (output : b=4*x+6) (sOut : s-3*x=2) : False := by
  obtain ⟨V,anchor,_,lo,hi,_⟩ :=
    nineG12OlderAdjacentEightNoDirectAncestor hh dep hu pFrom pm e route
  have AL := eightAnchorLinear dep anchor route
  have hm : 64≤h := by clear hu e route pFrom; omega
  have P := adjacentAncestryPower hm
  have WS : 1000*W<2^h := by
    have H := powerDominates (Nat.le_trans (by decide : 32≤64) hm)
    clear hu pFrom route
    omega
  have MM := nineG12MiddleMass pFrom pm e
  have VL := adjacentOlderMiddleScale P WS MM
  have aform : x+2=V := by
    clear hu e pFrom route AL MM
    omega
  have Xform : s+3+1=3*V := by clear hu e pFrom route AL MM; omega
  have post : run g (f,e')=some (V-2,(s+3)-3) := by
    rw [←aform,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact postOut
  have Vmin : 2≤V := aform ▸ Nat.le_add_left 2 x
  obtain ⟨Z,zp,prod,eq⟩ := oneFarEquation (U:=V) (X:=s+3) preH preOut far fed postH post Vmin
    (Nat.le_add_left 3 s)
  have xh : s+3<2*2^h := by
    clear hu pFrom e route AL MM P WS VL
    omega
  have gh := adjacentEarlierFinalHighLt xh zp prod
  have zle := Nat.mul_le_mul_right Z (show 1≤2^g from Nat.pow_pos (by decide))
  rw [Nat.one_mul,←prod] at zle
  obtain ⟨rd,rfl⟩ := adjacentFarParentPower P hc lo hi gh Xform zle eq
  have pow : 2^h=2^r*2 := by rw [←rd,Nat.pow_succ]
  have Q : 12*V+Z=8*2^h+3*g+27 := by
    clear hu e pFrom route AL MM
    omega
  exact adjacentFarParentNoLength P gh lo hi VL.1 VL.2 AL Xform prod Q

#print axioms nineG12AdjacentEightNoOneFarBeforeFarParent
end BB6.F321
