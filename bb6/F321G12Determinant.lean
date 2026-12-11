import F321G12OlderMixed

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem wAffine {P h U W : Nat}
    (hu : 258052*U+64513*h+304160=327680*P)
    (eq : 3*U+12289*W=8*P+60) :
    3171201028*W=1081376*P+193539*h+16395600 := by

  have E : 3*(258052*U)+3171201028*W=2064416*P+15483120 := by
    have X : 258052*(3*U+12289*W)=258052*(8*P+60) := congrArg (258052*·) eq
    simp only [Nat.mul_add,←Nat.mul_assoc] at X
    rw [Nat.mul_comm 258052 3,Nat.mul_assoc 3 258052 U] at X
    exact X
  have H : 3*(258052*U)+(193539*h+912480)=983040*P := by
    have X : 3*(258052*U+64513*h+304160)=3*(327680*P) := congrArg (3*·) hu
    simp only [Nat.mul_add,←Nat.mul_assoc] at X
    rw [Nat.mul_assoc 3 258052 U,Nat.add_assoc] at X
    exact X
  apply Nat.add_left_cancel (n:=983040*P)
  calc
    _ = (3*(258052*U)+(193539*h+912480))+3171201028*W := by rw [H]
    _ = (3*(258052*U)+3171201028*W)+(193539*h+912480) := by ac_rfl
    _ = (2064416*P+15483120)+(193539*h+912480) := by rw [E]
    _ = (2064416*P+193539*h)+(15483120+912480) := by ac_rfl
    _ = _ := by
      have L : (983040+1081376)*P=983040*P+1081376*P := Nat.add_mul _ _ _
      change (983040+1081376)*P+193539*h+(15483120+912480)=_
      rw [L]
      change _=983040*P+(1081376*P+193539*h+(15483120+912480))
      ac_rfl

private theorem distributeLedger (A B D F P h g : Nat) :
    (A*12)*P+(D*P+B*h+F)+(A*3)*h+(A*12)*g+A*99 =
      (A*12+D)*P+(A*3+B)*h+(A*12)*g+(A*99+F) := by
  rw [Nat.add_mul, Nat.add_mul]
  ac_rfl

/-- Eliminate both inherited first counters on the lower
initial-depth, phase-two one-Far route of the older interval. -/
theorem nineG12OlderLowTwoLedger {h i g v y U W Z : Nat}
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (eq : 3*U+12289*W=8*2^h+60)
    (middle : 12*v+W+3*h+27=8*2^h)
    (dep : i+2=h)
    (prod : y+3=2^g*Z)
    (hf : 3*(v+2)+3*(y+3)+Z=20*2^i+3*g+24) :
    12684804112*((3*2^g+1)*Z)=
      38055493712*2^h+9513796623*h+38054412336*g+313965297372 := by
  have P : 2^h=2^i*4 := by rw [←dep,Nat.pow_add] <;> rfl
  have B : (3*2^g+1)*Z+3*v=5*2^h+3*g+18 := by
    rw [Nat.add_mul,Nat.mul_assoc 3 (2^g) Z,Nat.one_mul,←prod]
    clear hu eq middle
    omega
  have H : 4*((3*2^g+1)*Z)=12*2^h+W+3*h+12*g+99 := by
    clear hu eq dep prod hf
    omega

  have J := wAffine hu eq
  calc
    _ = 3171201028*(4*((3*2^g+1)*Z)) := by rw [←Nat.mul_assoc 3171201028 4 ((3*2^g+1)*Z)]
    _ = 3171201028*(12*2^h+W+3*h+12*g+99) := congrArg (3171201028*·) H
    _ = (3171201028*12)*2^h+3171201028*W+(3171201028*3)*h+(3171201028*12)*g+3171201028*99 := by
      simp only [Nat.mul_add,←Nat.mul_assoc]
    _ = _ := by
      rw [J,distributeLedger 3171201028 193539 1081376 16395600 (2^h) h g]

/-- The higher initial-depth one-Far route has the same moving
modulus and a shifted leading coefficient. -/
theorem nineG12OlderHighOneLedger {h i g v y U W Z : Nat}
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (eq : 3*U+12289*W=8*2^h+60)
    (middle : 12*v+W+3*h+27=8*2^h)
    (dep : i+1=h)
    (prod : y+3=2^g*Z)
    (hf : 3*(v+2)+3*(y+3)+Z=16*2^i+3*g+24) :
    12684804112*((3*2^g+1)*Z)=
      76109906048*2^h+9513796623*h+38054412336*g+313965297372 := by
  have P : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  have B : (3*2^g+1)*Z+3*v=8*2^h+3*g+18 := by
    rw [Nat.add_mul,Nat.mul_assoc 3 (2^g) Z,Nat.one_mul,←prod]
    clear hu eq middle
    omega
  have H : 4*((3*2^g+1)*Z)=24*2^h+W+3*h+12*g+99 := by
    clear hu eq dep prod hf
    omega
  have J := wAffine hu eq
  calc
    _ = 3171201028*(4*((3*2^g+1)*Z)) := by rw [←Nat.mul_assoc 3171201028 4 ((3*2^g+1)*Z)]
    _ = 3171201028*(24*2^h+W+3*h+12*g+99) := congrArg (3171201028*·) H
    _ = (3171201028*24)*2^h+3171201028*W+(3171201028*3)*h+(3171201028*12)*g+3171201028*99 := by
      simp only [Nat.mul_add,←Nat.mul_assoc]
    _ = _ := by
      rw [J]
      change
        76108824672*2^h+(1081376*2^h+193539*h+16395600)+9513603084*h+38054412336*g+313948901772 =
        76109906048*2^h+9513796623*h+38054412336*g+313965297372
      clear hu eq middle dep prod hf P B H J
      omega

#print axioms nineG12OlderHighOneLedger

private theorem distributeLedgerLowOne (A B D F P h g : Nat) :
    (A*8)*P+(D*P+B*h+F)+(A*3)*h+(A*12)*g+A*99 =
      (A*8+D)*P+(A*3+B)*h+(A*12)*g+(A*99+F) := by
  rw [Nat.add_mul, Nat.add_mul]
  ac_rfl

theorem nineG12OlderLowOneLedger {h i g v y U W Z : Nat}
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (eq : 3*U+12289*W=8*2^h+60)
    (middle : 12*v+W+3*h+27=8*2^h)
    (dep : i+2=h)
    (prod : y+3=2^g*Z)
    (hf : 3*(v+2)+3*(y+3)+Z=16*2^i+3*g+24) :
    12684804112*((3*2^g+1)*Z)=
      25370689600*2^h+9513796623*h+38054412336*g+313965297372 := by
  have P : 2^h=2^i*4 := by rw [←dep,Nat.pow_add] <;> rfl
  have B : (3*2^g+1)*Z+3*v=4*2^h+3*g+18 := by
    rw [Nat.add_mul,Nat.mul_assoc 3 (2^g) Z,Nat.one_mul,←prod]
    clear hu eq middle
    omega
  have H : 4*((3*2^g+1)*Z)=8*2^h+W+3*h+12*g+99 := by
    clear hu eq dep prod hf
    omega

  have J := wAffine hu eq
  calc
    _ = 3171201028*(4*((3*2^g+1)*Z)) := by rw [←Nat.mul_assoc 3171201028 4 ((3*2^g+1)*Z)]
    _ = 3171201028*(8*2^h+W+3*h+12*g+99) := congrArg (3171201028*·) H
    _ = (3171201028*8)*2^h+3171201028*W+(3171201028*3)*h+(3171201028*12)*g+3171201028*99 := by
      simp only [Nat.mul_add,←Nat.mul_assoc]
    _ = _ := by
      rw [J,distributeLedgerLowOne 3171201028 193539 1081376 16395600 (2^h) h g]

private theorem largeTailPower {g : Nat} (hm : 64≤g) :
    1000000000000*(g+1000)<2^g := by
  have P (n : Nat) : 1000000000000*(64+n+1000)<2^(64+n) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 64+(n+1)=64+n+1 by omega,Nat.pow_succ]
      omega
  have Q := P (g-64)
  rwa [show 64+(g-64)=g by omega] at Q

private theorem determinantBitContradiction {h g r : Nat}
    (hm : h%32=28) (gm : g%2=1) (rm : r%2=0)
    (eq : 38055493712*r=3*(9513796623*h+38054412336*g+313965297372)) : False := by
  have E := congrArg (·%32) eq
  change (38055493712*r)%32=(3*(9513796623*h+38054412336*g+313965297372))%32 at E
  have a : (38055493712*r)%32=0 := by
    rw [Nat.mul_mod 38055493712 r 32,show 38055493712%32=16 by decide]
    clear eq E hm gm
    omega
  have b : (9513796623*h+38054412336*g+313965297372)%32=16 := by
    rw [Nat.add_mod (9513796623*h+38054412336*g) 313965297372 32,
      Nat.add_mod (9513796623*h) (38054412336*g) 32,
      Nat.mul_mod 9513796623 h 32,Nat.mul_mod 38054412336 g 32,hm,
      show 9513796623%32=15 by decide,show 38054412336%32=16 by decide,
      show 313965297372%32=28 by decide]
    clear eq E hm rm a
    omega
  rw [a,Nat.mul_mod 3 _ 32,b] at E
  exact (by decide : (0:Nat)≠16) E


private theorem movingResidue {d w k z q r : Nat}
    (hk : k=3*q+1) (led : k*z=d*(q*r)+w) (dSmall : d*r<k) (wSmall : 3*w<k) :
    d*r=3*w := by
  have P : k*(d*r)=3*(d*(q*r))+d*r := by
    rw [hk,Nat.add_mul,Nat.one_mul]
    have C : (3*q)*(d*r)=3*(d*(q*r)) := by ac_rfl
    rw [C]
  have E : k*(3*z)+d*r=k*(d*r)+3*w := by
    rw [P,show k*(3*z)=3*(k*z) by ac_rfl,led,Nat.mul_add]
    ac_rfl
  have F := congrArg (·%k) E
  change (k*(3*z)+d*r)%k=(k*(d*r)+3*w)%k at F
  simp only [Nat.add_mod (k*(3*z)) (d*r) k,Nat.add_mod (k*(d*r)) (3*w) k,
    Nat.mul_mod_right,Nat.zero_add,Nat.mod_eq_of_lt dSmall,Nat.mod_eq_of_lt wSmall] at F
  exact F


private theorem olderSmallTailAgreement {h j g Z D0 : Nat}
    (hh : h=20892+32256*j)
    (before : g<h) (big : h+36≤2*g)
    (Dmax : D0<68719476736)
    (led : 12684804112*((3*2^g+1)*Z)=
      D0*2^h+9513796623*h+38054412336*g+313965297372) :
    D0*2^(h-g)=3*(9513796623*h+38054412336*g+313965297372) := by
  let K := 3*2^g+1
  let R := 2^(h-g)
  let W := 9513796623*h+38054412336*g+313965297372
  have G : 64≤g := by clear led; omega
  have L := largeTailPower G
  have Wsmall : 3*W<2^g := by
    dsimp [W]
    have M : 3*(9513796623*h+38054412336*g+313965297372)≤1000000000000*(g+1000) := by
      clear led hh
      omega
    exact Nat.lt_of_le_of_lt M L
  have Rsmall : D0*R<2^g := by
    have H := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) (show 36+(h-g)≤g by clear led hh; omega)
    rw [Nat.pow_add] at H
    change 68719476736*R≤2^g at H
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right Dmax (Nat.pow_pos (by decide))) H
  have P : 2^h=2^g*R := by
    change 2^h=2^g*2^(h-g)
    rw [←Nat.pow_add,show g+(h-g)=h by clear led; omega]
  have D : K*(12684804112*Z)=D0*(2^g*R)+W := by
    rw [←P,show K*(12684804112*Z)=12684804112*(K*Z) by ac_rfl]
    dsimp only [K,W]
    simpa only [Nat.add_assoc] using led
  have KL : 2^g<K := by
    dsimp [K]
    clear led D Rsmall Wsmall
    omega
  have rr := Nat.lt_trans Rsmall KL
  have ww := Nat.lt_trans Wsmall KL
  exact movingResidue (d:=D0) (w:=W) (k:=K) (z:=12684804112*Z)
    (q:=2^g) (r:=R) rfl D rr ww
/-- A moving divisibility obstruction. Once 2g≥h+36, the two
determinant residues are both below the moving modulus, so
they must be equal. Their low five bits disagree. -/
theorem nineG12OlderLowTwoTailBound {h j g Z : Nat}
    (hh : h=20892+32256*j)
    (go : g%2=1) (before : g<h)
    (led : 12684804112*((3*2^g+1)*Z)=
      38055493712*2^h+9513796623*h+38054412336*g+313965297372) :
    2*g<h+36 := by
  apply Classical.byContradiction
  intro no
  have big : h+36≤2*g := by clear led; omega
  have E := olderSmallTailAgreement hh before big (by decide : (38055493712:Nat)<68719476736) led
  have rm : (2^(h-g))%2=0 := by
    obtain ⟨z,hz⟩ := scaleDvd (h:=h-g) (m:=1) (by clear led E; omega)
    change 2^(h-g)=2*z at hz
    rw [hz,Nat.mul_mod_right]
  exact determinantBitContradiction (h:=h) (g:=g) (r:=2^(h-g)) (by clear led E; omega) go rm E


private theorem olderPhaseOneBit {h g r : Nat}
    (hm : h%128=28) (rm : r%2=0)
    (eq : 25370689600*r=3*(9513796623*h+38054412336*g+313965297372)) : g%8=0 := by
  let W := 9513796623*h+38054412336*g+313965297372
  have E := congrArg (·%128) eq
  change (25370689600*r)%128=(3*W)%128 at E
  have a : (25370689600*r)%128=0 := by
    rw [Nat.mul_mod 25370689600 r 128,show 25370689600%128=64 by decide]
    clear eq E hm
    omega
  rw [a,Nat.mul_mod 3 W 128,show 3%128=3 by decide] at E
  have v : W%128=0 := by
    have H := Nat.mod_lt W (by decide : 0<128)
    clear eq rm a hm
    generalize W%128=w at E H ⊢
    omega
  dsimp only [W] at v
  rw [Nat.add_mod (9513796623*h+38054412336*g) 313965297372 128,
    Nat.add_mod (9513796623*h) (38054412336*g) 128,
    Nat.mul_mod 9513796623 h 128,Nat.mul_mod 38054412336 g 128,hm,
    show 9513796623%128=15 by decide,show 38054412336%128=48 by decide,
    show 313965297372%128=92 by decide] at v
  clear eq rm a E hm
  omega

theorem nineG12OlderLowOneTailBound {h j g Z b : Nat}
    (hh : h=20892+32256*j)
    (before : g<h) (bmod : (b+g)%8=2) (reach : CounterReach b 1)
    (led : 12684804112*((3*2^g+1)*Z)=
      25370689600*2^h+9513796623*h+38054412336*g+313965297372) :
    2*g<h+36 := by
  apply Classical.byContradiction
  intro no
  have big : h+36≤2*g := by clear led reach; omega
  have E := olderSmallTailAgreement hh before big (by decide : (25370689600:Nat)<68719476736) led
  have rm : (2^(h-g))%2=0 := by
    obtain ⟨z,hz⟩ := scaleDvd (h:=h-g) (m:=1) (by clear led E; omega)
    change 2^(h-g)=2*z at hz
    rw [hz,Nat.mul_mod_right]
  have G := olderPhaseOneBit (h:=h) (g:=g) (r:=2^(h-g)) (by clear led E; omega) rm E
  have B := phaseOneAuthenticResidues reach
  clear led E hh rm
  omega

#print axioms nineG12OlderLowOneLedger
#print axioms nineG12OlderLowOneTailBound

#print axioms nineG12OlderLowTwoLedger
#print axioms nineG12OlderLowTwoTailBound
end BB6.F321
