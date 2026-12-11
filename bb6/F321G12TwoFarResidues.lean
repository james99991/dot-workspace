import F321G12TwoFar

set_option maxHeartbeats 350000
namespace BB6.F321

private theorem twoFarOlderV8 {h j U p W v : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6) : v%8=6 := by
  have Ures := nineUres hh hu
  clear hu
  omega

private theorem twoFarOlderY3 {v y : Nat} (v6 : v%6=0)
    (rel : v<y) (odd : (y-v)%2=1)
    (pol : (v=1 ∧ y=1) ∨ CounterPolarity v y) : y%3=1 := by
  unfold CounterPolarity at pol
  omega

private theorem twoFarInitialNotSeed {b c i k g v y : Nat}
    (ip : 0<i) (route : TwoFarSource b c i k g v y) : c+2≤b := by
  rcases route with ⟨a,d,b',e,A,D,B,E,gi,_⟩
  have H := gi 0 ip
  simp [highBlockGood] at H
  omega

private theorem phaseTwoFirstDiv4 {b : Nat} (prev : CounterReach b 2) :
    (b+2)%4=0 := by
  obtain ⟨k,q,_,P⟩ := authenticEvenSecondValuation prev (by decide)
  rw [P,Nat.pow_succ,show (4^k*4)*(2*q+1)=4*(4^k*(2*q+1)) by ac_rfl,
    Nat.mul_mod_right]

private theorem olderZoneMod24 {v y : Nat}
    (V8 : v%8=6) (V6 : v%6=0) (Y3 : y%3=1) (Y8 : (y+3)%8=0) :
    (v+y)%24=19 := by omega

private theorem olderTwoFarLowPhase1 {h i b k g v y : Nat}
    (H24 : h%24=12) (dep : i+2=h) (Z24 : (v+y)%24=19)
    (mass : b+1+i+k+g+12=v+y) (notSeed : b≠1)
    (prev : CounterReach b 1) :
    (k+g)%8=6 ∨ (k+g)%24=12 := by
  have P := phaseOneAuthenticResidues prev
  omega

private theorem olderTwoFarHighPhase1 {h i b k g v y : Nat}
    (H24 : h%24=12) (dep : i+1=h) (Z24 : (v+y)%24=19)
    (mass : b+1+i+k+g+12=v+y) (notSeed : b≠1)
    (prev : CounterReach b 1) :
    (k+g)%8=5 ∨ (k+g)%24=11 := by
  have P := phaseOneAuthenticResidues prev
  omega

private theorem olderTwoFarLowPhase2 {h i b k g v y : Nat}
    (H24 : h%24=12) (dep : i+2=h) (Z24 : (v+y)%24=19)
    (mass : b+2+i+k+g+12=v+y) (prev : CounterReach b 2) :
    (k+g)%4=1 := by
  have P := phaseTwoFirstDiv4 prev
  omega

private theorem notBlankAnchor {b : Nat} (seed : 1+2≤b) : b≠1 := by omega

private theorem indexPositive {i h : Nat} (big : 3≤h)
    (hi : i+2=h ∨ i+1=h) : 0<i := by omega

private theorem routeH24 {h j : Nat} (hh : h=20892+32256*j) : h%24=12 := by omega
private theorem routeHLarge {h j : Nat} (hh : h=20892+32256*j) : 3≤h := by omega

/-- An authentic previous reset constrains the sum of the two tail lengths,
uniformly at all scales once at least three final High moves occur. -/
theorem nineG12OlderTwoFarResidues {h j p v y U W c i k g b : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*W=8*2^h+60)
    (hc : c=1 ∨ c=2) (kp : 0<k) (gp : 3≤g)
    (older : CounterReach v y) (previous : CounterReach b c)
    (route : TwoFarSource b c i k g v y) :
    (i+2=h ∧ c=1 ∧ 13≤k ∧ ((k+g)%8=6 ∨ (k+g)%24=12)) ∨
    (i+2=h ∧ c=2 ∧ (k+g)%4=1) ∨
    (i+1=h ∧ c=1 ∧ k≤12 ∧ ((k+g)%8=5 ∨ (k+g)%24=11)) := by
  have cut := nineG12OlderTwoFarCut hh hu pFrom ⟨mid.1,mid.2.1,mid.2.2.1⟩ e hc kp route
  have V8 := twoFarOlderV8 hh hu pFrom mid.1
  have R := nineG12PhaseOneMod24 hh hu pFrom e
  have V6 : v%6=0 := by
    have Q := mid.1
    clear hu pFrom mid e hc kp gp older previous route cut V8 hh
    omega
  have Y3 := twoFarOlderY3 V6 mid.2.1 mid.2.2.2 (authenticCounterPolarity older)
  obtain ⟨_,Z,_,_,prod,_,_,mass⟩ := twoFarSourceCoordinates route
  obtain ⟨z,hz⟩ := scaleDvd (h:=g) (m:=3) gp
  change 2^g=8*z at hz
  have Y8 : (y+3)%8=0 := by rw [prod,hz,Nat.mul_assoc,Nat.mul_mod_right]
  have Z24 := olderZoneMod24 V8 V6 Y3 Y8
  have H24 := routeH24 hh
  have ip := indexPositive (routeHLarge hh)
    (cut.2.2.elim (fun L => Or.inl L.1) (fun H => Or.inr H.1))
  have seed := twoFarInitialNotSeed ip route
  rcases cut.2.2 with ⟨dep,⟨rfl,kmin⟩|rfl⟩|⟨dep,rfl,kmax⟩
  · exact Or.inl ⟨dep,rfl,kmin,olderTwoFarLowPhase1 H24 dep Z24 mass (notBlankAnchor seed) previous⟩
  · exact Or.inr (Or.inl ⟨dep,rfl,olderTwoFarLowPhase2 H24 dep Z24 mass previous⟩)
  · exact Or.inr (Or.inr ⟨dep,rfl,kmax,olderTwoFarHighPhase1 H24 dep Z24 mass (notBlankAnchor seed) previous⟩)

#print axioms nineG12OlderTwoFarResidues
end BB6.F321
