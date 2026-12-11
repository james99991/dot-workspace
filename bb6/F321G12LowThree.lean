import F321G12Determinant

namespace BB6.F321

private theorem fixedOlderInput16 {h j U p W v : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6) : v%16=6 := by
  have Ures := nineUres hh hu
  clear hu
  omega

private theorem phaseTwoThreeQuotientOdd {h j Z : Nat}
    (hh : h=20892+32256*j)
    (led : 12684804112*(25*Z)=38055493712*2^h+
      9513796623*h+38054412336*3+313965297372) : Z%2=1 := by
  have hm : h%32=28 := by clear led; omega
  obtain ⟨k,hk⟩ := scaleDvd (h:=h) (m:=5) (by clear led; omega)
  change 2^h=32*k at hk
  have A : (12684804112*(25*Z))%32=16*(Z%2) := by
    rw [←Nat.mul_assoc 12684804112 25,Nat.mul_mod
      (12684804112*25) Z 32,show (12684804112*25)%32=16 by decide]
    clear hh led hm hk
    omega
  have B : (38055493712*2^h)%32=0 := by
    rw [hk,Nat.mul_left_comm,Nat.mul_mod_right]
  have C : (9513796623*h)%32=4 := by
    rw [Nat.mul_mod,hm]
  have O := congrArg (·%32) led
  change (12684804112*(25*Z))%32=(38055493712*2^h+
      9513796623*h+38054412336*3+313965297372)%32 at O
  rw [A,Nat.add_mod (38055493712*2^h+9513796623*h+38054412336*3) 313965297372,
    Nat.add_mod (38055493712*2^h+9513796623*h) (38054412336*3),
    Nat.add_mod (38055493712*2^h) (9513796623*h),B,C] at O
  clear hh led hm hk A B C
  omega

theorem nineG12OlderLowTwoNoThree {h j i v y U W Z p b : Nat}
    (hh : h=20892+32256*j) (dep : i+2=h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (e : 3*U+12289*W=8*2^h+60)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (prod : y+3=8*Z)
    (hf : 3*(v+2)+3*(y+3)+Z=20*2^i+33)
    (mass : b+2+i+3+11=v+2+(y+3)) :
    ¬ CounterReach b 2 := by
  have v16 := fixedOlderInput16 hh hu pFrom pm
  have mid := nineG12MiddleMass pFrom pm e
  have led := nineG12OlderLowTwoLedger (g:=3) hu e mid dep prod (by
    simpa [Nat.add_assoc] using hf)
  have parity := phaseTwoThreeQuotientOdd hh led
  have b16 : b%16=6 := by
    clear hu e pFrom pm hf mid led
    omega
  exact noAuthenticEvenSecondOddValuation (k:=1) (q:=b/16) (by decide)
    (by change b+2=2*(4*(2*(b/16)+1)); clear hu e pFrom pm hf prod mass mid led; omega)

#print axioms nineG12OlderLowTwoNoThree
end BB6.F321
