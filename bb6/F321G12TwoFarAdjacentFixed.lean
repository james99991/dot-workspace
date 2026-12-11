import F321G12TwoFarAdjacent
import F321G12ExactMod

set_option maxHeartbeats 350000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem adjacentAddSame {x y m : Int} (r : x%m=y%m) (z : Int) :
    (x+z)%m=(y+z)%m := by rw [Int.add_emod x z,Int.add_emod y z,r]

private theorem adjacentLedgerResidue {h g m : Nat} {Z : Int}
    (fit : h<2^31)
    (divisor : (15*(2:Int)^g+1)%(m:Int)=0)
    (led : (15*(2:Int)^g+1)*(12684804112*Z)=
      380549530240*(2:Int)^h+47568983115*(h:Int)+190272061680*(g:Int)+2483132382924) :
    (380549530240*(smallPowMod 2 m 31 h:Int)+47568983115*(h:Int)+
      190272061680*(g:Int)+2483132382924)%(m:Int)=0 := by
  have P : (smallPowMod 2 m 31 h:Int)=(2:Int)^h%(m:Int) := by
    rw [smallPowMod_correct _ _ _ _ fit,←Int.ofNat_mod_ofNat,Int.natCast_pow]
    rfl
  have E := congrArg (·%(m:Int)) led
  change ((15*(2:Int)^g+1)*(12684804112*Z))%(m:Int)=_ at E
  rw [Int.mul_emod (15*(2:Int)^g+1) _,divisor,Int.zero_mul,Int.zero_emod] at E
  have Q : (380549530240*(smallPowMod 2 m 31 h:Int))%(m:Int)=
      (380549530240*(2:Int)^h)%(m:Int) := by
    rw [P,Int.mul_emod (380549530240:Int) ((2:Int)^h%(m:Int)),Int.emod_emod,
      ←Int.mul_emod]
  exact (adjacentAddSame (adjacentAddSame (adjacentAddSame Q _) _) _).trans E.symm

/-- Kernel-checked modular certificates exclude the two admissible
higher phase-two adjacent lengths at each of the four base indices. -/
theorem nineG12AdjacentPhaseTwoNoFourBaseIndices {h j g : Nat} {Z : Int}
    (hh : h=20892+32256*j)
    (jc : j=4456 ∨ j=24219 ∨ j=30454 ∨ j=35269)
    (gc : g=4 ∨ g=8)
    (led : (15*(2:Int)^g+1)*(12684804112*Z)=
      380549530240*(2:Int)^h+47568983115*(h:Int)+190272061680*(g:Int)+2483132382924) :
    False := by
  rcases jc with rfl|rfl|rfl|rfl
  all_goals
    have fit : h<2^31 := by rw [hh]; decide
    rcases gc with rfl|rfl
    · have R := adjacentLedgerResidue (m:=241) fit (by decide) led
      have N : (380549530240*(smallPowMod 2 241 31 h:Int)+47568983115*(h:Int)+
          190272061680*4+2483132382924)%(241:Int)≠0 := by rw [hh]; decide
      exact N R
    · have R := adjacentLedgerResidue (m:=23) fit (by decide) led
      have N : (380549530240*(smallPowMod 2 23 31 h:Int)+47568983115*(h:Int)+
          190272061680*8+2483132382924)%(23:Int)≠0 := by rw [hh]; decide
      exact N R

theorem nineG12OlderAdjacentPhaseTwoBlockedFourBases {h j p v y U W i g b : Nat}
    (hh : h=20892+32256*j)
    (jc : j=4456 ∨ j=24219 ∨ j=30454 ∨ j=35269) (dep : i+1=h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*W=8*2^h+60)
    (older : CounterReach v y) (previous : CounterReach b 2)
    (route : TwoFarSource b 2 i 0 g v y) :
    False := by
  have gc := nineG12OlderAdjacentPhaseTwoFourOrEight hh dep hu pFrom mid e older previous route
  obtain ⟨Z,L⟩ := nineG12OlderAdjacentPhaseTwoLedger dep hu pFrom mid.1 e route
  exact nineG12AdjacentPhaseTwoNoFourBaseIndices hh jc gc L

#print axioms nineG12OlderAdjacentPhaseTwoBlockedFourBases
#print axioms nineG12AdjacentPhaseTwoNoFourBaseIndices
end BB6.F321
