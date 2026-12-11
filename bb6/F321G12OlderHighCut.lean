import F321G12EqualCuts
import F321G12Residues

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace BB6.F321

/-- The shortest surviving one-Far route has a sparse index
condition. If its still older Middle also follows only Highs from
an authentic reset, two entire index classes and 49 of 64
small residue classes are impossible. -/
theorem nineG12OlderHighCut {h j p b c n v y U Y : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Y)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (eq : 3*U+12289*Y=8*2^h+60)
    (hc : c=1 ∨ c=2)
    (older : CounterReach v y)
    (highs : ∀ i<n, highBlockGood b c i)
    (runH : run n (b,c)=some (v,y))
    (previous : CounterReach b c) :
    (j%49156=4456 ∨ j%49156=24219) ∧
    (j%64=0 ∨ j%64=4 ∨ j%64=15 ∨ j%64=16 ∨ j%64=19 ∨ j%64=20 ∨
     j%64=27 ∨ j%64=31 ∨ j%64=32 ∨ j%64=35 ∨ j%64=39 ∨ j%64=43 ∨
     j%64=48 ∨ j%64=51 ∨ j%64=55) := by
  have E := nineG12IndexCut hh hu eq
  have allowed : j%49156=4456 ∨ j%49156=24219 := by
    rcases E with H|H|H|H
    · exact Or.inl H
    · exact Or.inr H
    · have R : j%4=2 := by
        have S : (j%49156)%4=2 := by rw [H]
        rwa [Nat.mod_mod_of_dvd _ (by decide : 4∣49156)] at S
      exact False.elim (nineG12PreviousHighNoReset hh hu pFrom mid eq hc older highs runH
        (Or.inr (Or.inl R)) previous)
    · have R : j%4=1 := by
        have S : (j%49156)%4=1 := by rw [H]
        rwa [Nat.mod_mod_of_dvd _ (by decide : 4∣49156)] at S
      exact False.elim (nineG12PreviousHighNoReset hh hu pFrom mid eq hc older highs runH
        (Or.inl R) previous)
  obtain ⟨rfl,_,anchor⟩ := nineG12EarlierHighs hh hu pFrom mid eq hc older highs runH
  obtain ⟨z,r,big,phase,res⟩ := nineG12EqualAncestor hh hu eq pFrom mid.1 anchor previous
  exact ⟨allowed,g12EqualAllowed64 (j:=j) big phase res r⟩

#print axioms nineG12OlderHighCut
end BB6.F321
