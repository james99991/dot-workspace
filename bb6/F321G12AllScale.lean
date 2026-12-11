import F321G12MovingCut
import F321G12OlderBounds

set_option maxHeartbeats 1300000
namespace BB6.F321

/-- All-scale cut on a genuine older one-Far route, with the older phase
    retained rather than folded into a worst-case coefficient. -/
theorem nineG12OlderMixedAllScale {h j p v y U W c i g Z b : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*W=8*2^h+60)
    (older : CounterReach v y)
    (hc : c=1 ∨ c=2) (zp : 4≤Z) (prod : y+3=2^g*Z)
    (hf : 3*(v+2)+3*(y+3)+Z=4*((c+3)*2^i)+3*g+24)
    (bmass : b+c+i+g+11=v+2+(y+3))
    (previous : CounterReach b c) (even : b%2=0) :
    (i+2=h ∧ 3*g<h+36 ∧
      (0<g → (c=1 ∧ nineG12ScaleBound h g 25370689600) ∨
              (c=2 ∧ nineG12ScaleBound h g 38055493712))) ∨
      (i+1=h ∧ c=1 ∧ (g=3 ∨ g=11)) := by
  rcases nineG12OlderMixedRouteBounds hh hu pFrom mid e older hc zp prod hf bmass previous even with
    ⟨dep,third⟩|high
  · refine Or.inl ⟨dep,third,?_⟩
    intro gp
    have gh : g≤h := by
      clear hu pFrom mid e hc hf bmass prod even previous older zp
      omega
    have M := nineG12MiddleMass pFrom mid.1 e
    rcases hc with rfl|rfl
    · exact Or.inl ⟨rfl,nineG12LowerScaleCut gp gh (Or.inl rfl)
        (nineG12OlderLowOneLedger hu e M dep prod (by simpa [← Nat.mul_assoc] using hf))⟩
    · exact Or.inr ⟨rfl,nineG12LowerScaleCut gp gh (Or.inr rfl)
        (nineG12OlderLowTwoLedger hu e M dep prod (by simpa [← Nat.mul_assoc] using hf))⟩
  · exact Or.inr high

#print axioms nineG12OlderMixedAllScale
end BB6.F321
