import F321G12LeadingTowerBound
import F321G12ReversePhase

set_option maxHeartbeats 600000
namespace BB6.F321

private theorem hfFoldWidth (tail : List HFBlock) (bits : List Bool) :
    (tail.foldl hfPrependBlockBits bits).length=
      bits.length+hfHighTotal tail+2*hfFarCount tail := by
  induction tail generalizing bits with
  | nil => simp [hfHighTotal,hfFarCount]
  | cons b tail ih =>
    rw [List.foldl_cons,ih]
    cases b <;> simp only [hfPrependBlockBits,hfBlockBits,List.length_append,
      List.length_replicate,hfHighTotal,hfFarCount] <;> omega

theorem hfBinaryWidth (tail : List HFBlock) :
    (hfForwardBits tail).length=hfHighTotal tail+2*hfFarCount tail := by
  simpa [hfForwardBits] using hfFoldWidth tail []

private theorem g12TowerTargetPhase {p v y : Nat} (P : p%24=6)
    (pm : p=4*v+6) (oddGap : (y-v)%2=1) (vl : v<y) (reach : CounterReach v y) :
    (y+3)%3=1 := by
  have pol := authenticCounterPolarity reach
  unfold CounterPolarity at pol
  omega

private theorem hfCountHighSnocFar (tail : List HFBlock) (m : Nat) :
    hfHighTotal (tail++[.far m])=hfHighTotal tail := by
  induction tail with
  | nil => rfl
  | cons b rest ih => cases b <;> simp [hfHighTotal,ih]

private theorem hfLeadingEvenPick {c i D y : Nat} {tail : List HFBlock}
    (phase : c=1 ∨ c=2) (odd : i%2=1)
    (even : (hfForwardBits tail).length%2=0)
    (D0 : D=2^i*(c+3)) (E : (y+3)%3=(2^(hfHighTotal tail)*D)%3)
    (X : (y+3)%3=1) : c=2 := by
  have W := hfBinaryWidth tail
  have N : (hfHighTotal tail+i)%2≠0 := by omega
  rw [D0,←Nat.mul_assoc,←Nat.pow_add,Nat.mul_mod,powerTwoModThree,ite_eq_right N] at E
  omega

/-- At least three leading Far moves followed by any even-width guarded
suffix of cost at most h force the higher phase-two origin. -/
theorem nineG12LargeLeadingEvenPhase {h j p U W old c i v y m : Nat}
    {s : Nat×Nat} {tail : List HFBlock}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*W=8*2^h+60)
    (reach : CounterReach v y) (phase : c=1 ∨ c=2)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun (tail++[.far m]) (v,y) s)
    (mp : 3≤m) (even : (hfForwardBits tail).length%2=0)
    (cost : (hfReverseFold tail).sigma≤h) :
    i+1=h ∧ c=2 ∧ 4*hfD s=10*2^h ∧ 2*m≤h := by
  have P := nineG12PhaseOneMod24 hh hu pFrom e
  have win := g12ActualMiddleWindow hh hu pFrom ⟨mid.1,mid.2.1,mid.2.2.1⟩ e
  have X := g12TowerTargetPhase P mid.1 mid.2.2.2 mid.2.1 reach
  clear hu e pFrom U mid P p
  have hm : 64≤h := by omega
  have power := adjacentAncestryPower hm
  obtain ⟨dep,width⟩ := nineG12LeadingTowerPinDepth hm win phase H R (by omega) cost
  have sg : (hfReverseFold (tail++[.far m])).sigma=(hfReverseFold tail).sigma+6*m := by
    rw [hfFoldAppendFar]; rfl
  have guard : 131072*(hfReverseFold (tail++[.far m])).sigma≤2^h := by omega
  have hi : i+1=h := by
    cases dep with
    | inl lo =>
      have Z := nineG12LowDepthFarCount win phase lo H R guard
      omega
    | inr high => exact high
  have E := hfReverseModThree R
  rw [hfCountHighSnocFar] at E
  change (y+3)%3=(2^(hfHighTotal tail)*hfD s)%3 at E
  have D := (hfHighBlockEdges H).2
  change hfD s=2^i*(c+3) at D
  have I : i%2=1 := by omega
  have c2 := hfLeadingEvenPick phase I even D E X
  have ph : 2^h=2^i*2 := by rw [←hi,Nat.pow_succ]
  refine ⟨hi,c2,?_,width⟩
  rw [D,c2,ph]
  omega

/-- The arithmetic cut specializes to q=10 for any even-width suffix
after a leading burst of three or more Far moves. -/
theorem nineG12LargeLeadingEvenCut {h j p U W old c i v y m : Nat}
    {s : Nat×Nat} {tail : List HFBlock}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*W=8*2^h+60)
    (reach : CounterReach v y) (phase : c=1 ∨ c=2)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun (tail++[.far m]) (v,y) s)
    (mp : 3≤m) (even : (hfForwardBits tail).length%2=0)
    (cost : (hfReverseFold tail).sigma≤h)
    (cost3 : ((hfReverseFold tail).sigma:Int)%3≠1) :
    let C := hfComplement tail
    let w := (hfForwardBits tail).length+2*m
    let K := (2:Int)^w-C
    let A := hfTowerD C 10*C^(h/w)
    let B : Int := (hfTowerW tail h m).natAbs
    2*m≤h ∧ K*(12684804112*((s.1:Int)+2))=
      hfTowerD C 10*(2:Int)^h+hfTowerW tail h m ∧
      (K≤C ∨ K≤2*B ∨ K≤2*(A*C) ∨ K≤8*(A*B)) := by
  obtain ⟨hi,c2,E,width⟩ := nineG12LargeLeadingEvenPhase hh hu pFrom mid e reach phase H R mp even cost
  obtain ⟨q,_,D,L⟩ := nineG12LeadingTowerLedger hu pFrom mid.1 e phase (Or.inr hi) H R
  obtain ⟨_,_,n,_,DN,cut⟩ :=
    nineG12LeadingTowerCut hh hu pFrom ⟨mid.1,mid.2.1,mid.2.2.1⟩ e phase H R
      (Nat.lt_of_lt_of_le (by decide : 0<3) mp) cost even cost3
  have P : 0<(2:Nat)^h := Nat.pow_pos (by decide)
  have eq {k : Nat} (T : 4*hfD s=k*2^h) : k=10 :=
    Nat.eq_of_mul_eq_mul_right P (T.symm.trans E)
  rw [eq D] at L
  rw [eq DN] at cut
  exact ⟨width,L,cut⟩

#print axioms nineG12LargeLeadingEvenCut
#print axioms hfBinaryWidth
#print axioms nineG12LargeLeadingEvenPhase
end BB6.F321
