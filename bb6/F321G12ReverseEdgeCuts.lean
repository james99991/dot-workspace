import F321G12ReversePhase

set_option maxHeartbeats 450000
namespace BB6.F321

private theorem g12FinalV16 {h j p U W v : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6) : (v+2)%16=8 := by
  have Ures := nineUres hh hu
  clear hu
  omega

/-- The companion case with no final High block: a G12 Middle
cannot have two or more consecutive Far moves immediately before it. -/
theorem nineG12TerminalFarSingle {h j p U W v y m : Nat}
    {rest : List HFBlock} {s : Nat × Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6) (mp : 0<m)
    (R : HFReverseRun (.far m::rest) (v,y) s) :
    m=1 := by
  have V := g12FinalV16 hh hu pFrom pm
  cases R with
  | @cons _ _ _ a _ E tail =>
    obtain ⟨good,out⟩ := E
    have H := farGuardBlock m a.1 a.2 good
    dsimp only at H
    rw [out] at H
    simp only [Option.some.injEq,Prod.mk.injEq] at H
    have P := Nat.mul_le_mul_left (a.1+2) (show 1≤4^m from Nat.pow_pos (by decide))
    rw [Nat.mul_one] at P
    have Q : v+2=(a.1+2)*4^m := by
      have A := H.2.1
      clear hu pFrom hh pm V good out tail H
      omega
    by_cases mo : 2≤m
    · have R : m=2+(m-2) := by omega
      rw [R,Nat.pow_add] at Q
      have C : v+2=16*((a.1+2)*4^(m-2)) := by
        calc
          _ = (a.1+2)*(16*4^(m-2)) := Q
          _ = _ := by ac_rfl
      rw [C,Nat.mul_mod_right] at V
      contradiction
    · omega

/-- The leading-gap inequality retains the cost already spent,
instead of granting the first Far block the final endpoint mass. -/
theorem hfLeadingFarGapWithLoss {m k : Nat} {tail : List HFBlock} {s t : Nat × Nat}
    (R : HFReverseRun (tail++[.high k,.far m]) t s) :
    let sigma := (hfReverseFold (tail++[.high k,.far m])).sigma
    let f := 4^m
    let q := 2^k
    f*q*hfD s+(f-1)*q*sigma+6*m*q≤((f-1)*q+1)*hfSum t := by
  let sigma := (hfReverseFold (tail++[.high k,.far m])).sigma
  let f : Nat := 4^m
  let q : Nat := 2^k
  obtain ⟨u,T,E⟩ := hfReverseSplit R
  have E' : HFReverseRun ([.high k]++[.far m]) u s := E
  obtain ⟨v,H,F⟩ := hfReverseSplit E'
  have M : hfSum s+sigma=hfSum t := (hfReverseFoldSound R).1
  obtain ⟨SM,Q⟩ := hfFarBlockEdges (hfReverseSingle F)
  obtain ⟨_,D⟩ := hfHighBlockEdges (hfReverseSingle H)
  have UT := hfReverseSumLe T
  have U : hfD u≤hfSum t := by unfold hfD hfSum at *; omega
  have Fp : 1≤f := Nat.pow_pos (by decide)
  have F1 := Nat.sub_add_cancel Fp
  have E0 : f*hfD s+(f-1)*sigma+6*m=hfD v+(f-1)*hfSum t := by
    change f*hfD s+6*m*f=hfD v+(f-1)*hfSum v at Q
    clear R H F E E' T D U UT
    grind
  have EL := congrArg (fun x : Nat => q*x) E0
  change q*(f*hfD s+(f-1)*sigma+6*m)=q*(hfD v+(f-1)*hfSum t) at EL
  have Q1 : q*hfD v=hfD u := D.symm
  have E1 : f*q*hfD s+(f-1)*q*sigma+6*m*q = hfD u+(f-1)*q*hfSum t := by
    clear R H F E E' T D U UT SM Fp F1 E0
    grind
  change f*q*hfD s+(f-1)*q*sigma+6*m*q≤((f-1)*q+1)*hfSum t
  rw [E1,Nat.add_mul,Nat.one_mul,Nat.add_comm (hfD u)]
  exact Nat.add_le_add_left U _

/-- In the high phase-one arm with first Far size one, larger
first High gaps leave a reciprocally smaller intervening mass budget.
This bound does not assume the small-mass guard. -/
theorem nineG12HighPhaseOneGapLoss {h W old i k : Nat} {tail : List HFBlock} {s t : Nat × Nat}
    (win : G12MassWindow h W (hfSum t)) (dep : i+1=h)
    (H : HFBlockReal (.high i) (old,1) s)
    (R : HFReverseRun (tail++[.high k,.far 1]) t s) :
    let sigma := (hfReverseFold (tail++[.high k,.far 1])).sigma
    2^k*(3*sigma+W+6)<hfSum t := by
  let sigma := (hfReverseFold (tail++[.high k,.far 1])).sigma
  let q : Nat := 2^k
  have P : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  have D := (hfHighBlockEdges H).2
  change hfD s=2^i*4 at D
  have D2 : hfD s=2*2^h := by omega
  have E := hfLeadingFarGapWithLoss R
  change 4*q*hfD s+3*q*sigma+6*q≤(3*q+1)*hfSum t at E
  have S : 4*q*hfD s=q*(8*2^h) := by
    rw [D2]
    calc
      _ = q*((4*2)*2^h) := by ac_rfl
      _ = _ := rfl
  have L : (3*q+1)*hfSum t=q*(3*hfSum t)+hfSum t := by
    rw [Nat.add_mul,Nat.one_mul]
    ac_rfl
  have N := Nat.mul_lt_mul_of_pos_left win.reserve
    (show 0<q from Nat.pow_pos (by decide))
  rw [Nat.mul_add q (3*hfSum t) W] at N
  rw [S,L] at E
  change q*(3*sigma+W+6)<hfSum t
  have F : q*(3*sigma+W+6)=3*q*sigma+q*W+6*q := by
    rw [Nat.mul_add q (3*sigma+W) 6,Nat.mul_add q (3*sigma) W]
    ac_rfl
  rw [F]
  clear R win H dep D2 D P S L
  omega

#print axioms nineG12HighPhaseOneGapLoss
#print axioms nineG12TerminalFarSingle
#print axioms hfLeadingFarGapWithLoss
end BB6.F321
