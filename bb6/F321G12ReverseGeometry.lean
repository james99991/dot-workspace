import F321HFReverseGeometry
import F321G12AdjacentEightOneFar

set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace BB6.F321

/-- All estimates needed about the actual G12 Middle endpoint. -/
structure G12MassWindow (h W T : Nat) : Prop where
  lower : 13*2^h<10*T
  upper : 3*T<8*2^h
  reserve : 3*T+W<8*2^h
  lowerReserve : 8*2^h<6*T+(W+3*h+3)
  tight : 2800*(W+3*h+3)<2^h
  bank : 2^h<3000*W

private theorem g12MassWindowOfBounds {h W v y : Nat}
    (mass : 12*v+W+3*h+27=8*2^h) (middle : v<y ∧ y≤3*v)
    (tight : 2800*(W+3*h+3)<2^h) (bank : 2^h<3000*W) :
    G12MassWindow h W (hfSum (v,y)) := by
  change G12MassWindow h W (v+y+5)
  exact ⟨by omega,by omega,by omega,by omega,tight,bank⟩

private theorem g12BankBounds {h U W : Nat}
    (big : 1000000*(h+1000)<2^h)
    (uLo : 5*2^h<4*U) (uHi : 99*U<128*2^h)
    (e : 3*U+12289*W=8*2^h+60) :
    2800*(W+3*h+3)<2^h ∧ 2^h<3000*W := by omega

theorem g12ActualMiddleWindow {h j p U W v y : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v)
    (e : 3*U+12289*W=8*2^h+60) :
    G12MassWindow h W (hfSum (v,y)) := by
  have hm : 64≤h := by clear hu e pFrom; omega
  have big := adjacentAncestryPower hm
  obtain ⟨L,H,_⟩ := nineUBounds hu (powerDominates (Nat.le_trans (by decide : 32≤64) hm))
  obtain ⟨tight,bank⟩ := g12BankBounds big L H e
  exact g12MassWindowOfBounds (nineG12MiddleMass pFrom mid.1 e) mid.2 tight bank

private theorem leadingFarFixedLower {m q : Nat} {tail : List HFBlock} {s t : Nat × Nat}
    (qp : 1≤q) (qf : q≤4^m)
    (R : HFReverseRun (tail++[.far m]) t s) :
    (q-1)*hfSum t ≤
      q*(hfD s+(hfReverseFold (tail++[.far m])).sigma) :=
  hfLowerFraction (Nat.pow_pos (by decide)) qp qf (hfLeadingFarLower R)

/-- For an arbitrary number of later Far groups, the earlier High
depth is pinned under the stated total-mass guard. -/
theorem nineG12PinDepthAllWords {h W c i old m : Nat} {tail : List HFBlock}
    {s t : Nat × Nat}
    (win : G12MassWindow h W (hfSum t)) (phase : c=1 ∨ c=2)
    (mp : 0<m) (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun (tail++[.far m]) t s)
    (small : 131072*(hfReverseFold (tail++[.far m])).sigma≤2^h) :
    i+2=h ∨ i+1=h := by
  have qf := Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) (show 1≤m from mp)
  have L := leadingFarFixedLower (q:=4) (by decide) qf R
  have X := (hfHighBlockEdges H).2
  change hfD s=2^i*(c+3) at X
  have S := hfReverseSumLe R
  have St : hfD s≤hfSum t := by unfold hfD hfSum at *; omega
  have Lo : 5*2^h<8*hfD s := by have l := win.lower; omega
  have Hi : 3*hfD s<8*2^h := by have u := win.upper; omega
  have L' : h≤i+2 := by
    by_cases too : i+3≤h
    · have R := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) too
      rw [Nat.pow_add] at R
      change 2^i*8≤2^h at R
      rcases phase with rfl|rfl <;> omega
    · omega
  have H' : i<h := by
    by_cases too : h≤i
    · have R := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) too
      rcases phase with rfl|rfl <;> omega
    · omega
  omega

/-- At the lower depth the first Far block is limited to one move in
phase 1 and two moves in phase 2, regardless of the later word. -/
theorem nineG12LowDepthFarCount {h W c i old m : Nat} {tail : List HFBlock}
    {s t : Nat × Nat}
    (win : G12MassWindow h W (hfSum t)) (phase : c=1 ∨ c=2)
    (dep : i+2=h) (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun (tail++[.far m]) t s)
    (small : 131072*(hfReverseFold (tail++[.far m])).sigma≤2^h) :
    (c=1 ∧ m≤1) ∨ (c=2 ∧ m≤2) := by
  have D := (hfHighBlockEdges H).2
  change hfD s=2^i*(c+3) at D
  have P : 2^h=2^i*4 := by rw [←dep,Nat.pow_add] <;> rfl
  have lo := win.lower
  rcases phase with rfl|rfl
  · refine Or.inl ⟨rfl,?_⟩
    by_cases q : 2≤m
    · have Q := Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) q
      have L := leadingFarFixedLower (q:=16) (by decide) Q R
      omega
    · omega
  · refine Or.inr ⟨rfl,?_⟩
    by_cases q : 3≤m
    · have Q := Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) q
      have L := leadingFarFixedLower (q:=64) (by decide) Q R
      omega
    · omega

private theorem highGapFraction {q D T : Nat} (qp : 2≤q)
    (H : 4*q*D≤(3*q+1)*T) : 8*D≤7*T := by
  have A := Nat.mul_le_mul_left 2 H
  have L : 2*((3*q+1)*T)≤q*(7*T) := by
    have B : 2*(3*q+1)≤7*q := by omega
    have M := Nat.mul_le_mul_right T B
    calc
      _ = (2*(3*q+1))*T := by ac_rfl
      _ ≤ (7*q)*T := M
      _ = _ := by ac_rfl
  have E : 2*(4*q*D)=q*(8*D) := by
    calc
      _ = q*((2*4)*D) := by ac_rfl
      _ = _ := rfl
  rw [E] at A
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans A L) (by omega)

private theorem highGapPaysBank {q D P T W : Nat}
    (Hd : D=2*P) (upper : 4*q*D≤(3*q+1)*T) (R : 3*T+W<8*P)
    (qPos : 0<q) : q*W<T := by
  have A := Nat.mul_lt_mul_of_pos_left R qPos
  have E : 4*q*D=q*(8*P) := by
    rw [Hd]
    calc
      _ = q*((4*2)*P) := by ac_rfl
      _ = _ := rfl
  rw [E] at upper
  have L : (3*q+1)*T=q*(3*T)+T := by
    rw [Nat.add_mul,Nat.one_mul]
    ac_rfl
  rw [L] at upper
  rw [Nat.mul_add] at A
  omega

/-- The higher depth after one leading Far and a nonempty gap
is phase one with at most twelve High moves, with no small-sigma
assumption and regardless of the later word. -/
theorem nineG12HighDepthFirstGap {h W c i old k : Nat} {tail : List HFBlock}
    {s t : Nat × Nat}
    (win : G12MassWindow h W (hfSum t)) (phase : c=1 ∨ c=2)
    (dep : i+1=h) (kp : 0<k)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun (tail++[.high k,.far 1]) t s) :
    c=1 ∧ k≤12 := by
  have D := (hfHighBlockEdges H).2
  change hfD s=2^i*(c+3) at D
  have P : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  have F := hfLeadingFarGapUpper R
  change 4*2^k*hfD s≤(3*2^k+1)*hfSum t at F
  have Qp : 0<2^k := Nat.pow_pos (by decide)
  have Q2 : 2≤2^k := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) kp
  have ph : c=1 := by
    have B := highGapFraction Q2 F
    have u := win.upper
    rcases phase with rfl|rfl
    · rfl
    · omega
  subst c
  have d2 : hfD s=2*2^h := by omega
  have K := highGapPaysBank d2 F win.reserve Qp
  refine ⟨rfl,?_⟩
  by_cases q : 13≤k
  · have R := Nat.mul_le_mul_right W (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q)
    change 8192*W≤2^k*W at R
    have u := win.upper
    have b := win.bank
    omega
  · omega

private theorem growGapFactor {q T D a b cap' : Nat}
    (qp : 0<q) (cap : q≤cap')
    (bound : (a*q+3)*T≤b*q*D) :
    (a*cap'+3)*T≤(b*cap')*D := by
  have Q : q*(a*T)+3*T≤q*(b*D) := by
    have E : (a*q+3)*T=q*(a*T)+3*T := by rw [Nat.add_mul]; ac_rfl
    have F : b*q*D=q*(b*D) := by ac_rfl
    rwa [E,F] at bound
  have A : a*T≤b*D :=
    Nat.le_of_mul_le_mul_left (show q*(a*T)≤q*(b*D) by omega) qp
  let r := b*D-a*T
  have L : a*T+r=b*D := by
    dsimp [r]
    rw [Nat.add_comm,Nat.sub_add_cancel A]
  have K : 3*T≤q*r := by
    rw [←L,Nat.mul_add] at Q
    omega
  have F := Nat.mul_le_mul_right r cap
  have C := congrArg (fun u : Nat => cap'*u) L
  change cap'*(a*T+r)=cap'*(b*D) at C
  rw [Nat.mul_add cap' (a*T) r] at C
  have J : cap'*(b*D)=(b*cap')*D := by ac_rfl
  have J' : cap'*(a*T)=(a*cap')*T := by ac_rfl
  rw [J,J'] at C
  rw [Nat.add_mul]
  omega

/-- At the lower phase-one depth the first gap is at least thirteen
if a second Far follows and the mass guard holds, even if later
blocks are arbitrarily numerous. -/
theorem nineG12LowDepthFirstGap {h W i old m k : Nat} {tail : List HFBlock}
    {s t : Nat × Nat}
    (win : G12MassWindow h W (hfSum t)) (dep : i+2=h) (mp : 1≤m)
    (H : HFBlockReal (.high i) (old,1) s)
    (R : HFReverseRun (tail++[.far m,.high k,.far 1]) t s)
    (small : 131072*(hfReverseFold (tail++[.far m,.high k,.far 1])).sigma≤2^h) :
    13≤k := by
  have D := (hfHighBlockEdges H).2
  change hfD s=2^i*4 at D
  have E : 2^h=2^i*4 := by rw [←dep,Nat.pow_add] <;> rfl
  have T := hfLeadingSingleFarTwoGapLower mp R
  by_cases q : k≤12
  · have Q := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q
    change 2^k≤4096 at Q
    have U := growGapFactor (a:=12) (b:=16) (Nat.pow_pos (by decide)) Q T
    have lo := win.lower
    have slow := win.lowerReserve
    have tight := win.tight
    omega
  · omega

/-- The other shallow arm, a phase-two reset followed by exactly
two Far moves in the first group, cannot have a short first gap
when another Far group follows and the mass guard holds. -/
theorem nineG12LowPhaseTwoDoubleFarFirstGap {h W i old m k : Nat} {tail : List HFBlock}
    {s t : Nat × Nat}
    (win : G12MassWindow h W (hfSum t)) (dep : i+2=h) (mp : 1≤m)
    (H : HFBlockReal (.high i) (old,2) s)
    (R : HFReverseRun (tail++[.far m,.high k,.far 2]) t s)
    (small : 131072*(hfReverseFold (tail++[.far m,.high k,.far 2])).sigma≤2^h) :
    10≤k := by
  have D := (hfHighBlockEdges H).2
  change hfD s=2^i*5 at D
  have E : 2^h=2^i*4 := by rw [←dep,Nat.pow_add] <;> rfl
  have T := hfLeadingTwoGroupsLower mp R
  change (60*2^k+3)*hfSum t≤64*2^k*(hfD s+
    (hfReverseFold (tail++[.far m,.high k,.far 2])).sigma) at T
  by_cases q : k≤9
  · have Q := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q
    change 2^k≤512 at Q
    have U := growGapFactor (a:=60) (b:=64) (Nat.pow_pos (by decide)) Q T
    have lo := win.lower
    have slow := win.lowerReserve
    have tight := win.tight
    omega
  · omega

#print axioms nineG12LowPhaseTwoDoubleFarFirstGap
#print axioms g12ActualMiddleWindow
#print axioms nineG12PinDepthAllWords
#print axioms nineG12LowDepthFarCount
#print axioms nineG12HighDepthFirstGap
#print axioms nineG12LowDepthFirstGap
end BB6.F321
