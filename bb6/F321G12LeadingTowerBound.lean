import F321G12LeadingTower

set_option maxHeartbeats 600000
namespace BB6.F321

private theorem g12TowerComplementNat (tail : List HFBlock) :
    0≤hfComplement tail := by
  have E := Int.ofNat_le.mpr (hfReverseFoldBounds tail).1
  simp only [Int.natCast_add] at E
  unfold hfComplement
  omega

private theorem g12TowerModulusPos (tail : List HFBlock) {m : Nat} (_mp : 0<m) :
    0<(2:Int)^((hfForwardBits tail).length+2*m)-hfComplement tail := by
  have D := congrArg (fun n : Nat => (n:Int)) (hfReverseBitsExact tail).2
  simp only [Int.natCast_pow] at D
  change ((hfReverseFold tail).delta:Int)=(2:Int)^(hfForwardBits tail).length at D
  have f : 1≤(2:Int)^(2*m) := Int.pow_pos (by decide)
  rw [Int.pow_add,←D]
  have E := Int.mul_le_mul_of_nonneg_left f (show 0≤((hfReverseFold tail).delta:Int) from Int.natCast_nonneg _)
  rw [Int.mul_one] at E
  unfold hfComplement
  have A := Int.natCast_nonneg (hfReverseFold tail).alpha
  omega

/-- Even binary suffix width makes C divisible by three.
For the G12 scale, the remaining constant reduces to 1−suffixCost. -/
theorem nineG12LeadingTowerResidues (tail : List HFBlock) {h m j : Nat}
    (hh : h=20892+32256*j)
    (even : (hfForwardBits tail).length%2=0) :
    (hfComplement tail)%3=0 ∧
      (hfTowerW tail h m)%3=(1-((hfReverseFold tail).sigma:Int))%3 := by
  let l := hfReverseFold tail
  have E := congrArg (fun n : Nat => (n:Int)) (hfReverseBitsExact tail).2
  simp only [Int.natCast_pow] at E
  change (l.delta:Int)=(2:Int)^(hfForwardBits tail).length at E
  have D : (l.delta:Int)%3=1 := by rw [E,complementaryPowModThree,ite_eq_left even]
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hfReverseTernary tail
  change l.alpha=3*a at ha
  change l.beta=3*b at hb
  have A : (l.alpha:Int)=3*(a:Int) := by
    have X := congrArg (fun n : Nat => (n:Int)) ha
    simp only [Int.natCast_mul] at X
    exact X
  have B : (l.beta:Int)=3*(b:Int) := by
    have X := congrArg (fun n : Nat => (n:Int)) hb
    simp only [Int.natCast_mul] at X
    exact X
  have C : (hfComplement tail)%3=0 := by
    change ((l.delta:Int)-(l.alpha:Int)-1)%3=0
    clear hh even ha hb B E
    omega
  refine ⟨C,?_⟩
  have H : (h:Int)=3*(6964+10752*(j:Int)) := by
    have H := congrArg (fun n : Nat => (n:Int)) hh
    simp only [Int.natCast_add,Int.natCast_mul] at H
    omega
  have d : (l.delta:Int)=3*((l.delta:Int)/3)+1 := by have Z := Int.emod_add_mul_ediv (l.delta:Int) 3; omega
  have c : hfComplement tail=3*(hfComplement tail/3) := by
    have Z := Int.emod_add_mul_ediv (hfComplement tail) 3
    omega
  change (12684804112*(hfComplement tail*((l.sigma:Int)+6*(m:Int))+(l.beta:Int)-
    (l.delta:Int)*(l.sigma:Int))-3171265541*(h:Int)-3176666228)%3=
      (1-(l.sigma:Int))%3
  rw [B,H]
  -- Keep the canonical quotient as an independent term for ring normalization.
  have S : 12684804112*(hfComplement tail*((l.sigma:Int)+6*(m:Int))+3*(b:Int)-
      (l.delta:Int)*(l.sigma:Int))-3171265541*(3*(6964+10752*(j:Int)))-3176666228 =
      1-(l.sigma:Int)+3*(12684804112*(hfComplement tail/3*((l.sigma:Int)+6*(m:Int))+
      b-(l.delta:Int)/3*(l.sigma:Int))-4228268037*(l.sigma:Int)-
      3171265541*(6964+10752*(j:Int))-1058888743) := by
    grind
  rw [S,Int.add_mul_emod_self_left]

/-- A fixed suffix with even width and cost not 1 mod three permits
a uniform bound on the leading Far burst of any G12 Middle origin. -/
theorem nineG12LeadingTowerCut {h j p U W old c i v y m : Nat}
    {tail : List HFBlock} {s : Nat×Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v)
    (e : 3*U+12289*W=8*2^h+60)
    (phase : c=1 ∨ c=2)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun (tail++[.far m]) (v,y) s)
    (mp : 0<m) (cost : (hfReverseFold tail).sigma≤h)
    (even : (hfForwardBits tail).length%2=0)
    (cost3 : ((hfReverseFold tail).sigma:Int)%3≠1) :
    (i+2=h ∨ i+1=h) ∧ 2*m≤h ∧
      ∃ q, (q=4 ∨ q=5 ∨ q=8 ∨ q=10) ∧ 4*hfD s=q*2^h ∧
        let C := hfComplement tail
        let w := (hfForwardBits tail).length+2*m
        let K := (2:Int)^w-C
        let A := hfTowerD C q*C^(h/w)
        let B : Int := (hfTowerW tail h m).natAbs
        K≤C ∨ K≤2*B ∨ K≤2*(A*C) ∨ K≤8*(A*B) := by
  let C := hfComplement tail
  let w := (hfForwardBits tail).length+2*m
  let K := (2:Int)^w-C
  let Wm := hfTowerW tail h m
  let B : Int := Wm.natAbs
  have hm : 64≤h := by clear hu e pFrom; omega
  have win := g12ActualMiddleWindow hh hu pFrom mid e
  obtain ⟨dep,width⟩ := nineG12LeadingTowerPinDepth hm win phase H R mp cost
  obtain ⟨q,qr,Dq,L⟩ := nineG12LeadingTowerLedger hu pFrom mid.1 e phase dep H R
  let A := hfTowerD C q*C^(h/w)
  let u := (2:Int)^(h%w)
  let v' := (2:Int)^(w-h%w)
  change K*(12684804112*((s.1:Int)+2))=hfTowerD C q*(2:Int)^h+Wm at L
  have wp : 0<w := by dsimp [w]; omega
  have Cp := g12TowerComplementNat tail
  have kp := g12TowerModulusPos tail mp
  have zp : 0<12684804112*((s.1:Int)+2) := by have H := Int.natCast_nonneg s.1; omega
  have A0 : 0≤A := by
    have q0 := Int.natCast_nonneg q
    apply Int.mul_nonneg _ (Int.pow_nonneg Cp)
    change 0≤8456175616+3171201028*hfComplement tail*(q:Int)
    exact Int.add_nonneg (by decide)
      (Int.mul_nonneg (Int.mul_nonneg (show (0:Int)≤3171201028 by decide) Cp) q0)
  obtain ⟨C3,E⟩ := nineG12LeadingTowerResidues tail hh even
  have W3 : Wm%3≠0 := by
    change hfTowerW tail h m%3≠0
    rw [E]
    clear hu pFrom e mid L
    omega
  obtain ⟨prod,d1,d2⟩ := towerComplementDividends wp L
  obtain ⟨n1,n2⟩ := towerComplementNonzero wp kp zp C3 W3 L
  have blo : -B≤Wm := by
    have J := Int.le_natAbs (a:=-Wm)
    rw [Int.natAbs_neg] at J
    dsimp [B]; omega
  have bhi : Wm≤B := Int.le_natAbs
  exact ⟨dep,width,q,qr,Dq,towerDualSize kp A0 Cp (Int.pow_pos (by decide)) (Int.pow_pos (by decide))
    blo bhi prod d1 d2 n1 n2⟩

#print axioms nineG12LeadingTowerResidues
#print axioms nineG12LeadingTowerCut
end BB6.F321
