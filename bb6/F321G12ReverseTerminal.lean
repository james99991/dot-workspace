import F321HFReverseTerminal
import F321G12ReverseGeometry
import F321G12TwoFarCut
import F321MovingBase

set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace BB6.F321

def hfGeneratedD (ell width q : Nat) : Int :=
  12684804112*(2:Int)^width*(q:Int)-25368526848*(ell:Int)

def hfGeneratedW (ell beta h g : Nat) : Int :=
  (ell:Int)*(9513796623*(h:Int)+9529998684)+
    12684804112*((3*(ell:Int))*(g:Int)+(beta:Int))

private theorem g12ShiftedFirstCast {h v U W : Nat}
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (e : 3*U+12289*W=8*2^h+60)
    (M : 12*v+W+3*h+27=8*2^h) :
    38054412336*((v:Int)+2)+9513796623*(h:Int)+9529998684=
      25368526848*(2:Int)^h := by
  have P := scaleCastMass M
  have W' := twoFarLinearW (scaleCastU hu) (scaleCastW e)
  have E := congrArg (fun x : Int => 3171201028*x) P
  change 3171201028*(12*((v:Int)+2)+(W:Int)+3*(h:Int)+3)=3171201028*(8*(2:Int)^h) at E
  clear hu e M P
  grind

private theorem g12GeneratedElimination {h g ell beta width q : Nat} {V D Z : Int}
    (depth : 4*D=(q:Int)*(2:Int)^h)
    (Vlin : 38054412336*V+9513796623*(h:Int)+9529998684=25368526848*(2:Int)^h)
    (loc : (((3*(ell:Int))*(2:Int)^g)+1)*Z+(3*(ell:Int))*V=
      (4*(2:Int)^width)*D+(3*(ell:Int))*(g:Int)+(beta:Int)) :
    (((3*(ell:Int))*(2:Int)^g)+1)*(12684804112*Z)=
      hfGeneratedD ell width q*(2:Int)^h+hfGeneratedW ell beta h g := by
  have E := congrArg (fun x : Int => 12684804112*x) loc
  have L := congrArg (fun x : Int => (ell:Int)*x) Vlin
  have D' := congrArg (fun x : Int => 12684804112*(2:Int)^width*x) depth
  unfold hfGeneratedD hfGeneratedW
  clear loc Vlin depth
  grind

private theorem hfFourTimesDepth {h i c old : Nat} {s : Nat × Nat}
    (phase : c=1 ∨ c=2) (dep : i+2=h ∨ i+1=h)
    (H : HFBlockReal (.high i) (old,c) s) :
    ∃ q, (q=4 ∨ q=5 ∨ q=8 ∨ q=10) ∧ 4*hfD s=q*2^h := by
  have F := (hfHighBlockEdges H).2
  change hfD s=2^i*(c+3) at F
  rcases dep with low|high
  · have P : 2^h=2^i*4 := by rw [←low,Nat.pow_add] <;> rfl
    rcases phase with rfl|rfl
    · refine ⟨4,Or.inl rfl,?_⟩
      rw [F,P] <;> ac_rfl
    · refine ⟨5,Or.inr (Or.inl rfl),?_⟩
      rw [F,P] <;> ac_rfl
  · have P : 2^h=2^i*2 := by rw [←high,Nat.pow_succ]
    rcases phase with rfl|rfl
    · refine ⟨8,Or.inr (Or.inr (Or.inl rfl)),?_⟩
      rw [F,P]
      calc
        _ = (4*4)*(2^i) := by ac_rfl
        _ = (8*2)*(2^i) := rfl
        _ = _ := by ac_rfl
    · refine ⟨10,Or.inr (Or.inr (Or.inr rfl)),?_⟩
      rw [F,P]
      calc
        _ = (4*5)*(2^i) := by ac_rfl
        _ = (10*2)*(2^i) := rfl
        _ = _ := by ac_rfl

private theorem hfGeneratedPositive {ell width q : Nat}
    (ep : 0<ell) (qr : q=4 ∨ q=5 ∨ q=8 ∨ q=10)
    (E : 3*ell+1≤4*2^width) :
    0<hfGeneratedD ell width q := by
  have nr : 4≤q := by omega
  have X : (4:Int)≤(q:Int) := Int.ofNat_le.mpr nr
  have fp : 0<(2:Int)^width := Int.pow_pos (by decide)
  have M := Int.mul_le_mul_of_nonneg_left X (Int.le_of_lt fp)
  rw [Int.mul_comm ((2:Int)^width) 4] at M
  have R := Int.ofNat_le.mpr E
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at R
  change 3*(ell:Int)+1≤4*(2:Int)^width at R
  have J : 3*(ell:Int)≤(2:Int)^width*q := by omega
  have B := Int.mul_le_mul_of_nonneg_left J (show 0≤(12684804112:Int) by decide)
  unfold hfGeneratedD
  rw [Int.mul_assoc]
  omega

private theorem hfPowerTwoModThree (n : Nat) :
    (2:Int)^n%3=1 ∨ (2:Int)^n%3=2 := by
  induction n with
  | zero => exact Or.inl (by decide)
  | succ n ih =>
    rw [Int.pow_succ,Int.mul_emod]
    rcases ih with H|H
    · exact Or.inr (by rw [H]; decide)
    · exact Or.inl (by rw [H]; decide)

private theorem hfGeneratedDModThree {ell width q : Nat}
    (qr : q=4 ∨ q=5 ∨ q=8 ∨ q=10) :
    hfGeneratedD ell width q%3≠0 := by
  unfold hfGeneratedD
  rw [Int.sub_emod,Int.mul_emod (12684804112*2^width) (q:Int),Int.mul_emod 12684804112 (2^width),
    Int.mul_emod 25368526848 (ell:Int)]
  simp only [show (12684804112:Int)%3=1 by decide,show (25368526848:Int)%3=0 by decide,
    Int.one_mul,Int.zero_mul,Int.zero_emod,Int.sub_zero,Int.emod_emod]
  rcases qr with rfl|rfl|rfl|rfl <;> rcases hfPowerTwoModThree width with H|H <;> rw [H] <;> decide

private theorem hfGeneratedWModThree {ell beta h g : Nat} (beta3 : 3∣beta) :
    hfGeneratedW ell beta h g%3=0 := by
  obtain ⟨k,hk⟩ := beta3
  have V := congrArg (fun n : Nat => (n:Int)) hk
  simp only [Int.natCast_mul] at V
  change (beta:Int)=3*(k:Int) at V
  have K : hfGeneratedW ell beta h g=3*((ell:Int)*(3171265541*(h:Int)+3176666228)+
      12684804112*((ell:Int)*(g:Int)+(k:Int))) := by
    unfold hfGeneratedW
    rw [V]
    grind
  rw [K,Int.mul_emod_right]

/-- Coefficients generated from any guarded inner word with at least
one Far satisfy the exact G12 moving ledger. -/
theorem nineG12GeneratedTerminalLedger {h p U W old c i g v y : Nat}
    {inner : List HFBlock} {s : Nat × Nat}
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (e : 3*U+12289*W=8*2^h+60)
    (phase : c=1 ∨ c=2) (dep : i+2=h ∨ i+1=h)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun (.high g::inner) (v,y) s)
    (far : 0<hfFarCount inner) :
    ∃ width ell q Z : Nat,
      (hfReverseFold inner).delta=4*2^width ∧ (hfReverseFold inner).alpha=3*ell ∧
      0<hfGeneratedD ell width q ∧ hfGeneratedD ell width q%3≠0 ∧
      hfGeneratedW ell (hfReverseFold inner).beta h g%3=0 ∧
      ((3*(ell:Int))*(2:Int)^g+1)*(12684804112*(Z:Int))=
        hfGeneratedD ell width q*(2:Int)^h+hfGeneratedW ell (hfReverseFold inner).beta h g := by
  let l := hfReverseFold inner
  obtain ⟨Z,_,_,E⟩ := hfTerminalHighLedger R
  obtain ⟨width,δ⟩ := hfFarDeltaFour far
  obtain ⟨alpha3,beta3⟩ := hfReverseTernary inner
  obtain ⟨ell,α⟩ := alpha3
  obtain ⟨q,qr,depth⟩ := hfFourTimesDepth phase dep H
  have B := (hfReverseFoldBounds inner).1
  have lp := hfPositiveAlpha far
  change 0<l.alpha at lp
  change l.alpha+1≤l.delta at B
  change l.alpha=3*ell at α
  change l.delta=4*2^width at δ
  have ep : 0<ell := by omega
  have E' : (3*ell*2^g+1)*Z+3*ell*(v+2)=(4*2^width)*hfD s+(3*ell)*g+l.beta := by
    change (l.alpha*2^g+1)*Z+l.alpha*(v+2)=l.delta*hfD s+l.alpha*g+l.beta at E
    rwa [δ,α] at E
  have EL := congrArg (fun n : Nat => (n:Int)) E'
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow] at EL
  change ((3*(ell:Int))*2^g+1)*(Z:Int)+(3*(ell:Int))*((v:Int)+2)=
    (4*(2:Int)^width)*(hfD s:Int)+(3*(ell:Int))*(g:Int)+(l.beta:Int) at EL
  have DP := congrArg (fun n : Nat => (n:Int)) depth
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow] at DP
  change 4*(hfD s:Int)=(q:Int)*(2:Int)^h at DP
  exact ⟨width,ell,q,Z,δ,α,hfGeneratedPositive ep qr (by omega),hfGeneratedDModThree qr,
    hfGeneratedWModThree beta3,g12GeneratedElimination DP
      (g12ShiftedFirstCast hu e (nineG12MiddleMass pFrom pm e)) EL⟩

/-- All-scale moving bound for every fixed inner block sequence,
not just precomputed one- or two-Far words. -/
theorem nineG12GeneratedTerminalMovingBound {h p U W old c i g v y : Nat}
    {inner : List HFBlock} {s : Nat × Nat}
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (e : 3*U+12289*W=8*2^h+60)
    (phase : c=1 ∨ c=2) (dep : i+2=h ∨ i+1=h)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun (.high g::inner) (v,y) s)
    (far : 0<hfFarCount inner) (gp : 0<g) (hg : g≤h) :
    ∃ width ell q : Nat,
      (hfReverseFold inner).delta=4*2^width ∧ (hfReverseFold inner).alpha=3*ell ∧
      let L : Int := 3*(ell:Int)
      let D := hfGeneratedD ell width q
      let B := L^(h/g)*hfGeneratedW ell (hfReverseFold inner).beta h g
      L*(2:Int)^g+1≤D*(B+D)+B := by
  obtain ⟨width,ell,q,Z,δ,α,Dp,D3,W3,E⟩ :=
    nineG12GeneratedTerminalLedger hu pFrom pm e phase dep H R far
  have αp := hfPositiveAlpha far
  have lp : 0<3*(ell:Int) := by omega
  have L3 : (3*(ell:Int))%3=0 := Int.mul_emod_right _ _
  have Wp : 0≤hfGeneratedW ell (hfReverseFold inner).beta h g := by
    have H0 := Int.natCast_nonneg h
    have G0 := Int.natCast_nonneg g
    have E0 := Int.natCast_nonneg ell
    have B0 := Int.natCast_nonneg (hfReverseFold inner).beta
    have J : 0≤9513796623*(h:Int)+9529998684 := by
      clear hu pFrom pm e R H E δ α Dp D3 W3
      omega
    have N : 0≤3*(ell:Int) := by omega
    unfold hfGeneratedW
    exact Int.add_nonneg (Int.mul_nonneg E0 J)
      (Int.mul_nonneg (by decide : 0≤(12684804112:Int))
        (Int.add_nonneg (Int.mul_nonneg N G0) B0))
  exact ⟨width,ell,q,δ,α,baseMovingLedgerCut lp L3 gp hg Dp Wp D3 E⟩

#print axioms nineG12GeneratedTerminalLedger
#print axioms nineG12GeneratedTerminalMovingBound
end BB6.F321
