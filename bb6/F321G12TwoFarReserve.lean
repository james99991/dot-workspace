import F321G12TwoFarCut

set_option maxHeartbeats 350000
set_option maxRecDepth 8192
namespace BB6.F321

def twoFarReserveLinear (h k g : Nat) : Nat :=
  12684804112*(3*g+3*k+42)+9513796623*h+9529998684

private theorem reserveCongruence {S P M T V W U h g k R Z : Int}
    (mass : 12*V+W+3*h+3=8*P)
    (hu : 258052*U+64513*h+304160=327680*P)
    (e : 3*U+12289*W=8*P+60)
    (scale : P=M*T)
    (first : S*P+3*g+3*k+42=R+3*V+3*(M*Z)) :
    (12684804112*R)%M=(12684804112*(3*g+3*k+42)+9513796623*h+9529998684)%M := by
  have E := congrArg (fun x : Int => 3171201028*x) mass
  have F := congrArg (fun x : Int => 12684804112*x) first
  have W' := twoFarLinearW hu e
  have O : 12684804112*R =
    (12684804112*(3*g+3*k+42)+9513796623*h+9529998684)+
      M*((12684804112*S-25368526848)*T-38054412336*Z) := by
    clear hu e mass first
    rw [scale] at E F W'
    grind
  rw [O,Int.add_mul_emod_self_left]

private theorem reserveLinearResidue (h k g : Nat) :
    (twoFarReserveLinear h k g)%64513=9298 := by
  unfold twoFarReserveLinear
  rw [Nat.add_mod (12684804112*(3*g+3*k+42)+9513796623*h) 9529998684,
    Nat.add_mod (12684804112*(3*g+3*k+42)) (9513796623*h),
    Nat.mul_mod 12684804112 (3*g+3*k+42), Nat.mul_mod 9513796623 h]
  simp only [show 12684804112%64513=0 by decide,
    Nat.zero_mul,Nat.zero_add,show 9529998684%64513=9298 by decide]

private theorem twoFarBoundSmallReserve {h k g R : Nat}
    (large : h+35≤k+g)
    (budget : 4*(2^k*R)<10*2^h) :
    12684804112*R<2^g := by
  have P := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) large
  rw [Nat.pow_add,Nat.pow_add] at P
  change 2^h*34359738368≤2^k*2^g at P
  have E : (4*2^k)*(12684804112*R)<(4*2^k)*2^g := by
    calc
      _ = 12684804112*(4*(2^k*R)) := by ac_rfl
      _ < 12684804112*(10*2^h) := Nat.mul_lt_mul_of_pos_left budget (by decide)
      _ = 126848041120*2^h := by rw [←Nat.mul_assoc]
      _ < 137438953472*2^h :=
        Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
      _ = 4*(2^h*34359738368) := by
        calc
          _ = (4*34359738368)*2^h := rfl
          _ = _ := by ac_rfl
      _ ≤ 4*(2^k*2^g) := Nat.mul_le_mul_left 4 P
      _ = _ := by rw [←Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_left E

private theorem reserveDepthCoefficient {i c h : Nat}
    (hc : c=1 ∨ c=2)
    (dep : i+2=h ∨ (i+1=h ∧ c=1)) :
    ∃ S : Nat, 4*((c+3)*2^i)=S*2^h := by
  rcases dep with dep|⟨dep,rfl⟩
  · rcases hc with rfl|rfl
    · refine ⟨4,?_⟩
      rw [←dep,Nat.pow_add]
      change 4*(4*2^i)=4*(2^i*4)
      ac_rfl
    · refine ⟨5,?_⟩
      rw [←dep,Nat.pow_add]
      change 4*(5*2^i)=5*(2^i*4)
      ac_rfl
  · refine ⟨8,?_⟩
    rw [←dep,Nat.pow_succ]
    change 4*(4*2^i)=8*(2^i*2)
    calc
      _ = (4*4)*2^i := by ac_rfl
      _ = (8*2)*2^i := rfl
      _ = _ := by ac_rfl

private theorem reserveNumeratorCongruence {U W h k g v R Z S : Nat}
    (gh : g≤h)
    (mass : 12*v+W+3*h+27=8*2^h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (e : 3*U+12289*W=8*2^h+60)
    (first : S*2^h+3*g+3*k+42=R+3*(v+2)+3*(2^g*Z)) :
    ((12684804112*R:Int)%(2:Int)^g)=((twoFarReserveLinear h k g:Int)%(2:Int)^g) := by
  have P : (2:Int)^h=(2:Int)^g*(2:Int)^(h-g) := by
    rw [←Int.pow_add, Nat.add_sub_of_le gh]
  have F := congrArg (fun x : Nat => (x:Int)) first
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow] at F
  change (S:Int)*(2:Int)^h+3*(g:Int)+3*(k:Int)+42=
    (R:Int)+3*((v:Int)+2)+3*((2:Int)^g*(Z:Int)) at F
  have E := reserveCongruence (scaleCastMass mass) (scaleCastU hu) (scaleCastW e) P F
  unfold twoFarReserveLinear
  simp only [Int.natCast_mul,Int.natCast_add]
  exact E

private theorem closeSmallReserves {h k g R : Nat}
    (rSmall : 12684804112*R<2^g)
    (lSmall : twoFarReserveLinear h k g<2^g)
    (eq : ((12684804112*R:Int)%(2:Int)^g)=((twoFarReserveLinear h k g:Int)%(2:Int)^g)) :
    False := by
  have rp : 0≤(12684804112*(R:Int)) := by omega
  have lp : 0≤((twoFarReserveLinear h k g:Int)) := by omega
  have rlt : (12684804112*(R:Int))<(2:Int)^g := by
    have E := Int.ofNat_lt.mpr rSmall
    simp only [Int.natCast_mul,Int.natCast_pow] at E
    change 12684804112*(R:Int)<(2:Int)^g at E
    exact E
  have llt : ((twoFarReserveLinear h k g:Int))<(2:Int)^g := by
    have E := Int.ofNat_lt.mpr lSmall
    simp only [Int.natCast_pow] at E
    change ((twoFarReserveLinear h k g:Int))<(2:Int)^g at E
    exact E
  rw [Int.emod_eq_of_lt rp rlt,Int.emod_eq_of_lt lp llt] at eq
  have natEq : 12684804112*R=twoFarReserveLinear h k g := by omega
  have E := congrArg (·%64513) natEq
  change (12684804112*R)%64513=twoFarReserveLinear h k g%64513 at E
  rw [Nat.mul_mod,show 12684804112%64513=0 by decide,Nat.zero_mul,Nat.zero_mod] at E
  rw [reserveLinearResidue] at E
  contradiction

private theorem fullTwoFarProductBudget {v y R Z h k W g : Nat}
    (mass : 12*v+W+3*h+27=8*2^h) (ym : y≤3*v)
    (last : 4*(2^k*R)+3*g+24=3*(v+2)+3*(y+3)+Z)
    (le : Z≤y+3) : 4*(2^k*R)<10*2^h := by omega

/-- A coupled all-scale cut on k+g. When g is above the stated
logarithmic window, any remaining route has k+g<h+35.
This bound applies to both low-depth arms, not just small k. -/
theorem nineG12OlderTwoFarCoupledReserve {h j p v y U W c i k g b : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v)
    (e : 3*U+12289*W=8*2^h+60)
    (hc : c=1 ∨ c=2) (kp : 0<k)
    (route : TwoFarSource b c i k g v y) :
    k+g<h+35 ∨ 2^g≤twoFarReserveLinear h k g := by
  obtain ⟨gh,_,P⟩ := nineG12OlderTwoFarCut hh hu pFrom mid e hc kp route
  obtain ⟨S,co⟩ := reserveDepthCoefficient hc
    (P.elim (fun L => Or.inl L.1) (fun H => Or.inr ⟨H.1,H.2.1⟩))
  obtain ⟨R,Z,_,_,prod,last,first,_⟩ := twoFarSourceCoordinates route
  have Zle := Nat.mul_le_mul_right Z (show 1≤2^g from Nat.pow_pos (by decide))
  rw [Nat.one_mul,←prod] at Zle
  have M := nineG12MiddleMass pFrom mid.1 e
  have budget := fullTwoFarProductBudget M mid.2.2 last Zle
  have F := first
  rw [co,prod] at F
  have C := reserveNumeratorCongruence (Nat.le_of_lt gh) M hu e F
  by_cases large : h+35≤k+g
  · refine Or.inr (Nat.le_of_not_gt (fun ls => ?_))
    exact closeSmallReserves (twoFarBoundSmallReserve large budget) ls C
  · exact Or.inl (Nat.lt_of_not_ge large)

private theorem forcedReserveQuotient {h k g R : Nat}
    (small : 12684804112*R<2^g)
    (eq : ((12684804112*R:Int)%(2:Int)^g)=((twoFarReserveLinear h k g:Int)%(2:Int)^g)) :
    (2^g*(twoFarReserveLinear h k g/2^g))%64513=9298 := by
  have P : ((2^g:Nat):Int)=(2:Int)^g := by
    rw [Int.natCast_pow]
    rfl
  have R' : ((12684804112*R:Nat):Int)=12684804112*(R:Int) := by
    rw [Int.natCast_mul]
    rfl
  rw [←P,←R',Int.ofNat_mod_ofNat,Int.ofNat_mod_ofNat,Int.ofNat_inj,
    Nat.mod_eq_of_lt small] at eq
  have H := Nat.mod_add_div (twoFarReserveLinear h k g) (2^g)
  rw [←eq] at H
  have T := congrArg (·%64513) H
  change (12684804112*R+2^g*(twoFarReserveLinear h k g/2^g))%64513=
    twoFarReserveLinear h k g%64513 at T
  rw [Nat.add_mod,Nat.mul_mod 12684804112 R,
    show 12684804112%64513=0 by decide,Nat.zero_mul,Nat.zero_mod,Nat.zero_add,
    Nat.mod_mod,reserveLinearResidue] at T
  exact T

/-- In the logarithmic exception the floor quotient is forced into
a nonzero moving residue; its positivity alone gives the size cut. -/
theorem nineG12OlderTwoFarCoupledQuotient {h j p v y U W c i k g b : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v)
    (e : 3*U+12289*W=8*2^h+60)
    (hc : c=1 ∨ c=2) (kp : 0<k)
    (route : TwoFarSource b c i k g v y)
    (large : h+35≤k+g) :
    (2^g*(twoFarReserveLinear h k g/2^g))%64513=9298 := by
  obtain ⟨gh,_,P⟩ := nineG12OlderTwoFarCut hh hu pFrom mid e hc kp route
  obtain ⟨S,co⟩ := reserveDepthCoefficient hc
    (P.elim (fun L => Or.inl L.1) (fun H => Or.inr ⟨H.1,H.2.1⟩))
  obtain ⟨R,Z,_,_,prod,last,first,_⟩ := twoFarSourceCoordinates route
  have Zle := Nat.mul_le_mul_right Z (show 1≤2^g from Nat.pow_pos (by decide))
  rw [Nat.one_mul,←prod] at Zle
  have M := nineG12MiddleMass pFrom mid.1 e
  have budget := fullTwoFarProductBudget M mid.2.2 last Zle
  have F := first
  rw [co,prod] at F
  have C := reserveNumeratorCongruence (Nat.le_of_lt gh) M hu e F
  exact forcedReserveQuotient (twoFarBoundSmallReserve large budget) C

#print axioms nineG12OlderTwoFarCoupledQuotient
#print axioms nineG12OlderTwoFarCoupledReserve
end BB6.F321
