import F321G12TwoFarComplement

set_option maxHeartbeats 450000
namespace BB6.F321

private theorem matchingPowerMod {a b m : Int} (n : Nat) (r : a%m=b%m) :
    a^n%m=b^n%m := by
  induction n with
  | zero => simp only [Int.pow_zero]
  | succ n ih =>
    rw [Int.pow_succ,Int.pow_succ,Int.mul_emod (a^n) a,
      Int.mul_emod (b^n) b,ih,r]

private theorem twoResiduesThree (r : Nat) :
    (2:Int)^r%3=1 ∨ (2:Int)^r%3=2 := by
  induction r with
  | zero => exact Or.inl (by decide)
  | succ r ih =>
    rw [Int.pow_succ,Int.mul_emod]
    rcases ih with H|H
    · exact Or.inr (by rw [H]; decide)
    · exact Or.inl (by rw [H]; decide)

private theorem poweredResidueNZ {A t : Int} {r : Nat}
    (a3 : A%3≠0) (t3 : t%3=0) :
    A*(2:Int)^r+t≠0 := by
  have aOneOrTwo : A%3=1 ∨ A%3=2 := by
    have H := Int.emod_nonneg A (by decide : (3:Int)≠0)
    have J := Int.emod_lt_of_pos A (by decide : 0<(3:Int))
    omega
  intro eq
  have E := congrArg (·%3) eq
  change (A*(2:Int)^r+t)%3=0 at E
  rw [Int.add_emod,Int.mul_emod A ((2:Int)^r),t3,Int.add_zero,Int.emod_emod] at E
  rcases aOneOrTwo with ar|ar <;> rcases twoResiduesThree r with br|br <;>
    rw [ar,br] at E <;> exact (by decide : _≠_) E

private theorem complementResidueNZ {A C v t : Int}
    (a3 : A%3≠0) (c3 : C%3=1) :
    -(A*C)+12*v*t≠0 := by
  intro zero
  have E : A*C=12*v*t := by omega
  have T := congrArg (·%3) E
  change (A*C)%3=(12*v*t)%3 at T
  have right : (12*v*t)%3=0 := by
    have H : 12*v*t=3*(4*v*t) := by
      calc
        _ = (3*4)*v*t := rfl
        _ = _ := by ac_rfl
    rw [H,Int.mul_emod_right]
  rw [right,Int.mul_emod A C,c3,Int.mul_one,Int.emod_emod] at T
  exact a3 T

private theorem firstReducedDvd {h w : Nat} {C D W m : Int}
    (wp : 0<w) (form : m=12*(2:Int)^w+C)
    (divides : m∣D*(2:Int)^h+W) :
    let q := h/w
    let r := h%w
    m∣D*(2:Int)^r*(-C)^q+12^q*W := by
  dsimp only
  let q := h/w
  let r := h%w
  have hr : h=w*q+r := (Nat.div_add_mod h w).symm
  have E := Int.dvd_mul_of_dvd_right (b:=(12:Int)^q) divides
  have E' : (12:Int)^q*(D*2^h+W)=D*2^r*(12*2^w)^q+12^q*W := by
    conv => lhs; rw [hr,Int.pow_add,Int.pow_mul,Int.mul_add]
    rw [Int.mul_pow]
    ac_rfl
  rw [E'] at E
  have base : (12*(2:Int)^w)%m=(-C)%m := by
    have R : 12*(2:Int)^w=(-C)+m*1 := by rw [form,Int.mul_one]; omega
    rw [R,Int.add_mul_emod_self_left]
  have Pow := matchingPowerMod q base
  apply Int.dvd_iff_emod_eq_zero.mpr
  have L := Int.dvd_iff_emod_eq_zero.mp E
  rw [Int.add_emod,Int.mul_emod (D*2^r) ((12*2^w)^q),Pow] at L
  rwa [Int.add_emod,Int.mul_emod (D*2^r) ((-C)^q)]

/-- Full complementary moving divisor with an arbitrary nonunit offset.
The two signs are retained, and neither reduced dividend can vanish. -/
theorem dualMovingScaleBound {h w : Nat} {C D W m : Int}
    (wp : 0<w) (cp : 0<C) (dp : 0<D) (w0 : 0≤W)
    (D3 : D%3≠0) (C3 : C%3=1) (W3 : W%3=0)
    (form : m=12*(2:Int)^w+C) (divides : m∣D*(2:Int)^h+W) :
    let A := D*C^(h/w)
    let B := (12:Int)^(h/w)*W
    m≤A*(C+B)+B := by
  let q := h/w
  let r := h%w
  let u : Int := (2:Int)^r
  let v : Int := (2:Int)^(w-r)
  let A := D*C^q
  let B : Int := (12:Int)^q*W
  have A0 : 0<A := Int.mul_pos dp (Int.pow_pos cp)
  have B0 : 0≤B := Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide))) w0
  have Ap : A%3≠0 := by
    have Cp := matchingPowerMod q (show C%3=(1:Int)%3 from C3)
    dsimp [A]
    rw [Int.mul_emod D (C^q),Cp,Int.one_pow]
    simp only [show (1:Int)%3=1 by decide,Int.mul_one,Int.emod_emod]
    exact D3
  have Bp : B%3=0 := by
    dsimp [B]
    rw [Int.mul_emod,W3,Int.mul_zero,Int.zero_emod]
  have up : 0<u := Int.pow_pos (by decide)
  have vp : 0≤v := Int.le_of_lt (Int.pow_pos (by decide))
  have J : m=12*v*u+C := by
    dsimp [v,u]
    rw [Int.mul_assoc,←Int.pow_add]
    rw [show (w-r)+r=w by have T := Nat.mod_lt h wp; dsimp [r]; omega]
    exact form
  have F := firstReducedDvd wp form divides
  change m∣D*u*(-C)^q+B at F
  rw [Int.neg_pow] at F
  by_cases even : q%2=0
  · rw [even,Int.pow_zero,Int.one_mul] at F
    have I : m∣A*u+B := by
      dsimp [A]
      rw [show D*C^q*u=D*u*C^q by ac_rfl]
      exact F
    exact complementaryMovingBound (a:=12) (A:=A) (B:=B) (t:=B) A0 B0 cp (by omega) up J
      (by omega) I (poweredResidueNZ Ap Bp) (complementResidueNZ Ap C3)
  · have odd : q%2=1 := by omega
    rw [odd,Int.pow_one,Int.neg_one_mul] at F
    have I : m∣A*u+(-B) := by
      have N := Int.dvd_neg.mpr F
      have E : A*u+(-B)=-(D*u*(-C^q)+B) := by
        dsimp [A]
        grind
      rw [E]
      exact N
    have N : (-B)%3=0 := by omega
    exact complementaryMovingBound (a:=12) (A:=A) (B:=B) (t:=-B) A0 B0 cp (by omega) up J
      (by omega) I (poweredResidueNZ Ap N) (complementResidueNZ Ap C3)

def TwoFarDualScaleBound (h k g n : Nat) : Prop :=
  let s : Int := (2:Int)^g
  let C := 3*s+1
  let q := h/(k+g)
  let A := twoFarDualD s n*C^q
  let B := (12:Int)^q*twoFarDualW s h k g
  12*(2:Int)^(k+g)+C≤A*(C+B)+B

/-- Dual moving size bound on the same guarded route, uniformly
in both High lengths. For fixed g this bounds k+g at square-root
scale, rather than merely below a linear horizon. -/
theorem nineG12OlderTwoFarFullDualBound {h j p v y U W c i k g b : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v)
    (e : 3*U+12289*W=8*2^h+60)
    (hc : c=1 ∨ c=2) (kp : 0<k)
    (route : TwoFarSource b c i k g v y) :
    ∃ n, TwoFarLead h i c n ∧ TwoFarDualScaleBound h k g n := by
  obtain ⟨gh,kh,_⟩ := nineG12OlderTwoFarCut hh hu pFrom mid e hc kp route
  obtain ⟨n,Z,L,_,E⟩ := nineG12OlderTwoFarExactLedger hh hu pFrom mid e hc kp route
  have ns : (n:Int)=16 ∨ (n:Int)=20 ∨ (n:Int)=32 := by
    rcases L with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  let s : Int := 2^g
  let C := 3*s+1
  let m := 12*(2:Int)^(k+g)+C
  have s1 : 1≤s := Int.pow_pos (by decide)
  have h1 : 1≤(h:Int) := by clear hu e pFrom E; omega
  have kInt : 0≤(k:Int) ∧ (k:Int)≤(h:Int) :=
    ⟨Int.ofNat_nonneg k,Int.ofNat_le.mpr (Nat.le_of_lt kh)⟩
  have gInt : 0≤(g:Int) ∧ (g:Int)≤(h:Int) :=
    ⟨Int.ofNat_nonneg g,Int.ofNat_le.mpr (Nat.le_of_lt gh)⟩
  obtain ⟨dp,w0,D3,W3⟩ := twoFarDualSigns
    (s:=s) (n:=(n:Int)) (h:=(h:Int)) (k:=(k:Int)) (g:=(g:Int)) s1 h1 kInt gInt ns
  have cp : 0<C := by dsimp [C]; omega
  have C3 : C%3=1 := by dsimp [C]; omega
  have F := twoFarDualPositiveLedger (P:=(2:Int)^h) (h:=(h:Int)) (k:=(k:Int))
    (g:=(g:Int)) (n:=(n:Int)) (Z:=(Z:Int)) (Q:=(2:Int)^k) (s:=s) E
  have me : 12*s*(2:Int)^k+(3*s+1)=m := by
    dsimp [s,m,C]
    rw [Int.pow_add]
    ac_rfl
  rw [me] at F
  have wp : 0<k+g := Nat.lt_of_lt_of_le kp (Nat.le_add_right k g)
  have cut := dualMovingScaleBound (h:=h) (w:=k+g) (C:=C)
    (D:=twoFarDualD s n) (W:=twoFarDualW s h k g) (m:=m) wp cp dp w0 D3 C3 W3 rfl F
  exact ⟨n,L,cut⟩

#print axioms nineG12OlderTwoFarFullDualBound
#print axioms dualMovingScaleBound
end BB6.F321
