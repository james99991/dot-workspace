import F321G12TwoFarDual
import F321G12TwoFarReserve

set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem multipleZeroInWindow {m x : Int} (bounds : -m<x ∧ x<m)
    (divides : m∣x) : x=0 := by
  have E := Int.dvd_iff_emod_eq_zero.mp divides
  by_cases xp : 0≤x
  · rwa [Int.emod_eq_of_lt xp bounds.2] at E
  · have eq : x%m=(x+m*1)%m := by rw [Int.add_mul_emod_self_left]
    rw [eq,Int.emod_eq_of_lt (by omega) (by omega)] at E
    omega

private theorem complementDvd {A t a u v C m : Int}
    (mform : m=a*v*u+C) (first : m ∣ A*u+t) :
    m ∣ -(A*C)+a*v*t := by
  obtain ⟨z,E⟩ := first
  refine ⟨a*v*z-A,?_⟩
  have F := congrArg (fun x : Int => (a*v)*x) E
  have G := congrArg (fun x : Int => A*x) mform
  grind

/-- Two nonzero divisible expressions, from complementary exponents,
force a size bound. The integer point is that if a*v>A, then the
first expression forces u≤B under the proposed strict bound. -/
theorem complementaryMovingBound {A B C a u v m t : Int}
    (ap : 0<A) (bp : 0≤B) (cp : 0<C) (avp : 0≤a*v) (up : 0<u)
    (mform : m=a*v*u+C) (tb : -B≤t ∧ t≤B)
    (first : m ∣ A*u+t) (firstNZ : A*u+t≠0)
    (secondNZ : -(A*C)+a*v*t≠0) :
    m≤A*(C+B)+B := by
  by_cases bad : A*(C+B)+B<m
  · exfalso
    have AB : 0≤A*B := Int.mul_nonneg (by omega) bp
    have AC : 0≤A*C := Int.mul_nonneg (by omega) (by omega)
    have J : A*(C+B)=A*C+A*B := Int.mul_add _ _ _
    have Au : 0<A*u := Int.mul_pos ap up
    have F : m≤A*u+t := by
      by_cases last : m≤A*u+t
      · exact last
      · exact False.elim (firstNZ (multipleZeroInWindow (by omega) first))
    have cap : a*v≤A := by
      by_cases P : A<a*v
      · have P' := Int.mul_le_mul_of_nonneg_right (show A+1≤a*v by omega) (show 0≤u by omega)
        rw [Int.add_mul,Int.one_mul] at P'
        have BU : u≤B := by omega
        have E := Int.mul_le_mul_of_nonneg_left BU (show 0≤A by omega)
        omega
      · omega
    have E := Int.mul_le_mul_of_nonneg_right cap bp
    have U := Int.mul_le_mul_of_nonneg_left tb.2 avp
    have L := Int.mul_le_mul_of_nonneg_left tb.1 avp
    rw [Int.mul_neg] at L
    exact secondNZ (multipleZeroInWindow (by omega) (complementDvd mform first))
  · omega

def twoFarDualD (s n : Int) : Int :=
  (3*s+1)*(3171201028*(4*n-32)+4325504)+304422322176*s

def twoFarDualW (s h k g : Int) : Int :=
  4*(9513796623*h+38054412336*g+16395600)+
    3171201028*((144*k+864)*s+48*k+684)

theorem twoFarDualPositiveLedger {P h k g n Z Q s : Int}
    (led : (3*(4*Q+1)*s+1)*(12684804112*Z)=
      twoFarD Q n*P+twoFarW Q h k g) :
    (12*s*Q+(3*s+1))∣twoFarDualD s n*P+twoFarDualW s h k g := by
  have T := twoFarDualModulus led
  dsimp only at T
  have H := Int.dvd_neg.mpr T
  have E : twoFarDualD s n*P+twoFarDualW s h k g =
      -(12*s*(-25368526848*P+(9513796623*h+38054412336*g+16395600)+313948901772)-
        (3*s+1)*((3171201028*(4*n-32)+4325504)*P+
          4*(9513796623*h+38054412336*g+16395600)+3171201028*(48*k+684))) := by
    unfold twoFarDualD twoFarDualW
    clear led T H
    grind
  rw [E]
  exact H

private theorem dualLeadBounds {n : Int} (ns : n=16 ∨ n=20 ∨ n=32) :
    0<3171201028*(4*n-32)+4325504 ∧
    3171201028*(4*n-32)+4325504<549755813888 := by
  rcases ns with rfl|rfl|rfl <;> decide

private theorem dualDBounds {s n : Int} (s1 : 1≤s)
    (ns : n=16 ∨ n=20 ∨ n=32) :
    0<twoFarDualD s n ∧ twoFarDualD s n≤4398046511104*s := by
  obtain ⟨lo,hi⟩ := dualLeadBounds ns
  have PS : 0<3*s+1 := by omega
  have L := Int.mul_pos PS lo
  have U := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hi) (Int.le_of_lt PS)
  unfold twoFarDualD
  omega

private theorem dualWBounds {s h k g : Int}
    (s1 : 1≤s) (h1 : 1≤h) (kk : 0≤k ∧ k≤h) (gg : 0≤g ∧ g≤h) :
    0≤twoFarDualW s h k g ∧ twoFarDualW s h k g≤8796093022208*(s*h) := by
  have s0 : 0≤s := by omega
  have h0 : 0≤h := by omega
  have T := Int.mul_le_mul_of_nonneg_right s1 h0
  rw [Int.one_mul] at T
  have X := Int.mul_le_mul_of_nonneg_right (show 144*k+864≤1008*h by omega) s0
  have Y : 48*k+684≤732*h := by omega
  have J : 9513796623*h+38054412336*g+16395600≤68719476736*h := by omega
  have N := Int.mul_nonneg (show 0≤144*k+864 by omega) s0
  rw [Int.mul_assoc,Int.mul_comm h s] at X
  unfold twoFarDualW
  omega

private theorem dualDMod3 {s n : Int} (ns : n=16 ∨ n=20 ∨ n=32) :
    twoFarDualD s n%3≠0 := by
  have C : (3*s+1)%3=1 := by omega
  unfold twoFarDualD
  rw [Int.add_emod,Int.mul_emod (3*s+1),C,Int.mul_emod 304422322176]
  rw [show (304422322176:Int)%3=0 by decide,Int.zero_mul]
  rcases ns with rfl|rfl|rfl <;> decide

private theorem complementNonzero {D C v W : Int}
    (c3 : C%3=1) (d3 : D%3≠0) : -(D*C)+12*v*W≠0 := by
  intro eq
  have E : D*C=12*v*W := by omega
  have M := congrArg (·%3) E
  change (D*C)%3=(12*v*W)%3 at M
  rw [Int.mul_emod D C,c3,Int.mul_one,Int.emod_emod] at M
  have F : (12*v*W)%3=0 := by
    have T : 12*v*W=3*(4*v*W) := by
      calc
        _ = (3*4)*v*W := rfl
        _ = _ := by ac_rfl
    rw [T,Int.mul_emod_right]
  exact d3 (M.trans F)

private theorem dualSizeMajorant {s h D W C K : Int}
    (s1 : 1≤s) (h1 : 1≤h)
    (d0 : 0≤D) (w0 : 0≤W) (c0 : 0≤C)
    (d : D≤4398046511104*s) (w : W≤8796093022208*(s*h)) (c : C≤4*s)
    (bound : K≤D*(C+W)+W) :
    K<77371252455336267181195264*(s*s*h) := by
  have s0 : 0≤s := by omega
  have h0 : 0≤h := by omega
  have sh := Int.mul_le_mul_of_nonneg_left h1 s0
  rw [Int.mul_one] at sh
  have ssh := Int.mul_le_mul_of_nonneg_right s1 (Int.mul_nonneg s0 h0)
  rw [Int.one_mul,←Int.mul_assoc] at ssh
  have Q : C+W≤8796093022212*(s*h) := by omega
  have M := Int.mul_le_mul_of_nonneg_left Q d0
  have N := Int.mul_le_mul_of_nonneg_right d
    (Int.mul_nonneg (by decide : 0≤(8796093022212:Int)) (Int.mul_nonneg s0 h0))
  have V : (4398046511104*s)*(8796093022212*(s*h))=
      38685626227685725776642048*(s*s*h) := by
    calc
      _ = (4398046511104*8796093022212)*(s*s*h) := by ac_rfl
      _ = _ := rfl
  rw [V] at N
  have H : 0<s*s*h := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  omega

private theorem hugePowerCube {h : Nat} (hmin : 256≤h) :
    5846006549323611672814739330865132078623730171904*h^3<2^h := by
  let A : Nat := 5846006549323611672814739330865132078623730171904
  have P (n : Nat) : A*(256+n)^3<2^(256+n) := by
    induction n with
    | zero => decide
    | succ n ih =>
      let N : Nat := 256+n
      have H : 4*(N+1)≤5*N := by dsimp [N]; omega
      have Q := Nat.pow_le_pow_left H 3
      rw [Nat.mul_pow,Nat.mul_pow] at Q
      change 64*(N+1)^3≤125*N^3 at Q
      have C : (N+1)^3≤2*N^3 := by omega
      have M := Nat.mul_le_mul_left A C
      change A*N^3<2^N at ih
      have T := Nat.mul_lt_mul_of_pos_left ih (show 0<(2:Nat) by decide)
      change A*(N+1)^3<2^(N+1)
      rw [show (2:Nat)^(N+1)=2^N*2 from Nat.pow_succ 2 N,Nat.mul_comm (2^N) 2]
      have X : A*(2*N^3)=2*(A*N^3) := by ac_rfl
      rw [X] at M
      exact Nat.lt_of_le_of_lt M T
  have E := P (h-256)
  change A*(256+(h-256))^3<2^(256+(h-256)) at E
  rw [show 256+(h-256)=h by omega] at E
  exact E

private theorem reserveSizeLinear {h k g : Nat} (hmin : 256≤h) (gh : g<h) (kh : k<h) :
    (twoFarReserveLinear h k g:Int)<274877906944*(h:Int) := by
  have N : twoFarReserveLinear h k g<274877906944*h := by
    unfold twoFarReserveLinear
    omega
  have T := Int.ofNat_lt.mpr N
  rw [Int.natCast_mul] at T
  change (twoFarReserveLinear h k g:Int)<274877906944*(h:Int) at T
  exact T

private theorem closeDualLargeTail {h : Nat} {s m : Int}
    (hmin : 256≤h) (s0 : 0≤s) (sBound : s≤274877906944*(h:Int))
    (mBound : m<77371252455336267181195264*(s*s*(h:Int))) (mLarge : (2:Int)^h<m) :
    False := by
  have h0 : 0≤(h:Int) := by omega
  have B := Int.mul_le_mul_of_nonneg_right sBound s0
  have C := Int.mul_le_mul_of_nonneg_left sBound (show 0≤274877906944*(h:Int) by omega)
  have D := Int.mul_le_mul_of_nonneg_right (Int.le_trans B C) h0
  have E := Int.mul_le_mul_of_nonneg_left D (show 0≤(77371252455336267181195264:Int) by decide)
  have F : 77371252455336267181195264*((274877906944*(h:Int))*(274877906944*(h:Int))*(h:Int)) =
      5846006549323611672814739330865132078623730171904*(h:Int)^3 := by
    rw [Int.pow_succ,Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]
    calc
      _ = (77371252455336267181195264*274877906944*274877906944)*((h:Int)*h*h) := by ac_rfl
      _ = _ := rfl
  rw [F] at E
  have G := Int.ofNat_lt.mpr (hugePowerCube hmin)
  simp only [Int.natCast_mul,Int.natCast_pow] at G
  change 5846006549323611672814739330865132078623730171904*(h:Int)^3<(2:Int)^h at G
  exact (Int.not_lt_of_ge (Int.le_of_lt (Int.lt_trans (Int.lt_of_lt_of_le mBound E) G))) mLarge

private theorem eliminateTwoFarLargeTail {h k g : Nat} {n Z : Int}
    (hmin : 256≤h) (gh : g<h) (kh : k<h) (large : h+35≤k+g)
    (sReserve : (2^g:Nat) ≤ twoFarReserveLinear h k g)
    (ns : n=16 ∨ n=20 ∨ n=32)
    (led : (3*(4*(2:Int)^k+1)*(2:Int)^g+1)*(12684804112*Z)=
      twoFarD (2^k) n*2^h+twoFarW (2^k) h k g) :
    False := by
  let s : Int := (2:Int)^g
  let C : Int := 3*s+1
  let m : Int := 12*s*(2:Int)^k+C
  let A := twoFarDualD s n
  let B := twoFarDualW s h k g
  let v : Int := (2:Int)^(k+g-h)
  let u : Int := (2:Int)^h
  have s1 : 1≤s := Int.pow_pos (by decide)
  have up : 0<u := Int.pow_pos (by decide)
  have vp : 0<v := Int.pow_pos (by decide)
  have cp : 0<C := by dsimp [C]; omega
  have form : m=12*v*u+C := by
    dsimp [m,v,u,s]
    rw [Int.mul_assoc 12,Int.mul_assoc 12,←Int.pow_add,←Int.pow_add,
      Nat.add_comm g k,Nat.sub_add_cancel (by omega : h≤k+g)]
  have mLarge : u<m := by
    have V : u≤v*u := by
      have U := Int.mul_le_mul_of_nonneg_right (show 1≤v by omega) (show 0≤u by omega)
      simpa only [Int.one_mul] using U
    rw [form,Int.mul_assoc]
    omega
  have ap := dualDBounds s1 ns
  have bp := dualWBounds s1 (show 1≤(h:Int) by omega)
    (show 0≤(k:Int) ∧ (k:Int)≤(h:Int) by omega)
    (show 0≤(g:Int) ∧ (g:Int)≤(h:Int) by omega)
  have d3 := dualDMod3 (s:=s) ns
  have c3 : C%3=1 := by dsimp [C]; omega
  have first : m ∣ A*u+B := by
    exact twoFarDualPositiveLedger led
  have mSize := complementaryMovingBound ap.1 bp.1 cp
    (show 0≤12*v by omega) up form (show -B≤B ∧ B≤B by omega)
    first (Int.ne_of_gt (Int.add_pos_of_pos_of_nonneg (Int.mul_pos ap.1 up) bp.1))
    (complementNonzero (v:=v) (W:=B) c3 d3)
  have K := dualSizeMajorant s1 (show 1≤(h:Int) by omega) (Int.le_of_lt ap.1) bp.1 (Int.le_of_lt cp)
    ap.2 bp.2 (show C≤4*s by dsimp [C]; omega) mSize
  have S := Int.ofNat_le.mpr sReserve
  rw [Int.natCast_pow] at S
  change s≤(twoFarReserveLinear h k g:Int) at S
  exact closeDualLargeTail hmin (by omega) (Int.le_trans S (Int.le_of_lt (reserveSizeLinear hmin gh kh))) K mLarge

/-- The previously remaining logarithmic exception cannot occur.
This applies to the three guarded G12 depth/phase pairs, not
to an arbitrary history or the whole blank-tape orbit. -/
theorem nineG12OlderTwoFarStrictCombined {h j p v y U W c i k g b : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v)
    (e : 3*U+12289*W=8*2^h+60)
    (hc : c=1 ∨ c=2) (kp : 0<k)
    (route : TwoFarSource b c i k g v y) : k+g<h+35 := by
  obtain ⟨gh,kh,_⟩ := nineG12OlderTwoFarCut hh hu pFrom mid e hc kp route
  have hmin : 256≤h := by clear hu e pFrom; omega
  rcases nineG12OlderTwoFarCoupledReserve hh hu pFrom mid e hc kp route with cut|S
  · exact cut
  by_cases large : h+35≤k+g
  · exfalso
    obtain ⟨n,Z,L,_,E⟩ := nineG12OlderTwoFarExactLedger hh hu pFrom mid e hc kp route
    have ns : (n:Int)=16 ∨ (n:Int)=20 ∨ (n:Int)=32 := by
      rcases L with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    exact eliminateTwoFarLargeTail (h:=h) (k:=k) (g:=g) (n:=(n:Int)) (Z:=(Z:Int)) hmin gh kh large S ns E
  · exact Nat.lt_of_not_ge large

theorem twoFarDualSigns {s n h k g : Int} (s1 : 1≤s) (h1 : 1≤h)
    (kk : 0≤k ∧ k≤h) (gg : 0≤g ∧ g≤h) (ns : n=16 ∨ n=20 ∨ n=32) :
    0<twoFarDualD s n ∧ 0≤twoFarDualW s h k g ∧
    twoFarDualD s n%3≠0 ∧ twoFarDualW s h k g%3=0 := by
  refine ⟨(dualDBounds s1 ns).1,(dualWBounds s1 h1 kk gg).1,dualDMod3 ns,?_⟩
  have E : twoFarDualW s h k g=
      3*(4*(3171265541*h+12684804112*g+5465200)+
        3171201028*((48*k+288)*s+16*k+228)) := by
    unfold twoFarDualW
    clear s1 h1 kk gg ns
    grind
  rw [E,Int.mul_emod_right]

#print axioms nineG12OlderTwoFarStrictCombined
#print axioms complementaryMovingBound
#print axioms twoFarDualPositiveLedger
end BB6.F321
