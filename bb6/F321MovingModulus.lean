import Lean

namespace BB6.F321
private theorem powSameMod {a b k : Int} (e : Nat) (H : a%k=b%k) :
    a^e%k=b^e%k := by
  induction e with
  | zero => simp only [Int.pow_zero]
  | succ e ih =>
    rw [Int.pow_succ,Int.pow_succ,Int.mul_emod (a^e) a,
      Int.mul_emod (b^e) b,ih,H]

/-- Every length of quotient is covered by a single moving-modulus identity.
    Signed exponentiation absorbs the alternating signs. -/
theorem arbitraryMovingModulus {q r g : Nat} {d w z : Int}
    (ledger : (3*2^g+1)*z=d*2^(q*g+r)+w) :
    (d*2^r+(-3:Int)^q*w)%(3*2^g+1)=0 := by
  let k : Int := 3*2^g+1
  let a : Int := (-3)*2^g
  change k*z=d*2^(q*g+r)+w at ledger
  have H : a%k=(1:Int)%k := by
    have X : a=1+k*(-1) := by
      dsimp [a,k]; rw [Int.add_mul,Int.one_mul]; omega
    rw [X,Int.add_mul_emod_self_left]
  have P : a^q%k=(1:Int)%k := by simpa only [Int.one_pow] using powSameMod q H
  have E : (-3:Int)^q * (k*z) = (d*2^r)*a^q+(-3:Int)^q*w := by
    rw [ledger,Int.mul_add,Int.pow_add,Nat.mul_comm q g,Int.pow_mul, show a^q=(-3:Int)^q*(2^g)^q by
      dsimp [a]; exact Int.mul_pow]
    ac_rfl
  have E' := congrArg (·%k) E
  have L : ((-3:Int)^q*(k*z))%k=0 := by
    rw [show (-3:Int)^q*(k*z)=k*((-3:Int)^q*z) by ac_rfl,Int.mul_emod_right]
  rw [L,Int.add_emod,Int.mul_emod (d*2^r) (a^q),P, ←Int.mul_emod,
    Int.mul_one,←Int.add_emod] at E'
  exact E'.symm

private theorem emodZeroInWindow {x k : Int}
    (small : -k<x ∧ x<k) (e : x%k=0) : x=0 := by
  by_cases pos : 0≤x
  · rwa [Int.emod_eq_of_lt pos small.2] at e
  · have eq : x%k=(x+k*1)%k := by rw [Int.add_mul_emod_self_left]
    rw [eq,Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega

/-- Two complementary residue windows handle every remainder, when the
    signed perturbation is small relative to the moving modulus. -/
theorem arbitraryMovingWindow {d w B k R S : Int}
    (Rpos : 0<R) (Spos : 0<S) (dk : 0<d)
    (Hk : k=3*S*R+1) (bound : -B≤w ∧ w≤B)
    (small : d*(B+d)+B<k)
    (modD : d%3≠0) (modDR : (d*R)%3≠0) (modw : w%3=0)
    (e : (d*R+w)%k=0) : False := by
  by_cases low : R≤B+d
  · have hi := Int.mul_le_mul_of_nonneg_left low (show 0≤d by omega)
    have pos := Int.mul_pos dk Rpos
    have Z := emodZeroInWindow (x:=d*R+w) (k:=k) (by omega) e
    have Q := congrArg (·%3) Z
    change (d*R+w)%3=0 at Q
    rw [Int.add_emod,modw,Int.add_zero,Int.emod_emod] at Q
    exact modDR Q
  · let t := d/(3*S)
    let a := d%(3*S)
    have dec : d=a+3*S*t := by
      exact (Int.emod_add_mul_ediv d (3*S)).symm
    have tnon : 0≤t := Int.ediv_nonneg (by omega) (by omega)
    have tle : t≤d := Int.ediv_le_self (3*S) (show 0≤d by omega)
    have aa : 0≤a := Int.emod_nonneg _ (by omega)
    have al : a<3*S := Int.emod_lt_of_pos _ (by omega)
    have ap : 0<a := by
      by_cases p : 0<a
      · exact p
      · exfalso
        have A : a=0 := by omega
        have D : d=3*(S*t) := by rw [dec,A,Int.zero_add]; ac_rfl
        exact modD (by rw [D,Int.mul_emod_right])
    have loR := Int.mul_le_mul_of_nonneg_right (show 1≤a by omega) (show 0≤R by omega)
    have hiR := Int.mul_le_mul_of_nonneg_right (show a+1≤3*S by omega) (show 0≤R by omega)
    rw [Int.one_mul] at loR
    rw [Int.add_mul,Int.one_mul] at hiR
    have V : (d*R+w)+t = (a*R+w)+k*t := by
      rw [dec,Hk,Int.add_mul,Int.add_mul,Int.one_mul]
      ac_rfl
    have W : d*R+w=(a*R+w-t)+k*t := by omega
    rw [W,Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega

private theorem twoPowMod3 (n : Nat) :
    (2:Int)^n%3=1 ∨ (2:Int)^n%3=2 := by
  induction n with
  | zero => exact Or.inl (by decide)
  | succ n ih =>
    rw [Int.pow_succ,Int.mul_emod]
    rcases ih with H|H
    · exact Or.inr (by rw [H]; decide)
    · exact Or.inl (by rw [H]; decide)

theorem arbitraryMovingLedgerCut {h g : Nat} {d w z : Int}
    (gp : 0<g) (hg : g≤h) (dp : 0<d) (wp : 0≤w) (dm : d%3≠0)
    (ledger : (3*2^g+1)*z=d*2^h+w) :
    3*2^g+1 ≤ d*((3:Int)^(h/g)*w+d)+(3:Int)^(h/g)*w := by
  by_cases test : d*((3:Int)^(h/g)*w+d)+(3:Int)^(h/g)*w < 3*2^g+1
  · exfalso
    let q := h/g
    let r := h%g
    let V := (-3:Int)^q*w
    let B := (3:Int)^q*w
    have hh : q*g+r=h := by rw [Nat.mul_comm q g]; exact Nat.div_add_mod h g
    have rg : r≤g := Nat.le_of_lt (Nat.mod_lt h gp)
    have rr : 0<(2:Int)^r := Int.pow_pos (by decide)
    have rs : 0<(2:Int)^(g-r) := Int.pow_pos (by decide)
    have qp : 0<q := Nat.div_pos hg gp
    have ww : (↑V.natAbs : Int)=B := by
      dsimp [V,B]
      rw [Int.natAbs_mul,Int.natAbs_pow,
        show (-3:Int).natAbs=3 by decide,Int.natCast_mul,Int.natCast_pow,
        Int.natAbs_of_nonneg wp]
      rfl
    have nV := Int.le_natAbs (a:=-V)
    rw [Int.natAbs_neg,ww] at nV
    have pV := Int.le_natAbs (a:=V)
    rw [ww] at pV
    have K : 3*(2:Int)^g+1=3*2^(g-r)*2^r+1 := by
      conv => lhs; rw [show g=(g-r)+r by omega,Int.pow_add]
      ac_rfl
    have MdR : (d*(2:Int)^r)%3≠0 := by
      rw [Int.mul_emod]
      have NN : d%3=1 ∨ d%3=2 := by
        have L := Int.emod_nonneg d (by decide : (3:Int)≠0)
        have U := Int.emod_lt_of_pos d (by decide : 0<(3:Int))
        omega
      rcases NN with H|H <;> rcases twoPowMod3 r with G|G <;> rw [H,G] <;> decide
    have v3 : V%3=0 := by
      have Q : q=(q-1)+1 := by omega
      dsimp only [V]
      rw [Q,Int.pow_succ,Int.mul_emod,Int.mul_emod ((-3:Int)^(q-1)) (-3)]
      simp
    have E := arbitraryMovingModulus (q:=q) (r:=r) (g:=g) (z:=z)
      (by rw [hh]; exact ledger)
    have negV : -B≤V := by omega
    exact arbitraryMovingWindow (B:=B) rr rs dp K ⟨negV,pV⟩ test dm MdR v3 E
  · omega

#print axioms arbitraryMovingModulus
#print axioms arbitraryMovingWindow
#print axioms arbitraryMovingLedgerCut
end BB6.F321
