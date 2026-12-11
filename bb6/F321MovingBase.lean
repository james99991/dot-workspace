import F321MovingModulus

namespace BB6.F321
private theorem basePowSameMod {a b k : Int} (e : Nat) (H : a%k=b%k) :
    a^e%k=b^e%k := by
  induction e with
  | zero => simp only [Int.pow_zero]
  | succ e ih =>
    rw [Int.pow_succ,Int.pow_succ,Int.mul_emod (a^e) a,
      Int.mul_emod (b^e) b,ih,H]

/-- Every length of quotient is covered by a single moving-modulus identity.
    Signed exponentiation absorbs the alternating signs. -/
theorem baseMovingModulus {q r g : Nat} {L d w z : Int}
    (ledger : (L*2^g+1)*z=d*2^(q*g+r)+w) :
    (d*2^r+(-L)^q*w)%(L*2^g+1)=0 := by
  let k : Int := L*2^g+1
  let a : Int := (-L)*2^g
  change k*z=d*2^(q*g+r)+w at ledger
  have H : a%k=(1:Int)%k := by
    have X : a=1+k*(-1) := by
      dsimp [a,k]; rw [Int.add_mul,Int.one_mul,Int.neg_mul]; omega
    rw [X,Int.add_mul_emod_self_left]
  have P : a^q%k=(1:Int)%k := by simpa only [Int.one_pow] using basePowSameMod q H
  have E : (-L)^q * (k*z) = (d*2^r)*a^q+(-L)^q*w := by
    rw [ledger,Int.mul_add,Int.pow_add,Nat.mul_comm q g,Int.pow_mul, show a^q=(-L)^q*(2^g)^q by
      dsimp [a]; exact Int.mul_pow]
    ac_rfl
  have E' := congrArg (·%k) E
  have zero : ((-L)^q*(k*z))%k=0 := by
    rw [show (-L)^q*(k*z)=k*((-L)^q*z) by ac_rfl,Int.mul_emod_right]
  rw [zero,Int.add_emod,Int.mul_emod (d*2^r) (a^q),P, ←Int.mul_emod,
    Int.mul_one,←Int.add_emod] at E'
  exact E'.symm

private theorem baseEmodZeroInWindow {x k : Int}
    (small : -k<x ∧ x<k) (e : x%k=0) : x=0 := by
  by_cases pos : 0≤x
  · rwa [Int.emod_eq_of_lt pos small.2] at e
  · have eq : x%k=(x+k*1)%k := by rw [Int.add_mul_emod_self_left]
    rw [eq,Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega

/-- Two complementary residue windows handle every remainder, when the
    signed perturbation is small relative to the moving modulus. -/
theorem baseMovingWindow {a d w B k R S : Int}
    (apos : 0<a) (amod : a%3=0) (Rpos : 0<R) (Spos : 0<S) (dk : 0<d)
    (Hk : k=a*S*R+1) (bound : -B≤w ∧ w≤B)
    (small : d*(B+d)+B<k)
    (modD : d%3≠0) (modDR : (d*R)%3≠0) (modw : w%3=0)
    (e : (d*R+w)%k=0) : False := by
  by_cases low : R≤B+d
  · have hi := Int.mul_le_mul_of_nonneg_left low (show 0≤d by omega)
    have pos := Int.mul_pos dk Rpos
    have Z := baseEmodZeroInWindow (x:=d*R+w) (k:=k) (by omega) e
    have Q := congrArg (·%3) Z
    change (d*R+w)%3=0 at Q
    rw [Int.add_emod,modw,Int.add_zero,Int.emod_emod] at Q
    exact modDR Q
  · let t := d/(a*S)
    let u := d%(a*S)
    have dec : d=u+a*S*t := by
      exact (Int.emod_add_mul_ediv d (a*S)).symm
    have asPos : 0<a*S := Int.mul_pos apos Spos
    have tnon : 0≤t := Int.ediv_nonneg (by omega) (by omega)
    have tle : t≤d := Int.ediv_le_self (a*S) (show 0≤d by omega)
    have aa : 0≤u := Int.emod_nonneg _ (by omega)
    have al : u<a*S := Int.emod_lt_of_pos _ (by omega)
    have ap : 0<u := by
      by_cases p : 0<u
      · exact p
      · exfalso
        have A : u=0 := by omega
        have D : d=a*(S*t) := by rw [dec,A,Int.zero_add]; ac_rfl
        exact modD (by rw [D,Int.mul_emod,amod,Int.zero_mul]; decide)
    have loR := Int.mul_le_mul_of_nonneg_right (show 1≤u by omega) (show 0≤R by omega)
    have hiR := Int.mul_le_mul_of_nonneg_right (show u+1≤a*S by omega) (show 0≤R by omega)
    rw [Int.one_mul] at loR
    rw [Int.add_mul,Int.one_mul] at hiR
    have V : (d*R+w)+t = (u*R+w)+k*t := by
      rw [dec,Hk,Int.add_mul,Int.add_mul,Int.one_mul]
      ac_rfl
    have W : d*R+w=(u*R+w-t)+k*t := by omega
    rw [W,Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega

private theorem baseTwoPowMod3 (n : Nat) :
    (2:Int)^n%3=1 ∨ (2:Int)^n%3=2 := by
  induction n with
  | zero => exact Or.inl (by decide)
  | succ n ih =>
    rw [Int.pow_succ,Int.mul_emod]
    rcases ih with H|H
    · exact Or.inr (by rw [H]; decide)
    · exact Or.inl (by rw [H]; decide)

theorem baseMovingLedgerCut {h g : Nat} {L d w z : Int}
    (lp : 0<L) (lm : L%3=0)
    (gp : 0<g) (hg : g≤h) (dp : 0<d) (wp : 0≤w) (dm : d%3≠0)
    (ledger : (L*2^g+1)*z=d*2^h+w) :
    L*2^g+1 ≤ d*(L^(h/g)*w+d)+L^(h/g)*w := by
  by_cases test : d*(L^(h/g)*w+d)+L^(h/g)*w < L*2^g+1
  · exfalso
    let q := h/g
    let r := h%g
    let V := (-L)^q*w
    let B := L^q*w
    have hh : q*g+r=h := by rw [Nat.mul_comm q g]; exact Nat.div_add_mod h g
    have rg : r≤g := Nat.le_of_lt (Nat.mod_lt h gp)
    have rr : 0<(2:Int)^r := Int.pow_pos (by decide)
    have rs : 0<(2:Int)^(g-r) := Int.pow_pos (by decide)
    have qp : 0<q := Nat.div_pos hg gp
    have ww : (↑V.natAbs : Int)=B := by
      dsimp [V,B]
      rw [Int.natAbs_mul,Int.natAbs_pow,
        Int.natAbs_neg,Int.natCast_mul,Int.natCast_pow,
        Int.natAbs_of_nonneg wp,Int.natAbs_of_nonneg (Int.le_of_lt lp)]
    have nV := Int.le_natAbs (a:=-V)
    rw [Int.natAbs_neg,ww] at nV
    have pV := Int.le_natAbs (a:=V)
    rw [ww] at pV
    have K : L*(2:Int)^g+1=L*2^(g-r)*2^r+1 := by
      conv => lhs; rw [show g=(g-r)+r by omega,Int.pow_add]
      ac_rfl
    have MdR : (d*(2:Int)^r)%3≠0 := by
      rw [Int.mul_emod]
      have NN : d%3=1 ∨ d%3=2 := by
        have L := Int.emod_nonneg d (by decide : (3:Int)≠0)
        have U := Int.emod_lt_of_pos d (by decide : 0<(3:Int))
        omega
      rcases NN with H|H <;> rcases baseTwoPowMod3 r with G|G <;> rw [H,G] <;> decide
    have v3 : V%3=0 := by
      have Q : q=(q-1)+1 := by omega
      dsimp only [V]
      have minus : (-L)%3=0 := by omega
      rw [Q,Int.pow_succ,Int.mul_emod,Int.mul_emod ((-L)^(q-1)) (-L),minus]
      simp
    have E := baseMovingModulus (q:=q) (r:=r) (g:=g) (z:=z)
      (by rw [hh]; exact ledger)
    have negV : -B≤V := by omega
    exact baseMovingWindow (B:=B) lp lm rr rs dp K ⟨negV,pV⟩ test dm MdR v3 E
  · omega

#print axioms baseMovingModulus
#print axioms baseMovingWindow
#print axioms baseMovingLedgerCut
end BB6.F321
