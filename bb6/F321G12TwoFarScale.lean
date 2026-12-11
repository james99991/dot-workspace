import F321MovingBase

set_option maxHeartbeats 350000
set_option maxRecDepth 8192
namespace BB6.F321

def twoFarD (q n : Int) : Int :=
  3171201028*(4*n*q-8*(4*q+1))+(4*q+1)*1081376

def twoFarW (q h k g : Int) : Int :=
  (4*q+1)*(9513796623*h+38054412336*g+16395600)+
    3171201028*(48*q*k+684*q+99)

private theorem eliminateTwoFarV {q n P h k g Z K V W : Int}
    (mass : 12*V+W+3*h+3=8*P)
    (wForm : 3171201028*W=1081376*P+193539*h+16395600)
    (loc : K*Z+3*(4*q+1)*V=n*q*P+12*q*(g+k)+168*q+3*g+24) :
    K*(12684804112*Z)=twoFarD q n*P+twoFarW q h k g := by
  let L : Int := 4*q+1
  let A : Int := 3171201028
  have E := congrArg (fun x : Int => 4*x) loc
  have M := congrArg (fun x : Int => L*x) mass
  have C : 4*(K*Z)+L*(8*P)=4*(n*q*P+12*q*(g+k)+168*q+3*g+24)
      +L*(W+3*h+3) := by
    change 4*(K*Z+3*L*V)=4*(n*q*P+12*q*(g+k)+168*q+3*g+24) at E
    change L*(12*V+W+3*h+3)=L*(8*P) at M
    grind
  have CC := congrArg (fun x : Int => A*x) C
  have MW := congrArg (fun x : Int => L*x) wForm
  change A*(4*(K*Z)+L*(8*P))=A*(4*(n*q*P+12*q*(g+k)+168*q+3*g+24)
    +L*(W+3*h+3)) at CC
  change L*(A*W)=L*(1081376*P+193539*h+16395600) at MW
  unfold twoFarD twoFarW
  dsimp [A,L] at CC MW
  grind

theorem twoFarLinearW {U W P h : Int}
    (hu : 258052*U+64513*h+304160=327680*P)
    (old : 3*U+12289*W=8*P+60) :
    3171201028*W=1081376*P+193539*h+16395600 := by
  have E := congrArg (fun x : Int => 258052*x) old
  have H := congrArg (fun x : Int => 3*x) hu
  have E' : 3*(258052*U)+3171201028*W=2064416*P+15483120 := by
    clear hu old H
    grind
  have H' : 3*(258052*U)+(193539*h+912480)=983040*P := by
    clear hu old E E'
    grind
  have A : (2064416*P) - (983040*P)=1081376*P := by
    clear hu old E H E' H'
    grind
  have diff {u v w a b t : Int} (X : u+v=a+b) (Y : u+w=t) :
      v=(a-t)+b+w := by
    clear hu old E H E' H' A
    omega
  have G := diff E' H'
  rw [A] at G
  clear hu old E H E' H' A
  omega

/-- Eliminate both inherited reset counters analytically. With n = 16, 20
or 32 for the three allowed depth/phase pairs, this is a single exact
ledger at all scales, not a sampled fit. -/
theorem twoFarAffineEliminate {q n P h k g Z K V W U : Int}
    (mass : 12*V+W+3*h+3=8*P)
    (uForm : 258052*U+64513*h+304160=327680*P)
    (old : 3*U+12289*W=8*P+60)
    (loc : K*Z+3*(4*q+1)*V=n*q*P+12*q*(g+k)+168*q+3*g+24) :
    K*(12684804112*Z)=twoFarD q n*P+twoFarW q h k g :=
  eliminateTwoFarV mass (twoFarLinearW uForm old) loc

private theorem twoPowMod3Positive (n : Nat) :
    (2:Int)^n%3=1 ∨ (2:Int)^n%3=2 := by
  induction n with
  | zero => exact Or.inl (by decide)
  | succ n ih =>
    rw [Int.pow_succ,Int.mul_emod]
    rcases ih with H|H
    · exact Or.inr (by rw [H]; decide)
    · exact Or.inl (by rw [H]; decide)

private theorem d16 (q : Int) :
    twoFarD q 16=101482758400*q-25368526848 := by unfold twoFarD; grind
private theorem d20 (q : Int) :
    twoFarD q 20=152221974848*q-25368526848 := by unfold twoFarD; grind
private theorem d32 (q : Int) :
    twoFarD q 32=304439624192*q-25368526848 := by unfold twoFarD; grind

private theorem dPos {q n : Int} (qp : 1≤q) (ns : n=16 ∨ n=20 ∨ n=32) :
    0<twoFarD q n := by
  rcases ns with rfl|rfl|rfl
  · rw [d16]; omega
  · rw [d20]; omega
  · rw [d32]; omega

private theorem dMod3 {k : Nat} {n : Int} (ns : n=16 ∨ n=20 ∨ n=32) :
    twoFarD (2^k) n % 3 ≠ 0 := by
  rcases ns with rfl|rfl|rfl
  · rw [d16,Int.sub_emod,Int.mul_emod]
    rcases twoPowMod3Positive k with Q|Q <;> rw [Q] <;> decide
  · rw [d20,Int.sub_emod,Int.mul_emod]
    rcases twoPowMod3Positive k with Q|Q <;> rw [Q] <;> decide
  · rw [d32,Int.sub_emod,Int.mul_emod]
    rcases twoPowMod3Positive k with Q|Q <;> rw [Q] <;> decide

/-- A two-length moving-modulus inequality, valid at every admissible scale.
The base L grows with the inner High length k. -/
theorem twoFarMovingScaleCut {h k g : Nat} {n Z : Int}
    (ns : n=16 ∨ n=20 ∨ n=32) (gp : 0<g) (hg : g≤h)
    (led : (3*(4*2^k+1)*2^g+1)*(12684804112*Z)=
      twoFarD (2^k) n*2^h+twoFarW (2^k) h k g) :
    let L : Int := 3*(4*2^k+1)
    let D := twoFarD (2^k) n
    let B := L^(h/g)*twoFarW (2^k) h k g
    L*2^g+1≤D*(B+D)+B := by
  have qp : 0<(2:Int)^k := Int.pow_pos (by decide)
  have wp : 0≤twoFarW (2^k) h k g := by
    unfold twoFarW
    have h0 : 0≤(h:Int) := by omega
    have k0 : 0≤(k:Int) := by omega
    have g0 : 0≤(g:Int) := by omega
    have A : 0≤(4*(2:Int)^k+1)*(9513796623*h+38054412336*g+16395600) :=
      Int.mul_nonneg (by omega) (by omega)
    have B : 0≤48*(2:Int)^k*k :=
      Int.mul_nonneg (by omega) k0
    omega
  exact baseMovingLedgerCut (by omega) (by omega) gp hg (dPos (by omega) ns) wp (dMod3 ns) led

#print axioms twoFarAffineEliminate
#print axioms twoFarMovingScaleCut
end BB6.F321
