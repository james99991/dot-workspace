import F321G12Determinant

namespace BB6.F321

set_option maxRecDepth 8192

def smallPowMod (a k : Nat) : Nat → Nat → Nat
  | 0,_ => 1%k
  | f+1,n =>
    let x := smallPowMod a k f (n/2)
    (x*x*(if n%2=0 then 1 else a))%k

theorem smallPowMod_correct (a k f n : Nat) (fit : n<2^f) :
    smallPowMod a k f n=a^n%k := by
  induction f generalizing n with
  | zero =>
    have n0 : n=0 := by simpa using fit
    subst n
    rfl
  | succ f ih =>
    rw [smallPowMod,ih (n/2) (by rw [Nat.pow_succ] at fit; omega)]
    have E : n=n/2+n/2+n%2 := by omega
    conv => rhs; rw [E,Nat.pow_add,Nat.pow_add]
    have bit : (if n%2=0 then 1 else a)=a^(n%2) := by
      split
      · rename_i z
        simp [z]
      · rename_i o
        have o' : n%2=1 := by omega
        simp [o']
    rw [bit,Nat.mul_mod (a^(n/2)*a^(n/2)) (a^(n%2)) k,
      Nat.mul_mod (a^(n/2)) (a^(n/2)) k,
      ←Nat.mul_mod ((a^(n/2)%k)*(a^(n/2)%k)) (a^(n%2)) k]

private theorem addSameMod {a b k : Nat} (e : a%k=b%k) (c : Nat) :
    (a+c)%k=(b+c)%k := by
  rw [Nat.add_mod a c,Nat.add_mod b c,e]

private theorem fullLedgerResidue {h g Z k D f : Nat}
    (fit : h<2^f)
    (factor : (12684804112*(3*2^g+1))%k=0)
    (ledger : 12684804112*((3*2^g+1)*Z)=
      D*2^h+9513796623*h+38054412336*g+313965297372) :
    (D*smallPowMod 2 k f h+9513796623*h+38054412336*g+313965297372)%k=0 := by
  have E := congrArg (·%k) ledger
  change _=(D*2^h+9513796623*h+38054412336*g+313965297372)%k at E
  rw [←Nat.mul_assoc 12684804112, Nat.mul_mod (12684804112*(3*2^g+1)) Z k, factor,
    Nat.zero_mul,Nat.zero_mod] at E
  rw [smallPowMod_correct _ _ _ _ fit]
  have M : (D*(2^h%k))%k=(D*2^h)%k := by
    rw [Nat.mul_mod D (2^h%k),Nat.mod_mod,←Nat.mul_mod D (2^h)]
  exact (addSameMod (addSameMod (addSameMod M _) _) _).trans E.symm

theorem nineG12FixedHigher4456 {g Z : Nat}
    (gCase : g=3 ∨ g=11)
    (ledger : 12684804112*((3*2^g+1)*Z)=
      76109906048*2^143753628+9513796623*143753628+38054412336*g+313965297372) :
    False := by
  rcases gCase with rfl|rfl
  · have H := fullLedgerResidue (k:=5) (g:=3) (f:=28) (by decide) (by decide) ledger
    exact (by decide : (76109906048*smallPowMod 2 5 28 143753628+9513796623*143753628+
      38054412336*3+313965297372)%5≠0) H
  · have H := fullLedgerResidue (k:=1229) (g:=11) (f:=28) (by decide) (by decide) ledger
    exact (by decide : (76109906048*smallPowMod 2 1229 28 143753628+9513796623*143753628+
      38054412336*11+313965297372)%1229≠0) H

#print axioms smallPowMod_correct
#print axioms nineG12FixedHigher4456
end BB6.F321
