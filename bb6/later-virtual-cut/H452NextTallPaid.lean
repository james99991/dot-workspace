import H452NextTallRetired
import H452F4StartupHeadTail
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452TallPaidFromProtected (p w i : Nat) (A R : List Nat)
    (I : i<A.length) (H : 2340267520*4^i≤A[i]) :
    h452TallPaidAt (p::(sweepOlderPrefix 2340267456 A++w::R)) (i+1) =
      A[i]-2340267520*4^i+16 := by
  unfold h452TallPaidAt
  have LI : i<(sweepOlderPrefix 2340267456 A).length := by rwa [h452SweepOlderPrefixLength]
  rw [List.getElem?_cons_succ,List.getElem?_append_left LI,List.getElem?_eq_getElem LI,Option.getD_some,
    h452SweepOlderPrefixAt _ A i I,Nat.sub_sub]
  have F : (4:Nat)^(i+1)=4^i*4 := by rw [Nat.pow_succ]
  have O : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
  rw [F]
  omega

theorem h452TallPaidSeed (p : Nat) (R : List Nat) : h452TallPaidAt (p::R) 0=p := by
  simp [h452TallPaidAt]

#print axioms h452TallPaidFromProtected
end BB6.H452
