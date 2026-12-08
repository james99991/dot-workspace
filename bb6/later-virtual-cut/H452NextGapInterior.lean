import H452NextGapSources
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452GapRetiredPacketAt (k a b : Nat) (R : List Nat)
    (B : h452NormalizeTallRunBudget k a R) (L : k+2≤R.length)
    (i : Nat) (I : i+2<k)
    (H : 23≤h452TallPaidAt R i) (O : h452TallPaidAt R i%2=1) :
    (((h452TallRetired k a b R).drop 1).map (fun v => 2*v+3))[i+1]?.getD 0 =
      h452TallPaidAt R i-16 := by
  let V := h452TallRetired k a b R
  have K : V.length=k := (h452TallRetiredShape k a b R [] B).1
  have J : i+1<((V.drop 1).map (fun v => 2*v+3)).length := by simp [K]; omega
  change ((V.drop 1).map (fun v => 2*v+3))[i+1]?.getD 0=_
  rw [List.getElem?_eq_getElem J,Option.getD_some]
  simp only [List.getElem_map,List.getElem_drop,show 1+(i+1)=i+2 by omega]
  have P := h452TallRetiredAt k a b R B L i I
  change V[i+2]?.getD 0=_ at P
  rw [List.getElem?_eq_getElem (by omega),Option.getD_some] at P
  rw [P]
  exact h452GapDecodedPayer _ H O

theorem h452GapRetiredInteriorFromProtected (p w a b i : Nat) (A R : List Nat)
    (I : i<A.length) (H : 2340267520*4^i+3074958752*4^(i+2)+1≤A[i])
    (O : A[i]%2=1)
    (B : h452NormalizeTallRunBudget 344 a (p::(sweepOlderPrefix 2340267456 A++w::R)))
    (L : 346≤(p::(sweepOlderPrefix 2340267456 A++w::R)).length) (Pos : i≤340) :
    let V := ((h452TallRetired 344 a b (p::(sweepOlderPrefix 2340267456 A++w::R))).drop 1).map (fun v => 2*v+3)
    3074958752*4^(i+2)+1≤V[i+2]?.getD 0 ∧ V[i+2]?.getD 0%2=1 := by
  intro V
  have F := h452TallPaidFromProtected p w i A R I (by omega)
  have PP : 23≤h452TallPaidAt (p::(sweepOlderPrefix 2340267456 A++w::R)) (i+1) := by
    have H0 : 1≤(4:Nat)^(i+2) := Nat.one_le_pow _ _ (by decide)
    rw [F]
    omega
  have PO : h452TallPaidAt (p::(sweepOlderPrefix 2340267456 A++w::R)) (i+1)%2=1 := by
    rw [F]
    have K : (2340267520*4^i:Nat)%2=0 := by rw [Nat.mul_mod]; simp
    omega
  have E := h452GapRetiredPacketAt 344 a b (p::(sweepOlderPrefix 2340267456 A++w::R)) B L
    (i+1) (by omega) PP PO
  change V[i+2]?.getD 0=_ at E
  rw [E,F]
  have K : (2340267520*4^i:Nat)%2=0 := by rw [Nat.mul_mod]; simp
  omega

#print axioms h452GapRetiredPacketAt
#print axioms h452GapRetiredInteriorFromProtected
end BB6.H452
