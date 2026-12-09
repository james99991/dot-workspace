import ThinWideLedgerSuffix
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- At every position of the actual mixed peel ledger, expose the
consumed width and resulting control before the transport to U.
The unconsumed suffix pays the exact cumulative slope change. -/
theorem h452LatePeelIndexedSource {s a f : Nat} {A : List Nat} {T U : List (TokL × Nat)}
    (P Q : List Nat) (k : Nat)
    (H : H452LeftLedgerInput s a A T (P++k::Q) f U)
    (S : 4≤s) (Digits : ∀ d∈P, d≤3) :
    let j := P.foldl (fun j k => 4*(j-k)) s
    ∃ (I : P.length<A.length) (b c : Nat) (R : List Nat) (V : List (TokL × Nat)),
      2*c+5=A[P.length]'I-(s*4^P.length-j) ∧
      H452LeftLedgerInput s a A T P b V ∧
      H452LeftLedgerInput (4*(j-k)) (2*c+3-k) (sweepOlderPrefix (4*k) R)
        (tallChildSuffix b V k) Q f U := by
  intro j
  obtain ⟨b,B,V,HP,HQ,Eq,_⟩ := h452InputLedgerSplit P (k::Q) H S Digits
  change B=sweepOlderPrefix (s*4^P.length-j) (A.drop P.length) at Eq
  change H452LeftLedgerInput j b B V (k::Q) f U at HQ
  cases HQ with
  | @cons _ _ _ R _ _ _ _ c Rest =>
    have L := congrArg List.length Eq
    simp only [List.length_cons,h452SweepOlderPrefixLength,List.length_drop] at L
    have I : P.length<A.length := by omega
    have E := congrArg (fun V : List Nat => V[0]?.getD 0) Eq
    have KK : 0<(A.drop P.length).length := by simp only [List.length_drop]; omega
    simp only [List.getElem?_cons_zero,Option.getD_some] at E
    rw [List.getElem?_eq_getElem
      (by rw [h452SweepOlderPrefixLength]; exact KK),h452SweepOlderPrefixAt _ _ _ KK,
      List.getElem_drop,Nat.add_zero,Nat.pow_zero,Nat.mul_one,Option.getD_some] at E
    exact ⟨I,b,c,R,V,E,HP,Rest⟩

#print axioms h452LatePeelIndexedSource
end BB6.H452
