import F321MovingModulus

namespace BB6.F321

def nineG12ScaleBound (h g : Nat) (D : Int) : Prop :=
  let W : Int := 9513796623*(h:Int)+38054412336*(g:Int)+313965297372
  let B : Int := 3^(h/g)*W
  3*2^g+1 ≤ D*(B+D)+B

/-- All-scale moving divisibility criterion for either lower-depth F321 ledger. -/
theorem nineG12LowerScaleCut {h g Z D : Nat}
    (gp : 0<g) (hg : g≤h)
    (phase : D=25370689600 ∨ D=38055493712)
    (led : 12684804112*((3*2^g+1)*Z)=
      D*2^h+9513796623*h+38054412336*g+313965297372) :
    nineG12ScaleBound h g D := by
  let W : Int := 9513796623*(h:Int)+38054412336*(g:Int)+313965297372
  have E := congrArg (fun n : Nat => (n:Int)) led
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow] at E
  change 12684804112*((3*2^g+1)*(Z:Int)) = (D:Int)*2^h+9513796623*(h:Int)+38054412336*(g:Int)+313965297372 at E
  have EI : (3*2^g+1)*(12684804112*(Z:Int))=(D:Int)*2^h+W := by
    dsimp [W]
    rw [show (3*(2:Int)^g+1)*(12684804112*(Z:Int))=
      12684804112*((3*2^g+1)*(Z:Int)) by ac_rfl]
    rw [E]
    ac_rfl
  have dp : 0<(D:Int) := by rcases phase with rfl|rfl <;> decide
  have dm : (D:Int)%3≠0 := by rcases phase with rfl|rfl <;> decide
  have wp : 0≤W := by dsimp [W]; omega
  exact arbitraryMovingLedgerCut gp hg dp wp dm EI

#print axioms nineG12LowerScaleCut
end BB6.F321
