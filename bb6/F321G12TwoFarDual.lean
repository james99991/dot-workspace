import F321G12TwoFarScale

set_option maxHeartbeats 300000
namespace BB6.F321

private theorem removeInnerPower {m a b Q X Y z : Int}
    (defM : m=a*Q+b) (ledger : m*z=Q*X+Y) :
    m∣a*Y-b*X := by
  refine ⟨a*z-X,?_⟩
  have E := congrArg (fun t : Int => a*t) ledger
  have F := congrArg (fun t : Int => t*X) defM
  change a*(m*z)=a*(Q*X+Y) at E
  change m*X=(a*Q+b)*X at F
  grind

/-- Eliminate 2^k instead of 2^g. This leaves an exact divisor for
the coupled modulus (12·2^(k+g) + 3·2^g + 1); a dual size bound
still requires controlling the nonunit offset 3·2^g+1. -/
theorem twoFarDualModulus {P h k g n Z : Int} {Q G : Int}
    (led : (3*(4*Q+1)*G+1)*(12684804112*Z)=
      twoFarD Q n*P+twoFarW Q h k g) :
    let a : Int := 12*G
    let b : Int := 3*G+1
    let M : Int := 9513796623*h+38054412336*g+16395600
    let X : Int := (3171201028*(4*n-32)+4325504)*P+4*M+3171201028*(48*k+684)
    let Y : Int := -25368526848*P+M+313948901772
    (a*Q+b)∣a*Y-b*X := by
  dsimp only
  apply removeInnerPower (Q:=Q) (z:=12684804112*Z) rfl
  unfold twoFarD twoFarW at led
  grind

#print axioms twoFarDualModulus
end BB6.F321
