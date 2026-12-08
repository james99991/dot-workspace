import H452F4EndBudget
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def h452FirstALongJ : Nat := (39040273408*4^349-11132974)/6

theorem h452FirstALongJSpec :
    39040273408*4^349-11132928=6*h452FirstALongJ+46 ∧ h452FirstALongJ%3=1 := by
  constructor <;> decide +kernel

theorem h452PowFourModThree (n : Nat) : (4:Nat)^n%3=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem h452UpperClosedCounts (N J : Nat)
    (NN : 1000000≤N) (JM : J%3=1) (NM : N%3=1)
    (JB : 16*J≤7*N) :
    let q := N-8700
    let m := N+4192
    let z := (61*N-383604-J)/3
    8*N-43804=2*m+6*q+12 ∧ 24*N-208752=24*q+48 ∧
    224*N-1577056=6*z+200+2*J+96*q+6*m ∧
    59748+27648*q+1728*m+1728*z=64512*N-576*J-454189980 := by
  intro q m z
  have B : J+383604≤61*N := by omega
  have Div : (61*N-383604-J)%3=0 := by omega
  have ZZ : 3*z=61*N-383604-J := by dsimp only [z]; omega
  refine ⟨?_,?_,?_,?_⟩ <;> dsimp only [q,m] <;> omega

/-- Enough for the final literal connector, without assuming the stronger
canonical fresh-head line. The inequality is the ordinary D2 head budget. -/
theorem h452UpperLeftPaysFromOrdinary (Q x J q z : Nat)
    (NN : 1000≤Q) (JB : 16*J≤7*(1024*Q))
    (QEq : q=1024*Q-8700)
    (ZEq : 3*z=61*(1024*Q)-383604-J)
    (H : 1045*(1024*Q)/8≤3*(1216*Q+2*x-1)+775823) :
    let D := 448*Q+2*x-14522+1
    D%2=1 ∧ 2*q+2*z+11≤D ∧
    3*(D-5-2*q-2*z)+521*(1024*Q)/4 =
      3*(1216*Q+2*x-1)+2*J+775833 := by
  intro D
  have D0 : 14522≤448*Q+2*x := by omega
  have G : 2*q+2*z+11≤D := by dsimp only [D]; omega
  refine ⟨?_,G,?_⟩
  · dsimp only [D]
    omega
  · dsimp only [D] at G ⊢
    omega

theorem h452UpperFixedDebts (j : Nat) (JJ : 1≤j) :
    let N := 1024*4^(j+360)
    16*h452FirstALongJ≤7*N ∧ h452UpperEDebt≤19*N := by
  intro N
  have L : (4:Nat)^361≤4^(j+360) := Nat.pow_le_pow_right (by decide) (by omega)
  have J : 16*h452FirstALongJ≤7*(1024*4^361) := by decide +kernel
  have E : h452UpperEDebt≤19*(1024*4^361) := by decide +kernel
  dsimp only [N]
  omega

theorem h452UpperRightPaysExact (N C J E : Nat)
    (NN : 1000000≤N) (C0 : C=224*N-1577056)
    (JB : 16*J≤7*N) (GB : h452UpperEDebt≤19*N)
    (EE : E=1024*N-h452UpperEDebt) :
    4*C+16*J+210≤E ∧ E-4*C-16*J-168≥102*N-168 := by
  omega

#print axioms h452UpperClosedCounts
#print axioms h452UpperLeftPaysFromOrdinary
#print axioms h452UpperFixedDebts
#print axioms h452UpperRightPaysExact
end BB6.H452
