import H452F4Controls
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem h452PostThinFixedEndExact (j p x y z u s t : Nat) (W R : List Nat)
    (L : W.length=366) (Len : R.length=364)
    (Scale : 2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6)
    (Full : (h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]).2.2.1=
      x::y::z::u::R) :
    let V := ((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14
    V[349]?.getD 0=(39040273408+2340267520)*4^349-1 ∧
    V[350]?.getD 0=2*p+1+2-4*4^366 := by
  intro V
  have H := h452StripLastWritten h452StripControl0 h452StripControl1 p W L
  have T := congrArg List.head? (h452StripTwoTail h452StripControl0 h452StripControl1 p W L)
  rw [Full] at H T
  have N0 : 361<R.length := by omega
  have N1 : 362<R.length := by omega
  simp only [List.getElem?_cons_succ,List.getElem?_eq_getElem N0,Option.getD_some] at H
  simp only [List.head?_drop,List.getElem?_cons_succ,List.getElem?_eq_getElem N1,clockSweep,
    List.head?_cons,Option.some.injEq] at T
  have A0 (i : Nat) (I : i=349 ∨ i=350) : V[i]?.getD 0=R[i+12]'(by omega)-512*4^(i+12) := by
    have KI : i<V.length := by simp only [V,List.length_drop,List.length_cons,clockSweep_length,Len]; omega
    rw [List.getElem?_eq_getElem KI,Option.getD_some]
    simp only [V,List.getElem_drop,show 14+i=(i+12)+1+1 by omega,List.getElem_cons_succ]
    exact h452ClockSweepNonlastAt 512 R (i+12) (by omega)
  constructor
  · rw [A0 349 (Or.inl rfl)]
    simp only [show (349:Nat)+12=361 by decide,H]
    have E := postPeelO2ReserveClosed 365
    have K : (39040273408+2340267520)*4^349-1 = 2*h452StripControl0+3-(2*4^365-2)-512*4^361 := by decide +kernel
    have X : postPeelO2Reserve 365=2*4^365-2 := by omega
    rw [X]
    exact K.symm
  · rw [A0 350 (Or.inr rfl)]
    simp only [show (350:Nat)+12=362 by decide,T]
    have E := postPeelO2ReserveClosed 366
    have D : (512:Nat)*4^362=2*4^366 := by decide +kernel
    rw [D]
    omega

#print axioms h452PostThinFixedEndExact
end BB6.H452
