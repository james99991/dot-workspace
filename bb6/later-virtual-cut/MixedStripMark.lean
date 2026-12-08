import MixedStripExactRail
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452ClockSweepNonlastAt (q : Nat) (R : List Nat) (i : Nat) (I : i+1<R.length) :
    (clockSweep q R)[i]'(by rw [clockSweep_length]; omega)=R[i]'(by omega)-q*4^i := by
  induction i generalizing q R with
  | zero =>
    cases R with
    | nil => simp at I
    | cons h R =>
      cases R with
      | nil => simp at I
      | cons x R => simp only [clockSweep,List.getElem_cons_zero,Nat.pow_zero,Nat.mul_one]
  | succ i ih =>
    cases R with
    | nil => simp at I
    | cons h R =>
      cases R with
      | nil => simp at I
      | cons x R =>
        have K := ih (4*q) (x::R) (by simp only [List.length_cons] at I ⊢; omega)
        simp only [clockSweep,List.getElem_cons_succ,Nat.pow_succ]
        rw [show q*(4^i*4)=(4*q)*4^i by ac_rfl]
        exact K

private theorem h452WidthAfterShortArithmetic (w X Y : Nat) (E : w=170784408*X-25)
    (F : 512*Y=134217728*X) (P : 1≤X) :
    w-512*Y=36566680*X-25 := by omega

theorem h452StripRail360 (a b p : Nat) (W : List Nat) (L : W.length=366)
    (E : (b::W)[4]'(by simp only [List.length_cons]; omega)=152501068*4^347-15) :
    ∃ (R : List Nat), R=(h452NormalizeStripResult a b W [2*p+1,9]).2.2.1 ∧
      ∃ (I : 360<R.length), R[360]'I=170784408*4^347-25 := by
  obtain ⟨R,RE,J,H⟩ := h452StripRailAt a b p W 4 (by omega)
  simp only [L,show 366-2-4=360 by decide] at J H
  refine ⟨R,RE,J,?_⟩
  have B := postPeelO2ReserveClosed 360
  have T : (4:Nat)^360=67108864*4^347 := by decide +kernel
  have N : 1≤(4:Nat)^347 := Nat.one_le_pow _ _ (by decide)
  have EA : 152501068*4^347≥15 := by omega
  rw [T] at B
  omega

theorem h452StartupMarkedRailOfStrip
    (a b p x y z u z' u' : Nat) (W R : List Nat) (L : W.length=366)
    (E : (b::W)[4]'(by simp only [List.length_cons]; omega)=152501068*4^347-15)
    (Full : (h452NormalizeStripResult a b W [2*p+1,9]).2.2.1=x::y::z::u::R)
    (Len : 357<R.length) :
    ∃ (I : 344<(((2*z'+7)::(2*u'+7)::clockSweep 512 R).drop 14).length),
      (((2*z'+7)::(2*u'+7)::clockSweep 512 R).drop 14)[344]'I=2340267520*4^344-25 := by
  obtain ⟨V,VE,VI,VH⟩ := h452StripRail360 a b p W L E
  have VR := VE.trans Full
  have T : R[356]'(by omega)=170784408*4^347-25 := by
    simpa only [VR,List.getElem_cons_succ] using VH
  have J : 344<(((2*z'+7)::(2*u'+7)::clockSweep 512 R).drop 14).length := by
    simp only [List.length_drop,List.length_cons,clockSweep_length]
    omega
  refine ⟨J,?_⟩
  simp only [List.getElem_drop,List.getElem_cons_succ]
  rw [h452ClockSweepNonlastAt 512 R 356 (by omega)]
  have M : (512:Nat)*4^356=134217728*4^347 := by decide +kernel
  have X := h452WidthAfterShortArithmetic _ _ _ T M (Nat.one_le_pow _ _ (by decide))
  exact X.trans (by
    have H : (36566680:Nat)*4^347=2340267520*4^344 := by decide +kernel
    rw [H])

#print axioms h452StripRail360
#print axioms h452StartupMarkedRailOfStrip
end BB6.H452
