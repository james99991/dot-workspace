import F321PhaseTwoConnector

namespace BB6.F321
set_option maxHeartbeats 1500000

private theorem twoPowDvd {m h : Nat} (hm : m≤h) : 2^m ∣ 2^h := by
  refine ⟨2^(h-m),?_⟩
  have H : h=m+(h-m) := by omega
  calc
    2^h = 2^(m+(h-m)) := congrArg (fun t : Nat => (2:Nat)^t) H
    _ = _ := by rw [Nat.pow_add]

private theorem modRemainderFromFamilySeven {a h B j : Nat}
    (hh : h=174+384*j) (hB : 769*B=1275*2^h+1523)
    (ha : a+h+7=B+5*2^h) :
    a+2=64*((a+2)/64) ∧ ((a+2)/64)%4=1+2*(j%2) := by
  have P := twoPowDvd (m:=8) (h:=h) (by omega)
  obtain ⟨t,ht⟩ := P
  change 2^h=256*t at ht
  have hr : B%256=243 := by
    clear hh ha
    omega
  have hrem : h%256=174-128*(j%2) := by
    clear hB ha hr ht
    omega
  clear hB hh
  omega

/-- In even members of the prepared H^(174+384j) F H^7 family,
the all-Far ancestry is impossible. The Middle interval is exact. -/
theorem phaseTwoFamilySevenEvenMiddleOnly {a h B j : Nat}
    (hh : h=174+384*j) (hB : 769*B=1275*2^h+1523)
    (ha : a+h+7=B+5*2^h) (he : j%2=0) :
    let U := (a+2)/64
    CounterReach a 2 ↔
      ∃ z, z%6=1 ∧ CounterReach (U+z) z ∧
        let x := 16*U-2
        2*x+2≤U+2*z+13 ∧ U+2*z+13≤4*x := by
  obtain ⟨hA,hU⟩ := modRemainderFromFamilySeven hh hB ha
  have dbound : 3≤(a+2)/64 := by
    have H (k : Nat) : 2^(174+k)>174+k+192 := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [show 174+(k+1)=174+k+1 by omega,Nat.pow_succ]
        omega
    have H' := H (h-174)
    rw [show 174+(h-174)=h by omega] at H'
    omega
  simpa only [show (4:Nat)^3=64 by decide, show (4:Nat)^2=16 by decide]
    using phaseTwoFarBlocked 2 (a:=a) (U:=(a+2)/64) (by simpa using hA)
      dbound (by omega) (by omega)

private theorem modRemainderFromFamilyNine {a h B j : Nat}
    (hh : h=20892+32256*j) (hB : 64513*B=5115*2^h+18405)
    (ha : a+h+7=B+5*2^h) :
    a+2=4*((a+2)/4) ∧ ((a+2)/4)%8=1 := by
  have P := twoPowDvd (m:=5) (h:=h) (by omega)
  obtain ⟨t,ht⟩ := P
  change 2^h=32*t at ht
  have hr : B%32=5 := by
    clear hh ha
    omega
  have hrem : h%32=28 := by
    clear hB ha hr ht
    omega
  clear hB hh
  omega

/-- The complete previously prepared H^(20892+32256j) F^3 H^9
family has no all-Far ancestry branch into phase two. -/
theorem phaseTwoFamilyNineMiddleOnly {a h B j : Nat}
    (hh : h=20892+32256*j) (hB : 64513*B=5115*2^h+18405)
    (ha : a+h+7=B+5*2^h) :
    let U := (a+2)/4
    CounterReach a 2 ↔
      ∃ z, (z%24=13 ∨ z%24=19) ∧ CounterReach (U+z) z ∧
        let x := U-2
        2*x+2≤U+2*z+1 ∧ U+2*z+1≤4*x := by
  obtain ⟨hA,hU⟩ := modRemainderFromFamilyNine hh hB ha
  have dbound : 9≤(a+2)/4 := by
    have H (k : Nat) : 2^(8+k)>8+k+36 := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [show 8+(k+1)=8+k+1 by omega,Nat.pow_succ]
        omega
    have H' := H (h-8)
    rw [show 8+(h-8)=h by omega] at H'
    omega
  have H := phaseTwoFarBlocked 0 (a:=a) (U:=(a+2)/4) (by simpa using hA)
    (by omega) (by omega) (by omega)
  simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.add_zero] at H
  constructor
  · intro hr
    obtain ⟨z,hz,hreach,hinterval⟩ := H.mp hr
    have hbig : 2<z := by omega
    have hres := typeOneLineModEight hreach hU hz hbig
    exact ⟨z,by omega,hreach,hinterval⟩
  · rintro ⟨z,hz,hreach,hinterval⟩
    exact H.mpr ⟨z,by omega,hreach,hinterval⟩

/-- Authentic (26,2) shows why the Far alternative must be retained. -/
theorem phaseTwoTwentySixAuthentic : CounterReach 26 2 :=
  counterRunReach 6 1 1 26 2 CounterReach.root (by decide)

theorem phaseTwoTwentySixOnlyFar (z : Nat) (hz : z%6=1)
    (hr : PhaseTwoRoute 26 0 7 z) : z=7 := by
  unfold PhaseTwoRoute at hr
  omega

theorem phaseTwoEighteenAuthentic : CounterReach 18 2 :=
  counterRunReach 3 1 1 18 2 CounterReach.root (by decide)

theorem phaseTwoTwentySixNoMiddle (z : Nat) (hz : z%6=1) :
    ¬ (12≤8+2*z ∧ 8+2*z≤20) := by omega

theorem phaseTwoEighteenNoFar (z : Nat) (hz : z%6=1) :
    6+2*z+6≠20 := by omega

theorem phaseTwoEighteenOnlyMiddle (z : Nat) (hz : z%6=1)
    (hr : PhaseTwoRoute 18 0 5 z) : z=1 := by
  unfold PhaseTwoRoute at hr
  omega

#print axioms phaseTwoFamilySevenEvenMiddleOnly
#print axioms phaseTwoFamilyNineMiddleOnly
#print axioms phaseTwoTwentySixAuthentic
#print axioms phaseTwoTwentySixOnlyFar
#print axioms phaseTwoEighteenOnlyMiddle
#print axioms phaseTwoEighteenAuthentic
#print axioms phaseTwoTwentySixNoMiddle
#print axioms phaseTwoEighteenNoFar
end BB6.F321
