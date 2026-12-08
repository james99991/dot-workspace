import ThinStartupFixedHealth
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452StripRightVectorExact (a b p : Nat) (W : List Nat) :
    let ps := (b::W).take W.length
    (h452NormalizeStripResult a b W [2*p+1,9]).2.2.1 =
      h452O2Age 0 (h452O2Writes a ps).reverse++clockSweep (postPeelO2Reserve W.length) [2*p+1,9] := by
  let ps := (b::W).take W.length
  have LP : ps.length=W.length := by simp [ps]
  obtain ⟨V,LV,E⟩ := h452PostPeelRepeatOldTail a ps [2*p+1,9] (by simp)
  obtain ⟨x,y,F⟩ := h452O2PrefixIndependent a ps [] (2*p+1) 9
  change (postPeelO2Result a ps [2*p+1,9]).1=h452O2Prefix a ps []++[x,y] at F
  rw [h452O2PrefixVector] at F
  simp only [sweepOlderPrefix,List.append_nil] at F
  have Q : V=h452O2Age 0 (h452O2Writes a ps).reverse :=
    (List.append_inj' (E.symm.trans F) (by simp only [clockSweep_length]; rfl)).1
  change _=h452O2Age 0 (h452O2Writes a ps).reverse++clockSweep (postPeelO2Reserve W.length) [2*p+1,9]
  rw [h452StripRightIsO2,←Q]
  simpa only [LP] using E

theorem h452StripLastWritten (a b p : Nat) (W : List Nat) (LW : W.length=366) :
    ((h452NormalizeStripResult a b W [2*p+1,9]).2.2.1[365]?).getD 0=
      2*a+3-postPeelO2Reserve 365 := by
  let ps := (b::W).take W.length
  let A := h452O2Age 0 (h452O2Writes a ps).reverse
  have PS : ps.length=366 := by simp [ps,LW]
  have LN : A.length=366 := by simp only [A,h452O2AgeLength,List.length_reverse,h452O2WritesLength,PS]
  have K := h452StripRightVectorExact a b p W
  change _=A++_ at K
  rw [K,List.getElem?_append_left (by omega : 365<A.length),
    List.getElem?_eq_getElem (by omega : 365<A.length),Option.getD_some]
  unfold A
  have I : 365<(h452O2Writes a ps).reverse.length := by rw [List.length_reverse,h452O2WritesLength,PS]; decide
  rw [h452O2AgeAt _ _ _ I,Nat.zero_add,List.getElem_reverse]
  simp only [h452O2WritesLength,PS,show (366:Nat)-1-365=0 by decide]
  have H (a : Nat) (Q : List Nat) (J : 0<Q.length) :
      (h452O2Writes a Q)[0]'(by rwa [h452O2WritesLength])=2*a+3 := by
    cases Q with
    | nil => simp at J
    | cons h Q => rfl
  rw [H a ps (by omega)]

theorem h452StripTwoTail (a b p : Nat) (W : List Nat) (LW : W.length=366) :
    ((h452NormalizeStripResult a b W [2*p+1,9]).2.2.1).drop 366=
      clockSweep (postPeelO2Reserve 366) [2*p+1,9] := by
  have E := h452StripRightVectorExact a b p W
  let A := h452O2Age 0 (h452O2Writes a ((b::W).take W.length)).reverse
  have LA : A.length=366 := by
    simp [A,h452O2AgeLength,h452O2WritesLength,LW]
  change _=A++_ at E
  rw [E,←LA,List.drop_left,LA,LW]

theorem h452PostThinFixedEnd (j p x y z u s t : Nat) (W R : List Nat)
    (L : W.length=366) (Len : R.length=364)
    (Scale : 2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6)
    (Full : (h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]).2.2.1=
      x::y::z::u::R) :
    let V := ((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14
    2340267520*4^349+9≤V[349]?.getD 0 ∧
    2340267520*4^350+9≤V[350]?.getD 0 := by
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
    have K : 2340267520*4^349+9 ≤ 2*h452StripControl0+3-(2*4^365-2)-512*4^361 := by decide +kernel
    have X : postPeelO2Reserve 365=2*4^365-2 := by omega
    rw [X]
    exact K
  · rw [A0 350 (Or.inr rfl)]
    simp only [show (350:Nat)+12=362 by decide,T]
    have E := postPeelO2ReserveClosed 366
    have S : 4^366≤(4:Nat)^(j+367) := Nat.pow_le_pow_right (by decide) (by omega)
    have D : (512:Nat)*4^362=2*4^366 := by decide +kernel
    have K : 2340267520*(4:Nat)^350+9 ≤ 4^366 := by decide +kernel
    rw [D]
    omega

#print axioms h452StripRightVectorExact
#print axioms h452PostThinFixedEnd
end BB6.H452
