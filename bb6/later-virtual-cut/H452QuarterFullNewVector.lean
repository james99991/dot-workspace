import H452QuarterPeelWindow
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3200000

/-- Processing further high digits appends deposits; it does not change
    any coordinate already determined by the processed input prefix. -/
theorem h452QuarterHighDepositPrefix
    (n p : Nat) (A ps : List Nat) (L : n≤A.length) :
    let f := dTwoFloorHighData n p A ps
    ∃ T : List Nat, dTwoAgedShortDepositedFront f.1 f.2.2 =
      dTwoAgedShortDepositedFront p ps ++ T := by
  induction n generalizing p A ps with
  | zero => exact ⟨[],by simp [dTwoFloorHighData]⟩
  | succ n ih =>
    cases A with
    | nil => simp at L
    | cons a A =>
      have B : n≤(sweepOlderPrefix 4 A).length := by simpa [h452SweepOlderPrefixLength] using L
      obtain ⟨T,E⟩ := ih ((a-5)/2) (sweepOlderPrefix 4 A) (p::ps) B
      exact ⟨(2*((a-5)/2)+3-agedShortReserve ps.length)::T,
        by simpa only [dTwoFloorHighData,dTwoAgedShortDepositedFront,List.append_assoc,List.cons_append,
          List.nil_append] using E⟩

/-- The newer pre-cut words which are consumed in the high pass can
    be read back exactly, including their complete short-pass debit. -/
theorem h452QuarterPeelAllNewExact
    (j p : Nat) (A R cS : List Nat) (J : j≤A.length)
    (Money : h452UniformDeposit 44 2 A) (N : R≠[])
    (E : let f := dTwoFloorHighData j p A []; cS=clockSweep 10 (agedShortChainResult f.1 f.2.2 R).2.1) :
    ∀ i : Nat, i<j → cS[i]?.getD 0=A[i]?.getD 0-12*4^i := by
  let f := dTwoFloorHighData j p A []
  change cS=clockSweep 10 (agedShortChainResult f.1 f.2.2 R).2.1 at E
  intro i I
  let g := dTwoFloorHighData i p A []
  let G := sweepOlderPrefix (2*agedShortReserve i) (A.drop i)
  have GX : g.2.1=G := h452QuarterHighRemaining i p A [] (by omega)
  have GL : G.length=A.length-i := by simp [G,h452SweepOlderPrefixLength]
  have GP : g.2.2.length=i := by
    simpa only [List.length_nil,Nat.add_zero] using h452QuarterHighRegisterLength i p A [] (by omega)
  have X : G[0]'(by omega)=A[i]'(by omega)-2*agedShortReserve i := by
    change (sweepOlderPrefix (2*agedShortReserve i) (A.drop i))[0]'_=_
    rw [h452SweepOlderPrefixAt _ _ 0 (by rw [List.length_drop]; omega)]
    simp only [List.getElem_drop,Nat.add_zero,Nat.pow_zero,Nat.mul_one]
  obtain ⟨v,V,GV⟩ := List.exists_cons_of_ne_nil (show G≠[] by intro K; simp [K] at GL; omega)
  have VX : v=A[i]'(by omega)-2*agedShortReserve i := by simpa only [GV,List.getElem_cons_zero] using X
  have Comp := h452QuarterHighCompose i (j-i) p A [] (by omega)
  change dTwoFloorHighData (i+(j-i)) p A []=
    dTwoFloorHighData (j-i) g.1 g.2.1 g.2.2 at Comp
  rw [show i+(j-i)=j by omega,GX,GV,show j-i=(j-i-1)+1 by omega,dTwoFloorHighData] at Comp
  have Len : j-i-1≤(sweepOlderPrefix 4 V).length := by
    rw [h452SweepOlderPrefixLength]
    rw [GV,List.length_cons] at GL
    omega
  obtain ⟨T,TE⟩ := h452QuarterHighDepositPrefix (j-i-1) ((v-5)/2) (sweepOlderPrefix 4 V) (g.1::g.2.2) Len
  -- The short phase writes the deposits back in chronological order.
  have TE' : dTwoAgedShortDepositedFront f.1 f.2.2=
      (dTwoAgedShortDepositedFront g.1 g.2.2 ++
        [2*((v-5)/2)+3-agedShortReserve i])++T := by
    dsimp only [f]
    rw [Comp]
    simpa only [dTwoAgedShortDepositedFront,GP] using TE
  have TL := h452ShortDepositedLength g.1 g.2.2
  rw [GP] at TL
  have IL : i<(dTwoAgedShortDepositedFront f.1 f.2.2).length := by
    rw [TE']; simp only [List.length_append,List.length_cons,List.length_nil,TL]; omega
  have IR : (dTwoAgedShortDepositedFront f.1 f.2.2)[i]'IL=2*((v-5)/2)+3-agedShortReserve i := by
    have A0 : i<(dTwoAgedShortDepositedFront g.1 g.2.2 ++
        [2*((v-5)/2)+3-agedShortReserve i]).length := by simp [TL]
    have X : (dTwoAgedShortDepositedFront f.1 f.2.2)[i]?.getD 0=2*((v-5)/2)+3-agedShortReserve i := by
      rw [TE',List.getElem?_append_left A0,List.getElem?_append_right (by rw [TL]; exact Nat.le_refl _),
        TL,Nat.sub_self]
      rfl
    simpa only [List.getElem?_eq_getElem IL,Option.getD_some] using X
  have Short := h452QuarterShortVector f.1 f.2.2 R cS N E
  have IL' : i<(sweepOlderPrefix 10 (dTwoAgedShortDepositedFront f.1 f.2.2)).length := by
    simpa only [h452SweepOlderPrefixLength] using IL
  rw [Short,List.getElem?_append_left IL',List.getElem?_eq_getElem IL',Option.getD_some,
    h452SweepOlderPrefixAt _ _ _ IL,IR,List.getElem?_eq_getElem (by omega : i<A.length),Option.getD_some]
  have K := h452AgedShortReserveTriple i
  have M := h452UniformDepositAt 44 2 A Money i (by omega)
  have P : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
  omega

#print axioms h452QuarterHighDepositPrefix
#print axioms h452QuarterPeelAllNewExact
end BB6.H452
