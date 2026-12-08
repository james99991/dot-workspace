section
/-- Each child-1 move adds one ordinary short-chain pair to the
left suffix. The accumulator order is exactly reversed. -/
theorem dTwoFloorChildOneTail {j a c : Nat} {T U : List (TokL × Nat)} (x : Nat)
    (Ea : a=2*x+2) (H : AgedLeftPath a T (List.replicate j 1) c U) :
    ∃ (y : Nat) (ps : List Nat), c=2*y+2 ∧ ps.length=j ∧
      U=ps.foldr (fun q V => (.Z,0)::(.W,2*q+4)::V) T := by
  induction j generalizing a c T U x with
  | zero =>
    cases H
    exact ⟨x,[],Ea,rfl,rfl⟩
  | succ j ih =>
    rw [List.replicate_succ] at H
    cases H with
    | cons a b k T H =>
      obtain ⟨y,ps,E,L,F⟩ := ih b (by omega) H
      refine ⟨y,ps++[x],E,by simp [L],?_⟩
      rw [List.foldr_append,F]
      simp only [tallChildSuffix,List.foldr_cons,List.foldr_nil]
      rw [Ea,show 2*x+2+2=2*x+4 by omega]

#print axioms dTwoFloorChildOneTail
end
section
/-- The fixed 13-digit descent before W2 supplies all of the 36-token
suffix in the fixed-floor stencil; the child-1 accumulator is untouched. -/
theorem dTwoFloorFixedPath {a z : Nat} {U V : List (TokL × Nat)} (y : Nat)
    (E : a=2*y+2) (H : AgedLeftPath a U laterBuriedFloor z V) :
    ∃ (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat),
      z=2*b13+1 ∧ V=(.O,1)::(.W,0)::(.Z,0)::(.W,2*b12+3)::(.O,1)::(.W,2*b11+2)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b10+3)::(.O,1)::(.W,2*b9+5)::(.O,1)::(.W,2*b8+5)::(.O,1)::(.W,2*b7+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b6+2)::(.Z,0)::(.W,2*b5+5)::(.O,1)::(.W,2*b4+4)::(.Z,0)::(.W,2*b3+2)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b2+0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b1+3)::(.O,1)::(.W,2*y+4)::U := by
  subst a
  change AgedLeftPath (2*y+2) U [0,3,3,1,0,1,2,0,0,0,3,0,2] z V at H
  cases H with
  | cons a b1 k T H =>
    cases H with
    | cons a b2 k T H =>
      cases H with
      | cons a b3 k T H =>
        cases H with
        | cons a b4 k T H =>
          cases H with
          | cons a b5 k T H =>
            cases H with
            | cons a b6 k T H =>
              cases H with
              | cons a b7 k T H =>
                cases H with
                | cons a b8 k T H =>
                  cases H with
                  | cons a b9 k T H =>
                    cases H with
                    | cons a b10 k T H =>
                      cases H with
                      | cons a b11 k T H =>
                        cases H with
                        | cons a b12 k T H =>
                          cases H with
                          | cons a b13 k T H =>
                            cases H
                            exact ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,rfl,rfl⟩

#print axioms dTwoFloorFixedPath
end
section
/-- Uniformly charge a finite prefix of interior words. Keeping
track of reserve on the surviving prefix avoids inspecting each
rail at every child choice. -/
theorem dTwoFloorDepositSpend (k q : Nat) (A : List Nat) (E : k%2=0)
    (H : dTwoFloorDepositBudget (k+q) A) :
    dTwoFloorDepositBudget q (dTwoFloorDepositSweep k A) := by
  induction A generalizing k q with
  | nil => trivial
  | cons c A ih =>
    obtain ⟨O,C,H⟩ := H
    change (c-k)%2=1 ∧ q+1≤c-k ∧ dTwoFloorDepositBudget (4*q) (dTwoFloorDepositSweep (4*k) A)
    refine ⟨by omega,by omega,ih (4*k) (4*q) (by omega) ?_⟩
    simpa only [Nat.mul_add] using H

theorem dTwoFloorOlderPrefixSpend (k q : Nat) (A : List Nat) (E : k%2=0)
    (H : dTwoFloorDepositBudget (k+q) A) :
    dTwoFloorDepositBudget q (sweepOlderPrefix k A) := by
  have K : ∀ (A : List Nat) (t : Nat), dTwoFloorDepositSweep t A=sweepOlderPrefix t A := by
    intro A
    induction A with
    | nil => intro t; rfl
    | cons h A ih => intro t; simp only [dTwoFloorDepositSweep,sweepOlderPrefix,ih]
  rw [←K]
  exact dTwoFloorDepositSpend k q A E H

/-- If the incoming virtual prefix reserve is q, then taking
child k leaves reserve 4*(q-k) for the next child, and the head
half-width supplies the consumed rail's own bound. -/
theorem dTwoFloorDescentReserveStep (q k c : Nat) (A : List Nat) (K : k≤q)
    (B : dTwoFloorDepositBudget q (c::A)) :
    c%2=1 ∧ q+1≤c ∧ dTwoFloorDepositBudget (4*(q-k)) (sweepOlderPrefix (4*k) A) := by
  obtain ⟨O,C,H⟩ := B
  exact ⟨O,C,dTwoFloorOlderPrefixSpend (4*k) (4*(q-k)) A (by omega) (by
    rw [show 4*k+4*(q-k)=4*q by omega]
    exact H)⟩

#print axioms dTwoFloorDepositSpend
#print axioms dTwoFloorOlderPrefixSpend
#print axioms dTwoFloorDescentReserveStep
end
section
/-- Child 1 advances exactly the reserve needed for one more reverse
short advance. The additive two accounts for the head's two-word
loss on descent followed by the short deposit. -/
theorem dTwoFloorHighReserveStep (b j : Nat) :
    4*((dTwoShortWithResidual b j+2)-1)=dTwoShortWithResidual b (j+1)+2 := by
  rw [dTwoShortWithResidual]
  omega

theorem dTwoFloorHighPrefixStep (b j c : Nat) (A : List Nat)
    (H : dTwoFloorDepositBudget (dTwoShortWithResidual b j+2) (c::A)) :
    c%2=1 ∧ dTwoShortWithResidual b j+1≤c-2 ∧
      dTwoFloorDepositBudget (dTwoShortWithResidual b (j+1)+2) (sweepOlderPrefix 4 A) := by
  have K := dTwoFloorDescentReserveStep (dTwoShortWithResidual b j+2) 1 c A (by omega) H
  rw [dTwoFloorHighReserveStep b j] at K
  exact ⟨K.1,by have B := K.2.1; omega,K.2.2⟩

#print axioms dTwoFloorHighReserveStep
#print axioms dTwoFloorHighPrefixStep
end
section
/-- Bookkeeping for the homogeneous child-1 segment. "p" is the
half-width parameter of the current left head; ps stores the earlier
parameters, most recent first. This does not execute the machine. -/
def dTwoFloorHighData : Nat → Nat → List Nat → List Nat → Nat × List Nat × List Nat
  | 0,p,A,ps => (p,A,ps)
  | j+1,p,c::A,ps => dTwoFloorHighData j ((c-5)/2) (sweepOlderPrefix 4 A) (p::ps)
  | _+1,p,[],ps => (p,[],ps)

theorem dTwoFloorHighBook (b j p : Nat) (A ps : List Nat)
    (b0 : 2≤b) (N : j≤A.length)
    (H : dTwoFloorDepositBudget (dTwoShortWithResidual b ps.length+2) A)
    (D : dTwoShortDepositsWithResidual b p ps) :
    let f := dTwoFloorHighData j p A ps
    f.2.2.length=j+ps.length ∧
      dTwoFloorDepositBudget (dTwoShortWithResidual b (j+ps.length)+2) f.2.1 ∧
      dTwoShortDepositsWithResidual b f.1 f.2.2 := by
  induction j generalizing p A ps with
  | zero => simpa only [dTwoFloorHighData,Nat.zero_add] using
      (show ps.length=ps.length ∧ _ ∧ _ from ⟨rfl,H,D⟩)
  | succ j ih =>
    cases A with
    | nil => simp at N
    | cons c A =>
      obtain ⟨O,C,B⟩ := dTwoFloorHighPrefixStep b ps.length c A H
      have M : ∀ i, b≤dTwoShortWithResidual b i := by
        intro i
        induction i with
        | zero => exact Nat.le_refl _
        | succ i ih => rw [dTwoShortWithResidual]; omega
      have E : 2*((c-5)/2)+3=c-2 := by
        have L := M ps.length
        omega
      have D' : dTwoShortDepositsWithResidual b ((c-5)/2) (p::ps) := ⟨by rwa [E],D⟩
      have N' : j≤(sweepOlderPrefix 4 A).length := by
        have L : ∀ (A : List Nat) (k : Nat), (sweepOlderPrefix k A).length=A.length := by
          intro A
          induction A with
          | nil => intro k; rfl
          | cons h A ih => intro k; simp only [sweepOlderPrefix,List.length_cons,ih]
        rw [L]
        simpa using N
      have HH := ih ((c-5)/2) (sweepOlderPrefix 4 A) (p::ps) N' B D'
      simpa only [dTwoFloorHighData,List.length_cons,Nat.add_assoc,
        show j+1+ps.length=j+(ps.length+1) by omega] using HH

#print axioms dTwoFloorHighBook
end
section
/-- The arithmetic high-corridor book is the same accumulator used
by the actual descent's leaf data. Only the remaining digits are
left for the fixed 13-digit calculation. -/
theorem dTwoFloorHighDataExact (j m p w : Nat) (A R ps ds : List Nat)
    (T : List (TokL × Nat)) (L : A.length=j+m)
    (D : (agedTallDigits A.length w).1=List.replicate j 1++ds) :
    let f := dTwoFloorHighData j p A ps
    f.2.1.length=m ∧ ∃ w' R',
      (agedTallDigits m w').1=ds ∧
      agedLeafData A.length (2*p+2) w A R
          (ps.foldr (fun q U => (.Z,0)::(.W,2*q+4)::U) T) =
        agedLeafData m (2*f.1+2) w' f.2.1 R'
          (f.2.2.foldr (fun q U => (.Z,0)::(.W,2*q+4)::U) T) := by
  induction j generalizing p w A R ps with
  | zero =>
    simp only [Nat.zero_add] at L
    refine ⟨L,w,R,?_,?_⟩
    · simpa only [←L,List.replicate_zero,List.nil_append] using D
    · simp only [dTwoFloorHighData,L]
  | succ j ih =>
    cases A with
    | nil => simp only [List.length_nil] at L; omega
    | cons c A =>
      have LA : A.length=j+m := by simp only [List.length_cons] at L; omega
      let k := agedNextDigit (A.length+1) w
      let d := (4*k)*4^A.length
      have W : k*4^(A.length+1)=d := by dsimp [d]; rw [Nat.pow_succ]; ac_rfl
      have S : k::(agedTallDigits A.length (w-d)).1=1::(List.replicate j 1++ds) := by
        change (agedTallDigits (A.length+1) w).1=_ at D
        rw [agedTallDigits] at D
        change k::(agedTallDigits A.length (w-k*4^(A.length+1))).1=_ at D
        simpa only [W,List.replicate_succ,List.cons_append] using D
      have K : k=1 := (List.cons.inj S).1
      have F := ih ((c-5)/2) (w-d) (sweepOlderPrefix 4 A) (clockSweep (4*d) R)
        (p::ps) (by rwa [leafPrefixLength]) (by
          rw [leafPrefixLength]
          exact (List.cons.inj S).2)
      change
        (dTwoFloorHighData j ((c-5)/2) (sweepOlderPrefix 4 A) (p::ps)).2.1.length=m ∧ _
      obtain ⟨LF,w',R',DF,EF⟩ := F
      refine ⟨LF,w',R',DF,?_⟩
      change agedLeafData A.length (2*((c-5)/2)+3-k) (w-d) (sweepOlderPrefix (4*k) A)
        (clockSweep (4*d) R) (tallChildSuffix (2*p+2)
          (ps.foldr (fun q U => (.Z,0)::(.W,2*q+4)::U) T) k) = _
      rw [K]
      simpa only [List.foldr_cons,tallChildSuffix,Nat.add_sub_cancel,leafPrefixLength,dTwoFloorHighData,
        show 4*1=4 by decide,show 2*p+2+2=2*p+4 by omega,
        show 2*((c-5)/2)+3-1=2*((c-5)/2)+2 by omega] using EF

#print axioms dTwoFloorHighDataExact
end
section
/-- Fixed descent: the debt on the next extracted rail is the
previous debt plus the selected child number, scaled by four. -/
def dTwoFloorExtractDebt : Nat → List Nat → List Nat
  | _, [] => []
  | d, k::ks => d::dTwoFloorExtractDebt (4*(d+k)) ks

/-- After reinsertion by the fixed floor, the thirteen rail charges
combine with their descent debts to one sweep, except for a last
credit of two. Arithmetic certificate for the explicit stencil. -/
theorem dTwoFloorFixedDebitCancellation :
    List.zipWith (·+·) (dTwoFloorExtractDebt 0 laterBuriedFloor)
      [2,8,20,68,268,1072,4284,17128,68512,274048,1096192,4384756,17539022] =
      (List.range 13).map (fun i => 2*4^i-(if i=12 then 2 else 0)) := by decide

def dTwoFloorFinalCredit : List Nat → List Nat
  | [] => []
  | [c] => [c+2]
  | c::d::A => c::dTwoFloorFinalCredit (d::A)

theorem dTwoFloorFinalCreditBudget (g : Nat) (A : List Nat)
    (H : dTwoFloorDepositBudget g A) :
    dTwoFloorDepositBudget g (dTwoFloorFinalCredit A) := by
  induction A generalizing g with
  | nil => trivial
  | cons c A ih =>
    cases A with
    | nil =>
      obtain ⟨O,C,_⟩ := H
      exact ⟨by omega,by omega,trivial⟩
    | cons h A =>
      obtain ⟨O,C,H⟩ := H
      exact ⟨O,C,ih (4*g) H⟩

theorem dTwoFloorFixedOutputBudget (g : Nat) (A : List Nat)
    (H : dTwoFloorDepositBudget (g+2) A) :
    dTwoFloorDepositBudget g (dTwoFloorFinalCredit (dTwoFloorDepositSweep 2 A)) := by
  apply dTwoFloorFinalCreditBudget
  apply dTwoFloorDepositSpend 2 g A (by decide)
  rwa [Nat.add_comm]

#print axioms dTwoFloorFixedDebitCancellation
#print axioms dTwoFloorFixedOutputBudget
end
section
/-- Left projection of a prescribed digit path, retaining the
actual half-widths selected from the right prefix. -/
def dTwoFloorDigitLeft : List Nat → Nat → List Nat → List (TokL × Nat) →
    Nat × List (TokL × Nat)
  | k::ks,a,c::A,T => dTwoFloorDigitLeft ks (2*((c-5)/2)+3-k)
      (sweepOlderPrefix (4*k) A) (tallChildSuffix a T k)
  | _,a,_,T => (a,T)

theorem dTwoFloorDigitLeftIsLeaf (m a w : Nat) (A R : List Nat)
    (T : List (TokL × Nat)) :
    let f := agedLeafData m a w A R T
    (f.1,f.2.2)=dTwoFloorDigitLeft (agedTallDigits m w).1 a A T := by
  induction m generalizing a w A R T with
  | zero => rfl
  | succ m ih =>
    cases A with
    | nil =>
      change (a,T)=dTwoFloorDigitLeft (agedTallDigits (m+1) w).1 a [] T
      rw [agedTallDigits]
      rfl
    | cons c A =>
      let k := agedNextDigit (m+1) w
      let d := (4*k)*4^m
      have W : k*4^(m+1)=d := by dsimp [d]; rw [Nat.pow_succ]; ac_rfl
      have E : (agedTallDigits (m+1) w).1=k::(agedTallDigits m (w-d)).1 := by
        rw [agedTallDigits,←W]
        rfl
      rw [E]
      exact ih (2*((c-5)/2)+3-k) (w-d) (sweepOlderPrefix (4*k) A)
        (clockSweep (4*d) R) (tallChildSuffix a T k)

#print axioms dTwoFloorDigitLeftIsLeaf
end
section
/-- Evaluate the fixed digits on a source whose 13 rails include
their precise entry debits. The left stencil retains their genuine
half-widths, rather than making an independent existential choice. -/
theorem dTwoFloorFixedDigitLeftExact (y b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (U : List (TokL × Nat)) :
    dTwoFloorDigitLeft laterBuriedFloor (2*y+2) [2*b1+5,2*b2+5,2*b3+17,2*b4+65,2*b5+249,2*b6+981,2*b7+3913,2*b8+15645,2*b9+62565,2*b10+250245,2*b11+1000965,2*b12+4003857,2*b13+16015413] U =
      (2*b13+1, (.O,1)::(.W,0)::(.Z,0)::(.W,2*b12+3)::(.O,1)::(.W,2*b11+2)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b10+3)::(.O,1)::(.W,2*b9+5)::(.O,1)::(.W,2*b8+5)::(.O,1)::(.W,2*b7+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b6+2)::(.Z,0)::(.W,2*b5+5)::(.O,1)::(.W,2*b4+4)::(.Z,0)::(.W,2*b3+2)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b2+0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b1+3)::(.O,1)::(.W,2*y+4)::U) := by
  simp only [laterBuriedFloor,dTwoFloorDigitLeft,sweepOlderPrefix,tallChildSuffix,
    Nat.reduceMul,Nat.reduceAdd,Nat.sub_sub,Nat.add_sub_cancel,
    Nat.add_assoc,show ∀ x : Nat, 2*x/2=x by omega,
    show ∀ x : Nat, 2*x+3-3=2*x by omega,
    show ∀ x : Nat, 2*x+3-2=2*x+1 by omega,
    show ∀ x : Nat, 2*x+3-1=2*x+2 by omega,Nat.sub_zero,Nat.add_zero]

#print axioms dTwoFloorFixedDigitLeftExact
end
section
/-- The remaining thirteen descent rails need only reserve g+2.
This one condition supplies the smaller floor widths and pays all
thirteen reinserted rails for the downstream reserve g. -/
theorem dTwoFloorThirteenRailsSuffice (g b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (H : dTwoFloorDepositBudget (g+2) [2*b1+5,2*b2+5,2*b3+17,2*b4+65,2*b5+249,2*b6+981,2*b7+3913,2*b8+15645,2*b9+62565,2*b10+250245,2*b11+1000965,2*b12+4003857,2*b13+16015413]) :
    ∃ (w5 w9 w11 w15 w17 w19 w21 w25 w27 w29 w31 w35 w39 : Nat),
      2*b13+3=2*w5+17539021 ∧
      2*b12+3=2*w9+4384755 ∧
      2*b11+2=2*w11+1096190 ∧
      2*b10+3=2*w15+274047 ∧
      2*b9+5=2*w17+68513 ∧
      2*b8+5=2*w19+17129 ∧
      2*b7+3=2*w21+4283 ∧
      2*b6+2=2*w25+1070 ∧
      2*b5+5=2*w27+269 ∧
      2*b4+4=2*w29+68 ∧
      2*b3+2=2*w31+18 ∧
      2*b2+0=2*w35+4 ∧
      2*b1+3=2*w39+3 ∧
      dTwoFloorDepositBudget g [2*w39+3,2*w35+1,2*w31+1,2*w29+1,2*w27+1,2*w25+1,2*w21+1,2*w19+1,2*w17+1,2*w15+1,2*w11+1,2*w9+1,2*w5+1] := by
  simp only [dTwoFloorDepositBudget,and_true] at H ⊢
  obtain ⟨O1,C1,O2,C2,O3,C3,O4,C4,O5,C5,O6,C6,O7,C7,O8,C8,O9,C9,O10,C10,O11,C11,O12,C12,O13,C13⟩ := H
  refine ⟨(b13-8769509),(b12-2192376),(b11-548094),(b10-137022),(b9-34254),(b8-8562),(b7-2140),(b6-534),(b5-132),(b4-32),(b3-8),(b2-2),(b1-0),?_⟩
  repeat' apply And.intro <;> omega

#print axioms dTwoFloorThirteenRailsSuffice
end
section
/-- A sufficient reserve on a 13-word packet is enough to express
all its widths in the precompensated half-width coordinates. -/
theorem dTwoFloorThirteenRailsCoordinates (g : Nat) (A : List Nat)
    (L : A.length=13) (G : 3≤g) (H : dTwoFloorDepositBudget (g+2) A) :
    ∃ (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat),
      A=[2*b1+5,2*b2+5,2*b3+17,2*b4+65,2*b5+249,2*b6+981,2*b7+3913,2*b8+15645,2*b9+62565,2*b10+250245,2*b11+1000965,2*b12+4003857,2*b13+16015413] := by
  cases A with
  | nil => simp at L
  | cons c1 A =>
    cases A with
    | nil => simp at L
    | cons c2 A =>
      cases A with
      | nil => simp at L
      | cons c3 A =>
        cases A with
        | nil => simp at L
        | cons c4 A =>
          cases A with
          | nil => simp at L
          | cons c5 A =>
            cases A with
            | nil => simp at L
            | cons c6 A =>
              cases A with
              | nil => simp at L
              | cons c7 A =>
                cases A with
                | nil => simp at L
                | cons c8 A =>
                  cases A with
                  | nil => simp at L
                  | cons c9 A =>
                    cases A with
                    | nil => simp at L
                    | cons c10 A =>
                      cases A with
                      | nil => simp at L
                      | cons c11 A =>
                        cases A with
                        | nil => simp at L
                        | cons c12 A =>
                          cases A with
                          | nil => simp at L
                          | cons c13 A =>
                            cases A with
                            | nil =>
                              simp only [dTwoFloorDepositBudget,and_true] at H
                              obtain ⟨O1,C1,O2,C2,O3,C3,O4,C4,O5,C5,O6,C6,O7,C7,O8,C8,O9,C9,O10,C10,O11,C11,O12,C12,O13,C13⟩ := H
                              refine ⟨(c1-5)/2,(c2-5)/2,(c3-17)/2,(c4-65)/2,(c5-249)/2,(c6-981)/2,(c7-3913)/2,(c8-15645)/2,(c9-62565)/2,(c10-250245)/2,(c11-1000965)/2,(c12-4003857)/2,(c13-16015413)/2,?_⟩
                              rw [show 2*((c1-5)/2)+5=c1 by omega,show 2*((c2-5)/2)+5=c2 by omega,show 2*((c3-17)/2)+17=c3 by omega,show 2*((c4-65)/2)+65=c4 by omega,show 2*((c5-249)/2)+249=c5 by omega,show 2*((c6-981)/2)+981=c6 by omega,show 2*((c7-3913)/2)+3913=c7 by omega,show 2*((c8-15645)/2)+15645=c8 by omega,show 2*((c9-62565)/2)+62565=c9 by omega,show 2*((c10-250245)/2)+250245=c10 by omega,show 2*((c11-1000965)/2)+1000965=c11 by omega,show 2*((c12-4003857)/2)+4003857=c12 by omega,show 2*((c13-16015413)/2)+16015413=c13 by omega]
                            | cons c A => simp at L

#print axioms dTwoFloorThirteenRailsCoordinates
end
section
theorem dTwoFloorDepositAppend (q : Nat) (A B : List Nat) :
    dTwoFloorDepositBudget q (A++B) ↔
      dTwoFloorDepositBudget q A ∧ dTwoFloorDepositBudget (q*4^A.length) B := by
  induction A generalizing q with
  | nil => simp [dTwoFloorDepositBudget]
  | cons c A ih =>
    simp only [List.cons_append,dTwoFloorDepositBudget,List.length_cons]
    rw [ih,show q*4^(A.length+1)=(4*q)*4^A.length by rw [Nat.pow_succ]; ac_rfl]
    exact ⟨fun ⟨a,b,c,d⟩ => ⟨⟨a,b,c⟩,d⟩,fun ⟨⟨a,b,c⟩,d⟩ => ⟨a,b,c,d⟩⟩

#print axioms dTwoFloorDepositAppend
end
section
private theorem dTwoFloorVirtualReserveLinear (p u w : Nat)
    (P : 67108864≤p)
    (E : 3*(w+1)+76250530=4*p) (F : 3*u+134217728=32*p) :
    4*(w-1)+(70156090+u)+76250534 = 16*p := by
  omega

/-- The existing virtual core includes the whole downstream right
reserve. Its slack over the combined bill is exactly 76,250,534. -/
theorem dTwoFloorVirtualReserveSlack (j w : Nat)
    (E : 3*(w+1)+76250530=4^(j+14)) :
    4*(w-1)+(70156090+dTwoShortWithResidual 10 j*4^13)+76250534 =
      16*4^(j+13) := by
  have P : ∀ i, 3*dTwoShortWithResidual 10 i+2=32*4^i := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => rw [dTwoShortWithResidual,Nat.pow_succ]; omega
  have P13 : (4:Nat)^13=67108864 := by decide +kernel
  have P14 : (4:Nat)^14=268435456 := by decide +kernel
  have E' : 3*(w+1)+76250530=4*(4^j*67108864) := by
    rw [E,Nat.pow_add,P14,show (268435456 : Nat)=4*67108864 by decide +kernel]
    ac_rfl
  have F' := congrArg (fun z : Nat => z*67108864) (P j)
  change (3*dTwoShortWithResidual 10 j+2)*67108864=(32*4^j)*67108864 at F'
  rw [Nat.add_mul] at F'
  rw [show (4:Nat)^(j+13)=4^j*67108864 by rw [Nat.pow_add,P13],P13]
  exact dTwoFloorVirtualReserveLinear (4^j*67108864) (dTwoShortWithResidual 10 j*67108864) w
    (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right 67108864 (Nat.pow_pos (by decide : 0<4) (n:=j))) E'
    (by simpa only [Nat.mul_assoc,show (2:Nat)*67108864=134217728 by decide +kernel] using F')

theorem dTwoFloorVirtualRightReserve (j w : Nat) (A R : List Nat)
    (L : A.length=j+13) (N : R≠[])
    (E : 3*(w+1)+76250530=4^(j+14))
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R)) :
    ClockBudget (4*(w-1)+(70156090+dTwoShortWithResidual 10 j*4^13)) R := by
  have Q : (4*4^A.length+1)::R≠[] := by simp
  have C := ((dTwoFloorBudgetPrefix 4 A _ Q).1 V).2
  have K : ClockBudget (16*4^(j+13)) R := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h U =>
      have F := C.2.2
      simpa only [L,show 4*(4*4^(j+13))=16*4^(j+13) by omega] using F
  have S := dTwoFloorVirtualReserveSlack j w E
  exact clockBudgetMono (by omega) _ K

#print axioms dTwoFloorVirtualReserveSlack
#print axioms dTwoFloorVirtualRightReserve
end
section
/-- From the late buried-depletion cut through W2, the fixed floor,
the full short chain, and the W1 terminal recovery. The input
guarantees a virtual core box and one 12-unit reserve on the older
prefix; no separate right-tail or intermediate guard is assumed. This does not claim that all blank runs reach such cuts. -/
theorem bH452LaterBuriedCutThroughTerminal {n : Nat} (j p w : Nat) (A R : List Nat)
    (L : A.length=j+13) (LR : 3≤R.length)
    (E : 3*(w+1)+76250530=4^(j+14))
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (BA : dTwoFloorDepositBudget 12 A)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*p+4)::[(.Z,0),(.W,0)],oddRelayFeed (A++w::R)⟩) :
    ∃ (t z c : Nat) (S : List Nat), n≤t ∧
      MacroAt t ⟨.mBR,[(.O,1),(.W,2*z+1),(.Z,0),(.W,0),(.Z,0),(.O,0)],
                 (.W,c+1)::corePack S⟩ := by
  let T : List (TokL × Nat) := [(.Z,0),(.W,0)]
  let g := dTwoShortWithResidual 10 j
  let f := dTwoFloorHighData j p A []
  have OW : w%2=1 := by
    have H := (dTwoLaterBuriedLeafResidue (j+12) w E).2
    omega
  have WC : w=(4^(j+14)-76250530)/3-1 := by omega
  have DG : agedTallDigits A.length w = (List.replicate j 1++laterBuriedFloor,1) := by
    rw [L,WC]
    exact dTwoLaterBuriedRepeatedDigit j
  have NF : R≠[] := by intro Z; simp [Z] at LR
  have BR := dTwoFloorVirtualRightReserve j w A R L NF E V
  have HC := dTwoFloorHighBook 10 j p A [] (by decide) (by omega) BA (by trivial)
  change f.2.2.length=j+0 ∧ dTwoFloorDepositBudget (dTwoShortWithResidual 10 (j+0)+2) f.2.1 ∧
    dTwoShortDepositsWithResidual 10 f.1 f.2.2 at HC
  simp only [Nat.add_zero] at HC
  obtain ⟨JP,HB,HD⟩ := HC
  have GG : 3≤g := by
    have H : ∀ i, 10≤dTwoShortWithResidual 10 i := by
      intro i
      induction i with
      | zero => decide
      | succ i ih => rw [dTwoShortWithResidual]; omega
    exact Nat.le_trans (by decide) (H j)
  obtain ⟨LF,w',R',DF,EF⟩ := dTwoFloorHighDataExact j 13 p w A R [] laterBuriedFloor T L (by rw [DG])
  change f.2.1.length=13 at LF
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,FF⟩ :=
    dTwoFloorThirteenRailsCoordinates g f.2.1 LF GG HB
  obtain ⟨w5,w9,w11,w15,w17,w19,w21,w25,w27,w29,w31,w35,w39,
    E5,E9,E11,E15,E17,E19,E21,E25,E27,E29,E31,E35,E39,FBudget⟩ :=
      dTwoFloorThirteenRailsSuffice g b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 (FF ▸ HB)
  let U := f.2.2.foldr (fun q U => (.Z,0)::(.W,2*q+4)::U) T
  have FL := dTwoFloorFixedDigitLeftExact f.1 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 U
  have LF' := dTwoFloorDigitLeftIsLeaf 13 (2*f.1+2) w' f.2.1 R' U
  rw [DF,FF,FL] at LF'
  obtain ⟨z,S,Vleaf,Ls,Ns,Bs,Pz,Qz,Path,Data,At⟩ :=
    bTallAgedDescent (2*p+2) w A R T NF OW V (by simpa only [T,Nat.add_assoc] using H)
  have ST := (dTwoAgedLeafTailSweep A (2*p+2) w R T OW).1
  rw [Data,DG] at ST
  change agedLeafData A.length (2*p+2) w A R T =
     agedLeafData 13 (2*f.1+2) w' f.2.1 R' U at EF
  rw [←FF,←EF,Data] at LF'
  have EZ := congrArg Prod.fst LF'
  have EV := congrArg Prod.snd LF'
  simp only at EZ EV
  rw [EZ,EV,DG] at At
  cases S with
  | nil => simp at Ls; omega
  | cons s S =>
    cases S with
    | nil => simp at Ls; omega
    | cons h S =>
      have NS : S≠[] := by intro Z; simp [Z] at Ls; omega
      obtain ⟨x,y,SX,SY,Last,TR⟩ := dTwoFloorSharpRails w s h g R S NS ST.symm BR
      have P1 : 2*((s-3)/2)+3=s := by omega
      have P2 : 2*(h/2)+1=h := by omega
      have K := bTallTwoWordReentry (2*b13+1) ((s-3)/2) (h/2) _ (corePack S)
        (by simpa only [P1,P2,oddRelayFeed,corePack] using At)
      rw [P1,P2] at K
      have PF : dTwoFloorDepositBudget g
          [2*w39+3,2*w35+1,2*w31+1,2*w29+1,2*w27+1,2*w25+1,2*w21+1,
           2*w19+1,2*w17+1,2*w15+1,2*w11+1,2*w9+1,2*w5+1,2*x+1,2*y+1] := by
        exact (dTwoFloorDepositAppend g _ _).2 ⟨FBudget,Last⟩
      have BR' : ClockBudget (1122497440+dTwoShortWithResidual 10 f.2.2.length*4^15) S :=
        by simpa only [JP,g] using TR
      have PK := bBuriedFloorSharpThroughTerminal x w5 w9 w11 w15 w17 w19 w21 w25 w27 w29 w31 w35 w39 f.1 y
        f.2.2 S NS BR' (by simpa only [JP,g] using PF) HD (by
          simpa only [P1,P2,oddRelayFeed,corePack,leafClockSweepZero,List.cons_append,List.nil_append,U,T,SX,SY,
            E5,E9,E11,E15,E17,E19,E21,E25,E27,E29,E31,E35,E39,Nat.add_assoc] using K)
      obtain ⟨c,X,_,Final⟩ := PK
      exact ⟨_,_,c,X,by omega,Final⟩

#print axioms bH452LaterBuriedCutThroughTerminal
end
