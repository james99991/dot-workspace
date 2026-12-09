import H452TallMixedWinner
import H452TallMixedExamples

namespace BB6.H452

/-- Read the winning score in base four, from its common denominator down,
stopping at the winning rail rather than appending digits for later rails. -/
def h452WinningDigits : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, e, score =>
    score / 4^(e-1) :: h452WinningDigits k (e-1) (score % 4^(e-1))

/-- Each paid child has the largest digit that its actual configuration can take. -/
def h452TallGreedySteps : List Nat → TallCutEntry → TallCutEntry → Prop
  | [], p, q => p=q
  | d::ds, p, q => ∃ r, p.nextAnyDigit d=some r ∧
      (∀ j, d<j → j<4 → p.nextAnyDigit j=none) ∧ h452TallGreedySteps ds r q

private theorem disassembleLeast (w : Nat) (rs : List Nat) (i score : Nat)
    (H : h452LeastScore (w::rs)=some (i+1,score)) :
    h452LeastScore rs=some (i,score) ∧ score<w := by
  cases E : h452LeastScore rs with
  | none => simp [h452LeastScore,E] at H
  | some p =>
    rcases p with ⟨j,s⟩
    by_cases J : w≤s
    · simp [h452LeastScore,E,J] at H
    · simp [h452LeastScore,E,J] at H
      obtain ⟨rfl,rfl⟩ := H
      exact ⟨rfl,by omega⟩

private theorem floorDigit (score e : Nat) (B : score<4^e*4) :
    score/4^e<4 := by
  exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2
    (by simpa [Nat.mul_comm] using B)

/-- A sub-unit weighted minimum determines the whole greedy path.
The checker reaches the earliest winning rail and its head is W2 or W4;
this is a literal live configuration, not a halting verdict. -/
theorem h452TallFirstUnpaidFullPath (p : TallCutEntry) (k score : Nat)
    (O : ClockBudget 0 (p.head::p.rails))
    (W : h452LeastScore (h452RailScores (p.head::p.rails))=some (k,score))
    (F : score<4^((p.head::p.rails).length-2)) :
    ∃ q, h452TallRunMixed (h452WinningDigits k ((p.head::p.rails).length-2) score) p =
        some q ∧ (q.head=1 ∨ q.head=3) ∧ ClockBudget 0 q.rails ∧
      h452TallGreedySteps (h452WinningDigits k ((p.head::p.rails).length-2) score) p q := by
  induction k generalizing p score with
  | zero =>
    cases E : p.rails with
    | nil => simp [E,h452RailScores,h452LeastScore] at W
    | cons h R =>
      have IW := (h452LeastScoreSound _ _ _ W).1
      simp [E,h452RailScores] at IW
      simp [E] at F
      have P : 0 < (4:Nat)^R.length := Nat.pow_pos (by decide)
      have I : h452RailCapacity p.head < 1 := by
        apply Nat.lt_of_mul_lt_mul_right (a := 4^R.length)
        simpa [IW] using F
      have Head : p.head%2=1 := by rw [E] at O; exact O.1
      have Tail : ClockBudget 0 p.rails := by rw [E] at O ⊢; exact O.2.2
      refine ⟨p,rfl,?_,Tail,rfl⟩
      unfold h452RailCapacity at I
      omega
  | succ k ih =>
    cases E : p.rails with
    | nil => simp [E,h452RailScores,h452LeastScore] at W
    | cons h T =>
      cases T with
      | nil => simp [E,h452RailScores,h452LeastScore] at W
      | cons g R =>
        have Ws : h452LeastScore
            (h452RailCapacity p.head*4^(g::R).length :: h452RailScores p.rails) =
              some (k+1,score) := by simpa [E,h452RailScores] using W
        obtain ⟨TailMin,HeadScore⟩ := disassembleLeast _ _ _ _ Ws
        have F' : score<4^R.length*4 := by
          simpa [E,List.length_cons,Nat.pow_succ,
            show R.length+1+1+1-2=R.length+1 by omega] using F
        let d := score/4^R.length
        have D : d<4 := floorDigit score R.length F'
        have HP : 1≤h452RailCapacity p.head := by
          by_cases N : 1≤h452RailCapacity p.head
          · exact N
          ·
            have Z : h452RailCapacity p.head=0 := by omega
            simp [Z] at HeadScore
        have Head : p.head%2=1 := by rw [E] at O; exact O.1
        have L : 5≤p.head := by unfold h452RailCapacity at HP; omega
        have Tail : ClockBudget 0 p.rails := by rw [E] at O ⊢; exact O.2.2
        have Odd := ((h452TallWeightedBudget p.rails 0 (by simp [E])).mp Tail).1
        have Scale : p.rails.length-2=R.length := by simp [E]
        have Paid : ∀ s∈h452RailScores p.rails,d*4^R.length≤s := by
          intro s S
          exact Nat.le_trans (Nat.div_mul_le_self score _)
            ((h452LeastScoreSound _ _ _ TailMin).2.1 s S)
        have Budget : ClockBudget (4*d) p.rails :=
          (h452TallWeightedBudget p.rails d (by simp [E])).mpr
            ⟨Odd,by simpa [Scale] using Paid⟩
        obtain ⟨r,Hr⟩ := (h452TallMixedDigitExists p d D Tail).mpr ⟨⟨L,Head⟩,Budget⟩
        have Right := h452TallMixedDigitRight p r d Hr
        have Len : (r.head::r.rails).length-2=R.length := by
          rw [Right,clockSweep_length,Scale]
        have Good : ClockBudget 0 (r.head::r.rails) := by
          rw [Right]
          exact clockBudgetSweep (4*d) 0 _ (by omega) (by simpa using Budget)
        have Min : h452LeastScore (h452RailScores (r.head::r.rails)) =
            some (k,score % 4^R.length) := by
          rw [h452TallMixedDigitScores p r d D Tail Hr,Scale,h452LeastScoreTranslate _ _ Paid,TailMin]
          simp [d,Nat.mod_eq_sub_mul_div,Nat.mul_comm]
        obtain ⟨q,Hq,Hthin,Htail,Hgreedy⟩ := ih r _ Good Min
          (by rw [Len]; exact Nat.mod_lt _ (Nat.pow_pos (by decide)))
        have Len' : (p.head::h::g::R).length-2-1=R.length := by simp
        have Optimal : ∀ j, d<j → j<4 → p.nextAnyDigit j=none := by
          intro j J J4
          cases C : p.nextAnyDigit j with
          | none => rfl
          | some v =>
            have V := ((h452TallMixedDigitExists p j J4 Tail).mp ⟨v,C⟩).2
            have G := ((h452TallWeightedBudget p.rails j (by simp [E])).mp V).2
            have S : score ∈ h452RailScores p.rails :=
              List.mem_of_getElem? (h452LeastScoreSound _ _ _ TailMin).1
            have Bound := G score S
            rw [Scale] at Bound
            have Q := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<4))).mpr Bound
            exact False.elim (Nat.not_le_of_lt J Q)
        refine ⟨q,?_,Hthin,Htail,?_⟩
        · rw [Len] at Hq
          rw [h452WinningDigits,Len']
          change h452TallRunMixed (d::h452WinningDigits k R.length (score % 4^R.length)) p = some q
          simpa only [h452TallRunMixed,Hr,Option.bind_some] using Hq
        · rw [Len] at Hgreedy
          rw [h452WinningDigits,Len']
          exact ⟨r,Hr,Optimal,Hgreedy⟩

/-- Starting at a real tall-cut configuration, the selected unpaid rail
still executes a literal seven-macro connector. Both thin heads use the
same rule, and the next right width and entire remaining suffix are kept. -/
theorem h452TallFirstUnpaidPastSeven (p : TallCutEntry) (k score : Nat)
    (O : ClockBudget 0 (p.head::p.rails))
    (W : h452LeastScore (h452RailScores (p.head::p.rails))=some (k,score))
    (F : score<4^((p.head::p.rails).length-2))
    (H : MacroAt p.time p.config) :
    ∃ q c R, h452TallRunMixed (h452WinningDigits k ((p.head::p.rails).length-2) score) p =
        some q ∧ (q.head=1 ∨ q.head=3) ∧ q.rails=c::R ∧
      MacroAt (q.time+7) ⟨.mBR,(.O,2)::(.W,q.head)::(.O,1)::(.W,q.a+2)::q.suffix,
        (.O,0)::(.Z,0)::(.O,0)::(.W,c)::corePack R⟩ := by
  obtain ⟨q,E,Thin,Tail,_⟩ := h452TallFirstUnpaidFullPath p k score O W F
  have K := h452TallRunMixed_sound _ _ _ E H
  cases S : q.rails with
  | nil => rw [S] at Tail; cases Tail
  | cons c R =>
    have Odd : 2*((q.head-1)/2)+1=q.head := by rcases Thin with T|T <;> omega
    refine ⟨q,c,R,E,Thin,S,?_⟩
    have U : MacroAt q.time
        ⟨.mBR,(.O,2)::(.W,q.a+2)::q.suffix,
          (.O,0)::(.Z,0)::(.O,0)::(.W,2*((q.head-1)/2)+1)::(.O,1)::(.W,c)::corePack R⟩ := by
      simpa only [Odd,S,TallCutEntry.config,corePack] using K
    simpa only [Odd] using h452TallOddRailSeven (q.a+2) ((q.head-1)/2) c q.suffix (corePack R) U

#print axioms h452TallFirstUnpaidFullPath
#print axioms h452TallFirstUnpaidPastSeven
end BB6.H452
