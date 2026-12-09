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

/-- The complementary branch: if every score pays a whole unit,
all fourth children are affordable up to the final receiving rail. -/
theorem h452TallFullyPaidFullPath (p : TallCutEntry)
    (O : ClockBudget 0 (p.head::p.rails))
    (W : ∀ s∈h452RailScores (p.head::p.rails),4^((p.head::p.rails).length-2)≤s) :
    ∃ q, h452TallRunMixed (List.replicate p.rails.length 3) p=some q ∧
      q.rails=[] ∧ q.head%2=1 := by
  generalize E : p.rails.length = k
  induction k generalizing p with
  | zero =>
    have R : p.rails=[] := List.length_eq_zero_iff.mp E
    rw [R] at O
    exact ⟨p,rfl,R,O⟩
  | succ k ih =>
    cases R : p.rails with
    | nil => simp [R] at E
    | cons h T =>
      have Head : p.head%2=1 := by rw [R] at O; exact O.1
      have Tail : ClockBudget 0 p.rails := by rw [R] at O ⊢; exact O.2.2
      have Mem : h452RailCapacity p.head*4^T.length ∈ h452RailScores (p.head::p.rails) := by
        simp [R,h452RailScores]
      have Cap := W _ Mem
      have HeadScale : (p.head::p.rails).length-2=T.length := by simp [R]
      have Pos : 0 < (4:Nat)^T.length := Nat.pow_pos (by decide)
      rw [HeadScale] at Cap
      have P : 1≤h452RailCapacity p.head := Nat.le_of_mul_le_mul_right (by simpa only [Nat.one_mul] using Cap) Pos
      have L : 5≤p.head := by unfold h452RailCapacity at P; omega
      have K : ∀ s∈h452RailScores p.rails,4^T.length≤s := by
        intro s X
        have Y : s∈h452RailScores (p.head::p.rails) := by
          simp [R,h452RailScores] at X ⊢
          exact Or.inr X
        rw [←HeadScale]
        exact W _ Y
      have Floor : ∀ s∈h452RailScores p.rails,
          4*4^(p.rails.length-2)≤s := by
        intro s X
        cases T with
        | nil => simp [R,h452RailScores] at X
        | cons g S =>
          have Eq : p.rails.length-2=S.length := by simp [R]
          rw [Eq,Nat.mul_comm 4,←Nat.pow_succ]
          exact K _ X
      have Odd := ((h452TallWeightedBudget p.rails 0 (by simp [R])).mp Tail).1
      have Budget : ClockBudget (4*3) p.rails :=
        (h452TallWeightedBudget p.rails 3 (by simp [R])).mpr
          ⟨Odd,fun s X => by have I := Floor s X; omega⟩
      obtain ⟨r,Hr⟩ := (h452TallMixedDigitExists p 3 (by decide) Tail).mpr
        ⟨⟨L,Head⟩,Budget⟩
      have Right := h452TallMixedDigitRight p r 3 Hr
      have Len : r.rails.length=k := by
        have X := congrArg List.length Right
        simp only [clockSweep_length,List.length_cons,E] at X
        omega
      have Exponent : (r.head::r.rails).length-2=p.rails.length-2 := by
        rw [Right,clockSweep_length]
      have Good : ClockBudget 0 (r.head::r.rails) := by
        rw [Right]
        exact clockBudgetSweep 12 0 _ (by decide) (by simpa using Budget)
      have V : ∀ s∈h452RailScores (r.head::r.rails),4^((r.head::r.rails).length-2)≤s := by
        intro s X
        rw [h452TallMixedDigitScores p r 3 (by decide) Tail Hr,List.mem_map] at X
        obtain ⟨old,Old,rfl⟩ := X
        have B := Floor _ Old
        rw [Exponent]
        omega
      obtain ⟨q,Hq,S,Parity⟩ := ih r Good V Len
      refine ⟨q,?_,S,Parity⟩
      simpa only [List.replicate_succ,h452TallRunMixed,Hr,Option.bind_some] using Hq

/-- A one-pass weighted selection produces the path and labels whether it
empties the right rail list or hits a nonfinal unpaid rail. -/
def h452TallChoosePath (p : TallCutEntry) : Bool × List Nat :=
  let e := (p.head::p.rails).length-2
  match h452LeastScore (h452RailScores (p.head::p.rails)) with
  | none => (true,List.replicate p.rails.length 3)
  | some (k,s) => if s<4^e then (false,h452WinningDigits k e s)
                  else (true,List.replicate p.rails.length 3)

/-- Every odd nonempty tall-cut input is covered. A full plan reaches the
final receiving rail; an unpaid plan stops at a live W2 or W4 head. -/
theorem h452TallChoosePathExact (p : TallCutEntry)
    (O : ClockBudget 0 (p.head::p.rails)) :
    let plan := h452TallChoosePath p
    ∃ q, h452TallRunMixed plan.2 p=some q ∧
      (if plan.1 then q.rails=[] ∧ q.head%2=1 else
        (q.head=1 ∨ q.head=3) ∧ ClockBudget 0 q.rails ∧
          h452TallGreedySteps plan.2 p q) := by
  dsimp only
  unfold h452TallChoosePath
  cases W : h452LeastScore (h452RailScores (p.head::p.rails)) with
  | none =>
    have N := (h452LeastScoreExists _).mp W
    simpa using h452TallFullyPaidFullPath p O (by simp [N])
  | some x =>
    rcases x with ⟨k,s⟩
    by_cases F : s<4^((p.head::p.rails).length-2)
    · simpa only [F,ite_true,Bool.false_eq_true,ite_false] using
        h452TallFirstUnpaidFullPath p k s O W F
    · have Min := (h452LeastScoreSound _ _ _ W).2.1
      have Paid : ∀ x∈h452RailScores (p.head::p.rails),4^((p.head::p.rails).length-2)≤x :=
        fun x H => Nat.le_trans (Nat.le_of_not_gt F) (Min _ H)
      simpa only [F,ite_false,ite_true] using h452TallFullyPaidFullPath p O Paid

theorem h452TallChoosePathMachine (p : TallCutEntry)
    (O : ClockBudget 0 (p.head::p.rails))
    (H : MacroAt p.time p.config) :
    ∃ q, h452TallRunMixed (h452TallChoosePath p).2 p=some q ∧ MacroAt q.time q.config := by
  obtain ⟨q,E,_⟩ := h452TallChoosePathExact p O
  exact ⟨q,E,h452TallRunMixed_sound _ _ _ E H⟩

/-- The two successive literal bridges and the first recovered tall core,
for either unpaid thin width. The new head must be tall enough, and the
next right stack must pay the core; both are explicit guards. -/
theorem h452TallThinToRecoveredCore {n thin a w c : Nat} (R : List Nat)
    (T : List (TokL × Nat))
    (Thin : thin=1 ∨ thin=3) (Head : 3≤w ∧ w%2=1)
    (Budget : ClockBudget 4 (c::R))
    (H : MacroAt n
       ⟨.mBR,(.O,2)::(.W,a)::T,
        (.O,0)::(.Z,0)::(.O,0)::(.W,thin)::(.O,1)::(.W,w)::(.O,1)::(.W,c)::corePack R⟩) :
    ∃ d S, clockSweep 4 (c::R)=d::S ∧
      MacroAt (n+14+coreCount R.length)
        ⟨.mBR,(.O,1)::(.W,w-1)::(.O,1)::(.W,thin)::(.O,1)::(.W,a)::T,
          (.W,d+1)::corePack S⟩ := by
  have ThinOdd : 2*((thin-1)/2)+1=thin := by rcases Thin with E|E <;> omega
  have wOdd : 2*((w-1)/2)+1=w := by omega
  have K := h452TallOddRailSeven a ((thin-1)/2) w T ((.O,1)::(.W,c)::corePack R)
    (by simpa only [ThinOdd] using H)
  rw [ThinOdd] at K
  have J := h452TallOddRailSeven thin ((w-1)/2) c ((.O,1)::(.W,a)::T) (corePack R)
    (by simpa only [wOdd] using K)
  rw [wOdd] at J
  obtain ⟨d,S,ED,P⟩ := corePlanOfBudget c R Budget
  have E : w-2+2=w := by omega
  have F : w-2+1=w-1 := by omega
  rw [←E] at J
  have H0 : MacroAt (n+7+7)
      ⟨.mBR,(.O,2)::(.W,w-2+2)::(.O,1)::(.W,thin)::(.O,1)::(.W,a)::T,
        (.O,0)::(.Z,0)::(.O,0)::(.W,c)::corePack R⟩ := J
  obtain ⟨G,_,_⟩ := P.runWithNoEThree (w-2) _ _ H0
  have Time : n+7+7+coreCount R.length=n+14+coreCount R.length := by omega
  exact ⟨d,S,ED,by simpa only [F,Time] using G⟩

/-- A stronger eight-unit guard closes both first recovery cores with one
exact budget and adds the actual seven-step turn between them. -/
theorem h452TallThinToSecondRecoveredCore {n thin a w c : Nat} (R : List Nat)
    (T : List (TokL × Nat))
    (Thin : thin=1 ∨ thin=3) (Head : 3≤w ∧ w%2=1)
    (Budget : ClockBudget 8 (c::R))
    (H : MacroAt n
       ⟨.mBR,(.O,2)::(.W,a)::T,
        (.O,0)::(.Z,0)::(.O,0)::(.W,thin)::(.O,1)::(.W,w)::(.O,1)::(.W,c)::corePack R⟩) :
    ∃ d S, clockSweep 8 (c::R)=d::S ∧
      MacroAt (n+21+2*coreCount R.length)
        ⟨.mBR,(.O,1)::(.W,w-2)::(.Z,0)::(.W,thin)::(.O,1)::(.W,a)::T,
          (.W,d+1)::corePack S⟩ := by
  obtain ⟨d,S,ED,K⟩ := h452TallThinToRecoveredCore R T Thin Head
    (clockBudgetMono (by decide : 4≤8) _ Budget) H
  have E : 2*((w-1)/2)=w-1 := by omega
  have J := (coreTurn ((w-1)/2) d thin ((.O,1)::(.W,a)::T) (corePack S)
    (by simpa only [E] using K)).1
  rw [E] at J
  have B : ClockBudget 4 (d::S) := by
    have B0 := clockBudgetSweep 4 4 (c::R) (by decide) Budget
    rwa [ED] at B0
  obtain ⟨e,U,EU,P⟩ := corePlanOfBudget d S B
  have Start : w-3+2=w-1 := by omega
  have End : w-3+1=w-2 := by omega
  rw [←Start] at J
  obtain ⟨G,_,_⟩ := P.runWithNoEThree (w-3) _ _ J
  have Len : S.length=R.length := by
    have X := clockSweep_length 4 (c::R)
    rw [ED] at X
    simpa using X
  have Time : n+14+coreCount R.length+7+coreCount S.length=n+21+2*coreCount R.length := by
    rw [Len]
    omega
  refine ⟨e,U,?_,by simpa only [End,Time] using G⟩
  change clockSweep (4+4) (c::R)=e::U
  rw [←clockSweep_add,ED,EU]

#print axioms h452TallThinToSecondRecoveredCore
#print axioms h452TallThinToRecoveredCore
#print axioms h452TallChoosePathExact
#print axioms h452TallChoosePathMachine
#print axioms h452TallFullyPaidFullPath
#print axioms h452TallFirstUnpaidFullPath
#print axioms h452TallFirstUnpaidPastSeven
end BB6.H452
