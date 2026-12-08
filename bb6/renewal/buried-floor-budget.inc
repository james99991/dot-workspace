section
/-- Each row gives the number of newer leading deposits, the kind of
paid core (true is tall), and the number of literal connector macros. -/
def dTwoBuriedFloorSchedule : List (Nat × Bool × Nat) :=
  [(0,true,7),(0,true,18),(1,true,7),(1,true,18),(2,true,18),
   (3,false,18),(4,true,18),(5,false,7),(5,true,18),(6,false,7),
   (6,true,18),(7,false,7),(7,true,29),(9,false,7),(9,true,18),
   (10,false,18),(11,false,29),(13,true,18)]

def dTwoBuriedFloorCharge (row : Nat × Bool × Nat) : Nat :=
  (if row.2.1 then 4 else 2) * 4^row.1

def dTwoBuriedFloorDebt (rows : List (Nat × Bool × Nat)) : Nat :=
  (rows.map dTwoBuriedFloorCharge).sum

def dTwoBuriedFloorOldPaid (b : Nat) : List (Nat × Bool × Nat) → List Nat → Prop
  | [], R => ClockBudget b R
  | row::rows, R =>
     ClockBudget (dTwoBuriedFloorCharge row) R ∧
       dTwoBuriedFloorOldPaid b rows (clockSweep (dTwoBuriedFloorCharge row) R)

private theorem dTwoBuriedFloorEven (row : Nat × Bool × Nat) :
    dTwoBuriedFloorCharge row%2=0 := by
  rcases row with ⟨k,t,h⟩
  cases t <;> simp [dTwoBuriedFloorCharge,Nat.mul_mod]

theorem dTwoBuriedFloorOldPaidIff (b : Nat) (rows : List (Nat × Bool × Nat))
    (R : List Nat) :
    dTwoBuriedFloorOldPaid b rows R ↔ ClockBudget (dTwoBuriedFloorDebt rows+b) R := by
  induction rows generalizing R with
  | nil => simp [dTwoBuriedFloorOldPaid,dTwoBuriedFloorDebt]
  | cons row rows ih =>
    simp only [dTwoBuriedFloorOldPaid,ih,dTwoBuriedFloorDebt,List.map_cons,List.sum_cons,
      Nat.add_assoc]
    rw [dTwoClockBudgetSweepIff _ _ _ (dTwoBuriedFloorEven row)]
    constructor
    · exact And.right
    · intro B
      exact ⟨clockBudgetMono (by omega) _ B,B⟩

theorem dTwoBuriedFloorExactOldReserve (b : Nat) (R : List Nat) :
    dTwoBuriedFloorOldPaid b dTwoBuriedFloorSchedule R ↔ ClockBudget (280624360+b) R := by
  rw [dTwoBuriedFloorOldPaidIff]
  rfl

theorem dTwoBuriedFloorOldTail (rows : List (Nat × Bool × Nat)) (R : List Nat) :
    rows.foldl (fun r row => clockSweep (dTwoBuriedFloorCharge row) r) R =
      clockSweep (dTwoBuriedFloorDebt rows) R := by
  induction rows generalizing R with
  | nil => simpa [dTwoBuriedFloorDebt] using (leafClockSweepZero R).symm
  | cons row rows ih =>
    simp only [List.foldl_cons,ih,clockSweep_add,dTwoBuriedFloorDebt,List.map_cons,List.sum_cons]

private def dTwoBuriedFloorMain (row : Nat × Bool × Nat) : Nat :=
  if row.2.1 then 18 else 9
private def dTwoBuriedFloorDiscount (row : Nat × Bool × Nat) : Nat :=
  if row.2.1 then 19 else 13

def dTwoBuriedFloorTime (m : Nat) (rows : List (Nat × Bool × Nat)) : Nat :=
  (rows.map fun row =>
    dTwoBuriedFloorMain row*4^(m+row.1)-dTwoBuriedFloorDiscount row+row.2.2).sum

private theorem dTwoBuriedFloorTimeOpen (m : Nat) (M : 0<m)
    (rows : List (Nat × Bool × Nat)) :
    dTwoBuriedFloorTime m rows+(rows.map dTwoBuriedFloorDiscount).sum =
      (rows.map (fun row => dTwoBuriedFloorMain row * 4^row.1)).sum * 4^m +
        (rows.map fun row => row.2.2).sum := by
  induction rows with
  | nil => simp [dTwoBuriedFloorTime]
  | cons row rows ih =>
    have H4 : 4≤4^m := by
      have H := Nat.pow_le_pow_right (by decide : 0<4) (show 1≤m by omega)
      exact H
    have H1 : 0<4^row.1 := Nat.pow_pos (by decide)
    have W : dTwoBuriedFloorDiscount row ≤ dTwoBuriedFloorMain row*4^(m+row.1) := by
      rw [Nat.pow_add]
      have J : 4^m≤4^m*4^row.1 := by
        exact Nat.le_mul_of_pos_right _ H1
      cases h : row.2.1 <;> simp [dTwoBuriedFloorDiscount,dTwoBuriedFloorMain,h] <;> omega
    unfold dTwoBuriedFloorTime at *
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    rw [show dTwoBuriedFloorMain row*4^(m+row.1) =
        (dTwoBuriedFloorMain row*4^row.1)*4^m by
          rw [Nat.pow_add,Nat.mul_comm (4^m),Nat.mul_assoc]]
    rw [show dTwoBuriedFloorMain row*4^(m+row.1) =
        (dTwoBuriedFloorMain row*4^row.1)*4^m by
          rw [Nat.pow_add,Nat.mul_comm (4^m),Nat.mul_assoc]] at W
    omega

theorem dTwoBuriedFloorExactTime (m : Nat) (M : 0<m) :
    dTwoBuriedFloorTime m dTwoBuriedFloorSchedule + 20 = 1262809620*4^m := by
  have H := dTwoBuriedFloorTimeOpen m M dTwoBuriedFloorSchedule
  change dTwoBuriedFloorTime m dTwoBuriedFloorSchedule +
    300 = 1262809620*4^m + 280 at H
  omega

#print axioms dTwoBuriedFloorOldPaidIff
#print axioms dTwoBuriedFloorExactOldReserve
#print axioms dTwoBuriedFloorOldTail
#print axioms dTwoBuriedFloorExactTime
end
section
/-- Each deposited word is interior when the surviving right packet
is nonempty. This predicate checks those deposits only. -/
def dTwoFloorDepositBudget (q : Nat) : List Nat → Prop
  | [] => True
  | c::P => c%2=1 ∧ q+1≤c ∧ dTwoFloorDepositBudget (4*q) P

def dTwoFloorDepositSweep (q : Nat) : List Nat → List Nat
  | [] => []
  | c::P => (c-q)::dTwoFloorDepositSweep (4*q) P

theorem dTwoFloorSweepPrefix (q : Nat) (P R : List Nat) (N : R≠[]) :
    clockSweep q (P++R) =
      dTwoFloorDepositSweep q P ++ clockSweep (q*4^P.length) R := by
  induction P generalizing q with
  | nil => simp [dTwoFloorDepositSweep]
  | cons c P ih =>
    have H : P++R≠[] := by simp [N]
    cases J : P++R with
    | nil => exact (H J).elim
    | cons h U =>
      have E : clockSweep q (c::(P++R)) = (c-q)::clockSweep (4*q) (P++R) := by
        rw [J]
        rfl
      simp only [List.cons_append,dTwoFloorDepositSweep,List.length_cons]
      rw [E,ih]
      rw [show q*4^(P.length+1)=(4*q)*4^P.length by rw [Nat.pow_succ]; ac_rfl]

theorem dTwoFloorBudgetPrefix (q : Nat) (P R : List Nat) (N : R≠[]) :
    ClockBudget q (P++R) ↔
      dTwoFloorDepositBudget q P ∧ ClockBudget (q*4^P.length) R := by
  induction P generalizing q with
  | nil => simp [dTwoFloorDepositBudget]
  | cons c P ih =>
    have H : P++R≠[] := by simp [N]
    have E : ClockBudget q (c::(P++R)) ↔ c%2=1 ∧ q+1≤c ∧ ClockBudget (4*q) (P++R) := by
      cases J : P++R with
      | nil => exact (H J).elim
      | cons h U => rfl
    simp only [List.cons_append,dTwoFloorDepositBudget,List.length_cons]
    rw [E,ih,show q*4^(P.length+1)=(4*q)*4^P.length by rw [Nat.pow_succ]; ac_rfl]
    exact ⟨fun ⟨a,b,c,d⟩ => ⟨⟨a,b,c⟩,d⟩, fun ⟨⟨a,b,c⟩,d⟩ => ⟨a,b,c,d⟩⟩

/-- After prior old-packet debits, the next core check splits
into an independent deposit check and one entrance reserve. -/
theorem dTwoFloorCoreBudgetPullback (spent q : Nat) (P R : List Nat)
    (N : R≠[]) (E : spent%2=0) :
    ClockBudget q (P++clockSweep spent R) ↔
      dTwoFloorDepositBudget q P ∧ ClockBudget (spent+q*4^P.length) R := by
  have K : clockSweep spent R≠[] := by
    intro Z
    have H := clockSweep_length spent R
    rw [Z] at H
    exact N (List.length_eq_zero_iff.mp H.symm)
  rw [dTwoFloorBudgetPrefix _ _ _ K,dTwoClockBudgetSweepIff _ _ _ E]

#print axioms dTwoFloorSweepPrefix
#print axioms dTwoFloorBudgetPrefix
#print axioms dTwoFloorCoreBudgetPullback
end
