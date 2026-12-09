import H452LateBase
namespace BB6.H452

/-- All right-side caps of an F-four jump. Stored widths are one less than
the literal widths; the last right rail is replenished, not charged. -/
def fFourRightCaps (u : Nat) : List Nat → List Nat
  | [] => []
  | [_] => []
  | w::v::rs => (w-1)/u :: fFourRightCaps (4*u) (v::rs)

theorem fFourRightCaps_exact (rs : List Nat) (u j : Nat)
    (U : 0 < u) (NE : rs ≠ []) :
    ClockBudget (u*j) rs ↔
      (∀ w ∈ rs, w%2=1) ∧ ∀ c ∈ fFourRightCaps u rs, j≤c := by
  induction rs generalizing u with
  | nil => exact False.elim (NE rfl)
  | cons w T ih =>
    cases T with
    | nil => simp [ClockBudget,fFourRightCaps]
    | cons v rs =>
      have U4 : 0 < 4*u := Nat.mul_pos (by decide) U
      rw [ClockBudget,fFourRightCaps,← Nat.mul_assoc,ih (4*u) U4 (by simp)]
      simp only [List.mem_cons, forall_eq_or_imp]
      rw [Nat.le_div_iff_mul_le U, Nat.mul_comm j u]
      constructor <;> intro H
      · obtain ⟨O,C,Os,Cs⟩ := H
        exact ⟨⟨O,Os⟩,by omega,Cs⟩
      · obtain ⟨⟨O,Os⟩,C,Cs⟩ := H
        exact ⟨O,by omega,Os,Cs⟩

/-- The arithmetic cap certificate feeds into the existing checked
machine step; the tape and its ancestry remain explicit hypotheses. -/
theorem fFourRepeatWithCaps {n : Nat} (j p b c : Nat)
    (R : List Nat) (T : List (TokL × Nat))
    (odds : ∀ w ∈ b::c::R, w%2=1)
    (caps : ∀ cap ∈ fFourRightCaps 6 (b::c::R), j≤cap)
    (h : MacroAt n ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+2*j)::T,
      (.Z,0)::(.O,0)::(.W,b)::corePack (c::R)⟩) :
    ∃ d e S, clockSweep (6*j) (b::c::R)=d::e::S ∧
      MacroAt (n+j*fFourCount R.length)
        ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p)::T,
          (.Z,0)::(.O,0)::(.W,d)::corePack (e::S)⟩ ∧
      CoreNoEThree n (j*fFourCount R.length) := by
  exact fFourRepeat j p b c R T
    ((fFourRightCaps_exact _ 6 j (by decide) (by simp)).mpr ⟨odds,caps⟩) h

/-- Check the unchanged prefix once; a changing tail can then provide
its own budget at the exact right depth, even when it changes the limit. -/
theorem fFourClockBudgetAppend (P V : List Nat) (k : Nat) (VN : V ≠ []) :
    ClockBudget k (P++V) ↔
      ClockBudget k (P++[1]) ∧ ClockBudget (4^P.length*k) V := by
  induction P generalizing k with
  | nil => simp [ClockBudget]
  | cons w T ih =>
    have N : T++V ≠ [] := by intro h; simp at h; exact VN h.2
    have B : T++[1] ≠ [] := by simp
    cases C : T++V with
    | nil => exact False.elim (N C)
    | cons h r =>
      cases D : T++[1] with
      | nil => exact False.elim (B D)
      | cons h' r' =>
        simp only [List.cons_append,C,D,ClockBudget,List.length_cons,Nat.pow_succ]
        have I := ih (4*k)
        rw [C,D] at I
        rw [I,Nat.mul_assoc]
        constructor
        · intro H
          exact ⟨⟨H.1,H.2.1,H.2.2.1⟩,H.2.2.2⟩
        · intro H
          exact ⟨H.1.1,H.1.2.1,H.1.2.2,H.2⟩

/-- Pair of opposing interior rails at depths 0 and 2 of a suffix.
Their fixed residues do not alter the integral caps. The middle rail
must pay through the peak, while the last need only stay odd. -/
theorem fFourOpposedSuffix (u b z r0 mid r1 last : Nat)
    (_U : 0 < u) (E : u%2=0)
    (R0 : r0%2=1 ∧ r0≤u) (R1 : r1%2=1 ∧ r1≤16*u)
    (M : mid%2=1 ∧ 4*u*b+1≤mid) (L : last%2=1) :
    let right := [u*z+r0,mid,(16*u)*(2*b-z)+r1,last]
    let j := min z (2*b-z)
    ClockBudget (u*j) right ∧ ∀ m, ClockBudget (u*m) right → m≤j := by
  dsimp only
  have P0 : ∀ j, (u*j+r0)%2=1 := by
    intro j
    rw [Nat.add_mod,Nat.mul_mod,E,R0.1]
    simp
  have P1 : ∀ j, (16*u*j+r1)%2=1 := by
    intro j
    rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod 16 u,E,R1.1]
    simp
  have J0 := Nat.min_le_left z (2*b-z)
  have J1 := Nat.min_le_right z (2*b-z)
  have JB : min z (2*b-z) ≤ b := by omega
  have A0 := Nat.mul_le_mul_left u J0
  have A1 := Nat.mul_le_mul_left (16*u) J1
  have A2 := Nat.mul_le_mul_left (4*u) JB
  have R0pos : 1≤r0 := by omega
  have R1pos : 1≤r1 := by omega
  have Norm (m : Nat) : 4*(u*m)=4*u*m ∧ 4*(4*u*m)=16*u*m := by
    constructor
    · exact (Nat.mul_assoc _ _ _).symm
    · rw [← Nat.mul_assoc 4 (4*u) m,← Nat.mul_assoc 4 4 u]
  constructor
  · simp only [ClockBudget,(Norm _).1,(Norm _).2]
    exact ⟨P0 _,by omega,M.1,by omega,P1 _,by omega,L⟩
  · intro m H
    simp only [ClockBudget,(Norm _).1,(Norm _).2] at H
    have H0 := H.2.1
    have H1 := H.2.2.2.2.1
    by_cases D0 : m≤z
    · by_cases D1 : m≤2*b-z
      · omega
      · have X := Nat.mul_le_mul_left (16*u) (show (2*b-z)+1≤m by omega)
        rw [Nat.mul_add,Nat.mul_one] at X
        omega
    · have X := Nat.mul_le_mul_left u (show z+1≤m by omega)
      rw [Nat.mul_add,Nat.mul_one] at X
      omega

theorem fFourSweepDrop (P V : List Nat) (k : Nat) (VN : V ≠ []) :
    (clockSweep k (P++V)).drop P.length = clockSweep (4^P.length*k) V := by
  induction P generalizing k with
  | nil => simp
  | cons w T ih =>
    have N : T++V ≠ [] := by intro h; simp at h; exact VN h.2
    cases C : T++V with
    | nil => exact False.elim (N C)
    | cons h r =>
      have I := ih (4*k)
      rw [C] at I
      simpa only [List.cons_append,C,clockSweep,List.length_cons,List.drop_succ_cons,
        Nat.pow_succ,Nat.mul_assoc] using I

/-- Once a first even sweep is payable, the next budget can be
back-propagated exactly as a sum. The first budget prevents
subtraction truncation from hiding a spent rail. -/
theorem h452ClockBudgetSweepIffAdd (a b : Nat) (rs : List Nat)
    (E : a%2=0) (A : ClockBudget a rs) :
    ClockBudget b (clockSweep a rs) ↔ ClockBudget (a+b) rs := by
  refine ⟨?_,clockBudgetSweep a b rs E⟩
  intro H
  induction rs generalizing a b with
  | nil => exact A.elim
  | cons w T ih =>
    cases T with
    | nil => exact A
    | cons v R =>
      cases C : clockSweep (4*a) (v::R) with
      | nil =>
        have N := clockSweep_length (4*a) (v::R)
        rw [C] at N
        simp at N
      | cons q Q =>
        simp only [clockSweep,C,ClockBudget] at H
        have Hr : ClockBudget (4*b) (clockSweep (4*a) (v::R)) := by
          rw [C]
          simpa only [clockSweep,C,ClockBudget] using H.2.2
        have K := ih (4*a) (4*b) (by omega) A.2.2 Hr
        refine ⟨A.1,?_,?_⟩
        · have Hp : b+1≤w-a := by
            simpa only [clockSweep,C,ClockBudget] using H.2.1
          have Ap := A.2.1
          omega
        · rw [Nat.mul_add]
          exact K

#print axioms h452ClockBudgetSweepIffAdd
#print axioms fFourSweepDrop
#print axioms fFourOpposedSuffix
#print axioms fFourClockBudgetAppend
#print axioms fFourRightCaps_exact
#print axioms fFourRepeatWithCaps
end BB6.H452
