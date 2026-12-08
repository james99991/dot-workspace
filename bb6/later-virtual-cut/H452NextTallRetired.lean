import H452NextElevenTail
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Retired left half-counts in *chronological* order. They are placed
in reverse order on the tape; the next sweep restores their order. -/
def h452TallRetired (k a b : Nat) (R : List Nat) : List Nat :=
  match k,R with
  | k+1,p::q::R => (b+2)::h452TallRetired k ((p-21)/2) (a-1) (clockSweep 48 (q::R))
  | _,_ => []

theorem h452TallRetiredShape (k a b : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : h452NormalizeTallRunBudget k a R) :
    (h452TallRetired k a b R).length=k ∧
    (.Z,0)::(.W,0)::(h452NormalizeTallRun k a b R T).2.2.2.1 =
      h452NormalizeElevenLeft (h452TallRetired k a b R).reverse ((.Z,0)::(.W,0)::T) := by
  induction k generalizing a b R T with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    cases R with
    | nil => exact False.elim B
    | cons p R =>
      cases R with
      | nil => exact False.elim B
      | cons q R =>
        have N := B.2.2.2.2.2.2.2
        obtain ⟨L,E⟩ := ih ((p-21)/2) (a-1) (clockSweep 48 (q::R)) (h452NormalizeTallDeposit b T) N
        constructor
        · simp only [h452TallRetired,List.length_cons,L]
        · simp only [h452NormalizeTallRun,h452TallRetired,List.reverse_cons]
          rw [E]
          simp only [h452NormalizeElevenLeft,List.foldr_append,List.foldr_cons,List.foldr_nil,h452NormalizeTallDeposit]
          congr 1

def h452TallPaidAt (R : List Nat) (i : Nat) : Nat :=
  R[i]?.getD 0-16*(4^i-1)

theorem h452TallPaidShift (p q : Nat) (R : List Nat) (i : Nat)
    (I : i+2<(p::q::R).length) :
    h452TallPaidAt (clockSweep 48 (q::R)) i=h452TallPaidAt (p::q::R) (i+1) := by
  have K : i+1<(q::R).length := by simp only [List.length_cons] at I ⊢; omega
  unfold h452TallPaidAt
  rw [List.getElem?_eq_getElem (by rw [clockSweep_length]; omega),Option.getD_some,
    h452ClockSweepNonlastAt _ _ _ K,List.getElem?_cons_succ,List.getElem?_eq_getElem (by omega),
    Option.getD_some,Nat.sub_sub]
  have F : (4:Nat)^(i+1)=4^i*4 := by rw [Nat.pow_succ]
  have P : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
  rw [F]
  congr 1
  omega

theorem h452TallRetiredAt (k a b : Nat) (R : List Nat)
    (B : h452NormalizeTallRunBudget k a R) (L : k+2≤R.length)
    (i : Nat) (I : i+2<k) :
    (h452TallRetired k a b R)[i+2]?.getD 0=((h452TallPaidAt R i-21)/2-1)+2 := by
  induction i generalizing k a b R with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      cases R with
      | nil => exact False.elim B
      | cons p R =>
        cases R with
        | nil => exact False.elim B
        | cons q R =>
          cases k with
          | zero => omega
          | succ k =>
            have L1 : k+3≤(clockSweep 48 (q::R)).length := by rw [clockSweep_length]; simp only [List.length_cons] at L ⊢; omega
            obtain ⟨x,y,S,E⟩ : ∃ x y S, clockSweep 48 (q::R)=x::y::S := by
              cases Z : clockSweep 48 (q::R) with
              | nil => simp [Z] at L1
              | cons x W =>
                cases W with
                | nil => simp [Z] at L1
                | cons y S => exact ⟨x,y,S,rfl⟩
            have L2 : k+2≤(clockSweep 48 (y::S)).length := by
              rw [E] at L1
              rw [clockSweep_length]
              simp only [List.length_cons] at L1 ⊢
              omega
            cases k with
            | zero => omega
            | succ k =>
              have NE : ∃ z t U, clockSweep 48 (y::S)=z::t::U := by
                cases Z : clockSweep 48 (y::S) with
                | nil => simp [Z] at L2
                | cons z W =>
                  cases W with
                  | nil => simp [Z] at L2
                  | cons t U => exact ⟨z,t,U,rfl⟩
              obtain ⟨z,t,U,DE⟩ := NE
              simp only [h452TallRetired,E,DE,List.getElem?_cons_succ,List.getElem?_cons_zero,
                Option.getD_some,h452TallPaidAt,Nat.pow_zero,Nat.sub_self,Nat.mul_zero,Nat.sub_zero]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases R with
      | nil => exact False.elim B
      | cons p R =>
        cases R with
        | nil => exact False.elim B
        | cons q R =>
          have N := B.2.2.2.2.2.2.2
          have L0 : k+2≤(clockSweep 48 (q::R)).length := by
            rw [clockSweep_length]
            simp only [List.length_cons] at L ⊢
            omega
          rw [show i+1+2=(i+2)+1 by omega,h452TallRetired,List.getElem?_cons_succ,
            ih k ((p-21)/2) (a-1) (clockSweep 48 (q::R)) N L0 (by omega),
            h452TallPaidShift p q R i (by omega)]

theorem h452TallRunFirstControl (k a b : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : h452NormalizeTallRunBudget (k+1) a R) (L : k+3≤R.length) :
    (h452NormalizeTallRun (k+1) a b R T).1=(h452TallPaidAt R k-21)/2 := by
  induction k generalizing a b R T with
  | zero =>
    cases R with
    | nil => exact False.elim B
    | cons p R =>
      cases R with
      | nil => exact False.elim B
      | cons q R =>
        simp only [h452NormalizeTallRun,h452TallPaidAt,List.getElem?_cons_zero,Option.getD_some,
          Nat.pow_zero,Nat.sub_self,Nat.mul_zero,Nat.sub_zero]
  | succ k ih =>
    cases R with
    | nil => exact False.elim B
    | cons p R =>
      cases R with
      | nil => exact False.elim B
      | cons q R =>
        have N := B.2.2.2.2.2.2.2
        have L0 : k+3≤(clockSweep 48 (q::R)).length := by
          rw [clockSweep_length]
          simp only [List.length_cons] at L ⊢
          omega
        simp only [h452NormalizeTallRun]
        rw [ih ((p-21)/2) (a-1) (clockSweep 48 (q::R)) (h452NormalizeTallDeposit b T) N L0,
          h452TallPaidShift p q R k (by omega)]

theorem h452TallRunSecondControl (k a b : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : h452NormalizeTallRunBudget (k+2) a R) (L : k+4≤R.length) :
    (h452NormalizeTallRun (k+2) a b R T).2.1=(h452TallPaidAt R k-21)/2-1 := by
  induction k generalizing a b R T with
  | zero =>
    cases R with
    | nil => exact False.elim B
    | cons p R =>
      cases R with
      | nil => exact False.elim B
      | cons q R =>
        have L0 : 3≤(clockSweep 48 (q::R)).length := by
          rw [clockSweep_length]
          simp only [List.length_cons] at L ⊢
          omega
        obtain ⟨x,y,S,E⟩ : ∃ x y S, clockSweep 48 (q::R)=x::y::S := by
          cases Z : clockSweep 48 (q::R) with
          | nil => simp [Z] at L0
          | cons x W =>
            cases W with
            | nil => simp [Z] at L0
            | cons y S => exact ⟨x,y,S,rfl⟩
        simp only [h452NormalizeTallRun,E,h452TallPaidAt,List.getElem?_cons_zero,Option.getD_some,
          Nat.pow_zero,Nat.sub_self,Nat.mul_zero,Nat.sub_zero]
  | succ k ih =>
    cases R with
    | nil => exact False.elim B
    | cons p R =>
      cases R with
      | nil => exact False.elim B
      | cons q R =>
        have N := B.2.2.2.2.2.2.2
        have L0 : k+4≤(clockSweep 48 (q::R)).length := by
          rw [clockSweep_length]
          simp only [List.length_cons] at L ⊢
          omega
        simp only [h452NormalizeTallRun]
        rw [ih ((p-21)/2) (a-1) (clockSweep 48 (q::R)) (h452NormalizeTallDeposit b T) N L0,
          h452TallPaidShift p q R k (by omega)]

#print axioms h452TallRetiredShape
#print axioms h452TallRetiredAt
#print axioms h452TallRunFirstControl
#print axioms h452TallRunSecondControl
end BB6.H452
