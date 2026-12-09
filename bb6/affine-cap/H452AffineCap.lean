import Lean

namespace BB6.H452.AffineCap

/-- All arithmetic here is exact, with signed intermediate slack. -/
structure Affine where
  slope : Int
  intercept : Int

def Affine.atInt (f : Affine) (x : Int) : Int := f.slope*x+f.intercept

theorem affineNonnegativeBetween (f : Affine) (lo x hi : Int)
    (L : lo ≤ x) (R : x ≤ hi)
    (A : 0 ≤ f.atInt lo) (B : 0 ≤ f.atInt hi) : 0 ≤ f.atInt x := by
  unfold Affine.atInt at *
  by_cases H : 0 ≤ f.slope
  · have C := Int.mul_le_mul_of_nonneg_left L H
    omega
  · have C := Int.mul_le_mul_of_nonpos_left (by omega : f.slope ≤ 0) R
    omega

/-- A jump of n repetitions is allowed iff each rail can pay its
constant price n times without falling below its required floor. -/
structure Rail where
  slack : Affine
  price : Int

def Rail.after (r : Rail) (n : Affine) : Affine :=
  ⟨r.slack.slope-r.price*n.slope,r.slack.intercept-r.price*n.intercept⟩

theorem after_eval (r : Rail) (n : Affine) (x : Int) :
    (r.after n).atInt x = r.slack.atInt x - r.price*n.atInt x := by
  simp only [Rail.after, Affine.atInt, Int.sub_mul, Int.mul_add]
  rw [Int.mul_assoc]
  omega

def Payable (rs : List Rail) (x n : Int) : Prop :=
  0 ≤ n ∧ ∀ r ∈ rs, 0 ≤ r.slack.atInt x - r.price*n

/-- It is enough to check a candidate count and one explicit limiting rail
on each integer interval. Counts at the endpoints alone do not suffice. -/
theorem affineExactCapOn (rs : List Rail) (lim : Rail) (n : Affine)
    (lo x hi : Int) (L : lo ≤ x) (R : x ≤ hi)
    (Nlo : 0 ≤ n.atInt lo) (Nhi : 0 ≤ n.atInt hi)
    (Flo : ∀ r ∈ rs, 0 ≤ (r.after n).atInt lo)
    (Fhi : ∀ r ∈ rs, 0 ≤ (r.after n).atInt hi)
    (M : lim ∈ rs) (C : 0 < lim.price)
    (Clo : (lim.after n).atInt lo < lim.price)
    (Chi : (lim.after n).atInt hi < lim.price) :
    Payable rs x (n.atInt x) ∧ ∀ m, Payable rs x m → m ≤ n.atInt x := by
  constructor
  · refine ⟨affineNonnegativeBetween n lo x hi L R Nlo Nhi, ?_⟩
    intro r hr
    rw [← after_eval]
    exact affineNonnegativeBetween _ lo x hi L R (Flo r hr) (Fhi r hr)
  · intro m H
    by_cases h : m ≤ n.atInt x
    · exact h
    exfalso
    let a := lim.after n
    let inv : Affine := ⟨-a.slope, lim.price - 1 - a.intercept⟩
    have I (y : Int) : inv.atInt y = lim.price-1-a.atInt y := by
      simp only [inv, Affine.atInt, Int.neg_mul]
      omega
    have A : 0 ≤ inv.atInt lo := by rw [I]; have K : a.atInt lo < lim.price := Clo; omega
    have B : 0 ≤ inv.atInt hi := by rw [I]; have K : a.atInt hi < lim.price := Chi; omega
    have IX := affineNonnegativeBetween inv lo x hi L R A B
    rw [I] at IX
    change 0 ≤ lim.price - 1 - (lim.after n).atInt x at IX
    rw [after_eval] at IX
    have D := Int.mul_le_mul_of_nonneg_left (show n.atInt x+1 ≤ m by omega) (Int.le_of_lt C)
    rw [Int.mul_add,Int.mul_one] at D
    have good := H.2 lim M
    omega

/-- If the slack has a fixed residue modulo its positive price, its
normalized cap is exact, even when the candidate count is affine. -/
theorem normalizedPayable (p e c n : Int) (P : 0 < p) (L : 0 ≤ e) (U : e < p) :
    0 ≤ p*c+e-p*n ↔ n ≤ c := by
  constructor
  · intro H
    by_cases h : n ≤ c
    · exact h
    · have h' := Int.mul_le_mul_of_nonneg_left (show c+1 ≤ n by omega) (Int.le_of_lt P)
      rw [Int.mul_add,Int.mul_one] at h'
      omega
  · intro H
    have H' := Int.mul_le_mul_of_nonneg_left H (Int.le_of_lt P)
    omega

def payCaps (cs : List Int) (n : Int) : Prop := 0 ≤ n ∧ ∀ c ∈ cs, n ≤ c

/-- Two opposed affine caps generally make a tent, not a single affine
function. A concrete witness from each half is enough for exactness. -/
theorem opposedCaps (b x : Int) (tail : List Int)
    (L : -b ≤ x) (R : x ≤ b) (T : ∀ c ∈ tail, b ≤ c) :
    let n := if x ≤ 0 then b+x else b-x
    payCaps ((b+x) :: (b-x) :: tail) n ∧
      ∀ m, payCaps ((b+x) :: (b-x) :: tail) m → m ≤ n := by
  dsimp only
  constructor
  · refine ⟨?_,?_⟩
    · split <;> omega
    · intro c M
      simp only [List.mem_cons] at M
      rcases M with e | e | t
      · subst c; split <;> omega
      · subst c; split <;> omega
      · have := T c t
        split <;> omega
  · intro m H
    have U := H.2 (b+x) (by simp)
    have V := H.2 (b-x) (by simp)
    split <;> omega

#print axioms affineNonnegativeBetween
#print axioms affineExactCapOn
#print axioms normalizedPayable
#print axioms opposedCaps
end BB6.H452.AffineCap
