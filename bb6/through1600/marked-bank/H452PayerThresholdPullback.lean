import Init.Omega
namespace BB6.H452

/-- A fixed transport of one marked rail: an entry floor and a signed
width change. It says nothing about whether this transport was chosen
by the machine. Other guards of each transition are separate. -/
abbrev PayerShift := Int × Int

def payerAccepted : List PayerShift → Int → Int → Prop
  | [], w, target => target ≤ w
  | (floor, change)::xs, w, target =>
      floor ≤ w ∧ payerAccepted xs (w+change) target

/-- Pull a terminal floor back through an already selected route,
while accounting for every earlier floor on the same rail. -/
def payerRequired : List PayerShift → Int → Int
  | [], target => target
  | (floor, change)::xs, target =>
      max floor (payerRequired xs target-change)

theorem h452PayerPullback (xs : List PayerShift) (w target : Int) :
    payerAccepted xs w target ↔ payerRequired xs target ≤ w := by
  induction xs generalizing w with
  | nil => rfl
  | cons h xs ih =>
    obtain ⟨floor,change⟩ := h
    simp only [payerAccepted,payerRequired,ih]
    omega

def payerOffset : List PayerShift → Int
  | [] => 0
  | (_, change)::xs => change+payerOffset xs

def payerThrough : List PayerShift → Int → Int
  | [], w => w
  | (_, change)::xs, w => payerThrough xs (w+change)

theorem h452PayerAffine (xs : List PayerShift) (w : Int) :
    payerThrough xs w = w+payerOffset xs := by
  induction xs generalizing w with
  | nil => simp [payerThrough,payerOffset]
  | cons h xs ih =>
    cases h
    simp only [payerThrough,payerOffset,ih]
    omega

/-- For an even rail that reaches this branch guard with at least
width two, the low side is exactly width two. Keep the entrance
interval, rather than a full remainder vector. -/
theorem h452PayerSplitAtFour (xs : List PayerShift) (w : Int)
    (H : payerAccepted xs w 2) (Even : payerThrough xs w % 2=0) :
    (payerRequired xs 4 ≤ w ↔ 4 ≤ payerThrough xs w) ∧
    (w < payerRequired xs 4 ↔ payerThrough xs w=2) := by
  have invariant (ys : List PayerShift) (v p q : Int) (B : payerAccepted ys v p) :
      payerAccepted ys v q ↔ q ≤ payerThrough ys v := by
    induction ys generalizing v with
    | nil => rfl
    | cons h ys ih =>
      obtain ⟨f,d⟩ := h
      rw [payerAccepted] at B ⊢
      rw [and_iff_right B.1, payerThrough]
      exact ih (v+d) B.2
  have H2 : 2 ≤ payerThrough xs w := (invariant xs w 2 2 H).1 H
  have H4 := (h452PayerPullback xs w 4).symm.trans (invariant xs w 2 4 H)
  exact ⟨H4,by omega⟩

#print axioms h452PayerPullback
#print axioms h452PayerAffine
#print axioms h452PayerSplitAtFour
end BB6.H452
