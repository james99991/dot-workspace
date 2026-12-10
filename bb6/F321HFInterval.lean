import F321
namespace BB6.F321

inductive HFBlock where
  | high
  | far
  deriving DecidableEq, Repr

structure HFLedger where
  T : Int
  slope : Int
  debit : Int

def HFLedger.value (s : HFLedger) (A0 : Int) : Int := s.slope*A0-s.debit

def HFLedger.next (s : HFLedger) : HFBlock → HFLedger
  | .high => ⟨s.T+1,2*s.slope,2*s.debit+s.T⟩
  | .far => ⟨s.T+6,4*s.slope,4*s.debit⟩

/-- Only the endpoints of actual counter moves are guarded. In
particular, Far is one real move, not two separately guarded bits. -/
def HFLedger.permits (s : HFLedger) (A0 : Int) : HFBlock → Prop
  | .high => s.T+2≤2*s.value A0
  | .far => 4*s.value A0≤s.T+3

def HFLedger.admits (s : HFLedger) (A0 : Int) : List HFBlock → Prop
  | [] => True
  | b::bs => s.permits A0 b ∧ (s.next b).admits A0 bs

/-- The unclipped per-branch linear bounds on the initial coordinate. -/
theorem hfHighBound (s : HFLedger) (A0 : Int) :
    s.permits A0 .high ↔ 2*s.debit+s.T+2 ≤ (2*s.slope)*A0 := by
  simp only [HFLedger.permits,HFLedger.value,Int.mul_sub,Int.mul_assoc]
  omega

theorem hfFarBound (s : HFLedger) (A0 : Int) :
    s.permits A0 .far ↔ (4*s.slope)*A0 ≤ 4*s.debit+s.T+3 := by
  simp only [HFLedger.permits,HFLedger.value,Int.mul_sub,Int.mul_assoc]
  omega

def hfLegal (a d : Nat) : HFBlock → Prop
  | .high => d+2≤a
  | .far => 3*a+1≤d

def hfNext (a d : Nat) : HFBlock → Nat × Nat
  | .high => (a-d-2,2*d+3)
  | .far => (4*a+6,d-3*a)

def hfFollows (a d : Nat) : List HFBlock → Prop
  | [] => True
  | b::bs =>
    hfLegal a d b ∧ hfFollows (hfNext a d b).1 (hfNext a d b).2 bs

theorem hfPermitsIff (s : HFLedger) (A0 : Int) (a d : Nat) (b : HFBlock)
    (T : s.T=(bitCoords (a,d)).1) (A : s.value A0=(bitCoords (a,d)).2) :
    s.permits A0 b ↔ hfLegal a d b := by
  cases b <;> simp only [HFLedger.permits,hfLegal,T,A,bitCoords] <;> omega

theorem hfLedgerNext (s : HFLedger) (A0 : Int) (a d : Nat) (b : HFBlock)
    (T : s.T=(bitCoords (a,d)).1) (A : s.value A0=(bitCoords (a,d)).2)
    (P : hfLegal a d b) :
    ((s.next b).T,(s.next b).value A0)=bitCoords (hfNext a d b) := by
  cases b with
  | high =>
    rw [show hfNext a d .high = (a-d-2,2*d+3) from rfl,high_is_one_bit a d P]
    apply Prod.ext <;>
      simp only [HFLedger.next,HFLedger.value,bitStep,Int.mul_assoc,Prod.fst,Prod.snd,
        ite_true, Bool.false_eq_true, ite_false] <;>
      simp only [HFLedger.value] at A <;> omega
  | far =>
    rw [show hfNext a d .far = (4*a+6,d-3*a) from rfl,far_is_two_bits a d P]
    apply Prod.ext <;>
      simp only [HFLedger.next,HFLedger.value,bitStep,Int.mul_assoc,Prod.fst,Prod.snd,
        ite_true, Bool.false_eq_true, ite_false] <;>
      simp only [HFLedger.value] at A <;> omega

/-- No spurious or omitted counter path in the linear guard sieve. -/
theorem hfLedgerAdmitsIff (bs : List HFBlock) (s : HFLedger) (A0 : Int) (a d : Nat)
    (T : s.T=(bitCoords (a,d)).1) (A : s.value A0=(bitCoords (a,d)).2) :
    s.admits A0 bs ↔ hfFollows a d bs := by
  induction bs generalizing s a d with
  | nil => simp [HFLedger.admits,hfFollows]
  | cons b bs ih =>
    simp only [HFLedger.admits,hfFollows,hfPermitsIff s A0 a d b T A]
    by_cases P : hfLegal a d b
    · have E := hfLedgerNext s A0 a d b T A P
      have X := congrArg Prod.fst E
      have Y := congrArg Prod.snd E
      exact and_congr Iff.rfl (ih _ _ _ X Y)
    · simp [P]

theorem hfInitialAdmitsIff (bs : List HFBlock) (a d : Nat) :
    (HFLedger.mk (bitCoords (a,d)).1 1 0).admits (bitCoords (a,d)).2 bs
        ↔ hfFollows a d bs := by
  apply hfLedgerAdmitsIff
  · rfl
  · simp [HFLedger.value]

theorem hfLegalNext (a d : Nat) (b : HFBlock) (P : hfLegal a d b) :
    step a d = some (hfNext a d b) := by
  cases b with
  | high =>
    have Q : d+2≤a := P
    simp [step,hfNext,Q]
  | far =>
    have Q : 3*a+1≤d := P
    simp [step,hfNext,Q,show ¬d+2≤a by omega, show a≠d+1 by omega, show a≠d by omega]

def hfEnd (s : Nat × Nat) (bs : List HFBlock) : Nat × Nat :=
  bs.foldl (fun (a,d) b => hfNext a d b) s

theorem hfFollowsRun (bs : List HFBlock) (a d : Nat) (P : hfFollows a d bs) :
    run bs.length (a,d) = some (hfEnd (a,d) bs) := by
  induction bs generalizing a d with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨G,Q⟩ := P
    simp only [List.length_cons,run,hfLegalNext a d b G,hfEnd,List.foldl_cons]
    have V := ih (hfNext a d b).1 (hfNext a d b).2 Q
    exact V

/-- At fixed input total, the set admitting one word is an interval.
Intersect it with the original counter domain separately. -/
theorem hfAdmitsConvex (bs : List HFBlock) (s : HFLedger) (x y z : Int)
    (S : 0≤s.slope) (xy : x≤y) (yz : y≤z)
    (X : s.admits x bs) (Z : s.admits z bs) : s.admits y bs := by
  induction bs generalizing s with
  | nil => trivial
  | cons b bs ih =>
    rcases X with ⟨Xp,Xs⟩
    rcases Z with ⟨Zp,Zs⟩
    refine ⟨?_,ih _ ?_ Xs Zs⟩
    · cases b with
      | high =>
        apply (hfHighBound _ _).mpr
        exact Int.le_trans ((hfHighBound _ _).mp Xp) (Int.mul_le_mul_of_nonneg_left xy (by omega))
      | far =>
        apply (hfFarBound _ _).mpr
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_left yz (by omega)) ((hfFarBound _ _).mp Zp)
    · cases b <;> simp [HFLedger.next] <;> omega

#print axioms hfInitialAdmitsIff
#print axioms hfLegalNext
#print axioms hfFollowsRun
#print axioms hfAdmitsConvex
end BB6.F321
