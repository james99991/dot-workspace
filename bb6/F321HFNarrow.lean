import F321HFClipping
namespace BB6.F321

def hfBits : List HFBlock → Nat
  | [] => 0
  | .high::bs => 1+hfBits bs
  | .far::bs => 2+hfBits bs

def HFLedger.finish (s : HFLedger) (bs : List HFBlock) : HFLedger :=
  bs.foldl HFLedger.next s

theorem hfLedgerFinish (bs : List HFBlock) (s : HFLedger) (A0 : Int) (a d : Nat)
    (T : s.T=(bitCoords (a,d)).1) (A : s.value A0=(bitCoords (a,d)).2)
    (P : s.admits A0 bs) :
    ((s.finish bs).T,(s.finish bs).value A0)=bitCoords (hfEnd (a,d) bs) := by
  induction bs generalizing s a d with
  | nil => exact Prod.ext T A
  | cons b bs ih =>
    obtain ⟨G,Q⟩ := P
    have V := hfLedgerNext s A0 a d b T A ((hfPermitsIff s A0 a d b T A).mp G)
    exact ih _ _ _ (congrArg Prod.fst V) (congrArg Prod.snd V) Q

theorem hfFinishSlope (bs : List HFBlock) (s : HFLedger) :
    (s.finish bs).slope = (2:Int)^(hfBits bs)*s.slope := by
  induction bs generalizing s with
  | nil => simp [HFLedger.finish,hfBits]
  | cons b bs ih =>
    change ((s.next b).finish bs).slope = (2:Int)^(hfBits (b::bs))*s.slope
    rw [ih]
    cases b with
    | high =>
      simp only [hfBits,HFLedger.next,Int.pow_add,Int.pow_one]
      ac_rfl
    | far =>
      simp only [hfBits,HFLedger.next,Int.pow_add,show (2:Int)^2=4 by decide]
      ac_rfl

theorem hfFinishClock (bs : List HFBlock) (s : HFLedger) :
    (s.finish bs).T ≤ s.T+3*(hfBits bs : Int) := by
  induction bs generalizing s with
  | nil => simp [HFLedger.finish,hfBits]
  | cons b bs ih =>
    change ((s.next b).finish bs).T≤s.T+3*(hfBits (b::bs):Int)
    have K := ih (s.next b)
    cases b <;> simp only [HFLedger.next,hfBits,Int.natCast_add] at K ⊢ <;> omega

theorem hfEndPositiveD (bs : List HFBlock) (a d : Nat) (D : 1≤d)
    (P : hfFollows a d bs) : 1≤(hfEnd (a,d) bs).2 := by
  induction bs generalizing a d with
  | nil => exact D
  | cons b bs ih =>
    obtain ⟨G,Q⟩ := P
    have V : 1≤(hfNext a d b).2 := by
      cases b <;> simp only [hfNext,hfLegal] at G ⊢ <;> omega
    exact ih _ _ V Q

/-- At fixed input total, the width of the accepted interval shrinks
in inverse proportion to the exact binary slope. -/
theorem hfCommonWordNarrow (bs : List HFBlock) (s : HFLedger)
    (a d x y : Nat) (D : 1≤d) (Y : 1≤y) (S : s.slope=1)
    (T : s.T=(bitCoords (a,d)).1) (U : s.T=(bitCoords (x,y)).1)
    (P : s.admits ((a:Int)+2+s.debit) bs)
    (Q : s.admits ((x:Int)+2+s.debit) bs) :
    (2:Int)^(hfBits bs)*((x:Int)-a) ≤ s.T+3*(hfBits bs : Int)-5 := by
  let A := (a:Int)+2+s.debit
  let B := (x:Int)+2+s.debit
  have E : s.value A=(bitCoords (a,d)).2 := by simp [A,HFLedger.value,S,bitCoords]
  have F : s.value B=(bitCoords (x,y)).2 := by simp [B,HFLedger.value,S,bitCoords]
  have V := hfLedgerFinish bs s A a d T E P
  have W := hfLedgerFinish bs s B x y U F Q
  have Cl := hfFinishClock bs s
  have L := congrArg Prod.snd V
  have J := congrArg Prod.fst W
  have K := congrArg Prod.snd W
  have R := hfEndPositiveD bs x y Y ((hfLedgerAdmitsIff bs s B x y U F).mp Q)
  change (s.finish bs).value A = ((hfEnd (a,d) bs).1 : Int)+2 at L
  change (s.finish bs).T = ((hfEnd (x,y) bs).1 : Int)+(hfEnd (x,y) bs).2+4 at J
  change (s.finish bs).value B = ((hfEnd (x,y) bs).1 : Int)+2 at K
  have H : (s.finish bs).value B-(s.finish bs).value A≤(s.finish bs).T-5 := by omega
  have M : (s.finish bs).value B-(s.finish bs).value A=(s.finish bs).slope*((x:Int)-a) := by
    simp only [HFLedger.value,A,B,Int.mul_add,Int.mul_sub]
    omega
  rw [M,hfFinishSlope,S,Int.mul_one] at H
  omega

#print axioms hfCommonWordNarrow
end BB6.F321
