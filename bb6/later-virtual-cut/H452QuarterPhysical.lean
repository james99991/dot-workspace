import H452D2QuarterToF4
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452GeoWidthPhysicalLength (a : Nat) (A : List Nat) :
    (geoWidths a A).length=A.length := by
  induction A with
  | nil => rfl
  | cons h A ih => simp only [geoWidths,List.length_cons,ih]

theorem h452GeoWidthPhysicalAt (a : Nat) (A : List Nat) (i : Nat) (I : i<A.length) :
    (geoWidths a A)[i]'(by rwa [h452GeoWidthPhysicalLength]) + 1 =
      a*4^(A.length-1-i)+2*A[i]+2 := by
  induction i generalizing A with
  | zero =>
    cases A with
    | nil => simp at I
    | cons h A =>
      simp only [geoWidths,List.getElem_cons_zero,List.length_cons,Nat.add_sub_cancel,
        Nat.sub_zero]
  | succ i ih =>
    cases A with
    | nil => simp at I
    | cons h A =>
      have E : (h::A).length-1-(i+1)=A.length-1-i := by simp only [List.length_cons]; omega
      simp only [geoWidths,List.getElem_cons_succ,E]
      exact ih A (by simp only [List.length_cons] at I; omega)

theorem h452NewPhysicalRawQuarter (r t : Nat) :
    h452QuarterCredit 15 (r+4) (44*4^(r+2)+2*t+2) ↔ 128*4^r≤t := by
  rw [show r+4=(r+3)+1 by omega,h452QuarterCreditAtPositiveDepth _ _ _ (by decide)]
  rw [Nat.pow_add,Nat.pow_add,show (4:Nat)^3=64 by decide,show (4:Nat)^2=16 by decide]
  omega

theorem h452OldPhysicalRawQuarter (r t : Nat) :
    h452QuarterCredit 13 (r+4) (44*4^(r+2)+2*t+2) ↔ 64*4^r≤t := by
  rw [show r+4=(r+3)+1 by omega,h452QuarterCreditAtPositiveDepth _ _ _ (by decide)]
  rw [Nat.pow_add,Nat.pow_add,show (4:Nat)^3=64 by decide,show (4:Nat)^2=16 by decide]
  omega

theorem h452NewPhysicalRawBottom (r t : Nat) :
    7*4^(r+4)/2+67108868≤44*4^(r+2)+2*t+2 ↔ 96*4^r+33554433≤t := by
  rw [Nat.pow_add,Nat.pow_add,show (4:Nat)^4=256 by decide,show (4:Nat)^2=16 by decide]
  omega

/-- At physical depths 4..14, eleven finite-width tests remain. At
depths 15 and older, the same inequality follows from fifteen quarters. -/
theorem h452NewPhysicalRawFromScoped (r t : Nat)
    (Deep : 11≤r → h452QuarterCredit 15 (r+4) (44*4^(r+2)+2*t+2))
    (Bottom : r<11 → 7*4^(r+4)/2+67108868≤44*4^(r+2)+2*t+2) :
    96*4^r+33554433≤t := by
  apply (h452NewPhysicalRawBottom r t).1
  by_cases J : 11≤r
  · exact h452ThinPhysicalQuarterDeep _ _ (by omega) (Deep J)
  · exact Bottom (by omega)

theorem h452RawAnchorPhysical (g l : Nat) :
    (33554456≤g ↔ 67109090≤44*4^1+2*g+2) ∧
    (10≤l ↔ 66≤44*4^0+2*l+2) := by
  simp only [Nat.pow_one,Nat.pow_zero,Nat.mul_one]
  omega

theorem bH452LaterD2ThroughF4FromPhysicalQuarters {n : Nat}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 17≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 67109090≤44*4^1+2*g+2) (F : 66≤44*4^0+2*l+2)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (YP : 8*4^(j+360)+4≤y)
    (Deep : ∀ (i : Nat) (I : i<R.reverse.length), 11≤i →
      h452QuarterCredit 15 (i+4) (44*4^(i+2)+2*R.reverse[i]+2))
    (Bottom : ∀ (i : Nat) (I : i<R.reverse.length), i<11 →
      7*4^(i+4)/2+67108868≤44*4^(i+2)+2*R.reverse[i]+2)
    (Older : ∀ (i : Nat) (I : i<L.reverse.length),
      h452QuarterCredit 13 (j+17+i) (44*4^(j+15+i)+2*L.reverse[i]+2))
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    H452F4Goal n := by
  have H0 := h452RawAnchorPhysical g l
  apply bH452LaterD2ThroughF4FromQuarters j x y z s1 s2 s3 s4 s5 s6 h g l U L R
    J LU LL LR Split Y (H0.1.mpr G) (H0.2.mpr F) Mark YP _ _ _ H
  · intro i I M
    exact (h452NewPhysicalRawQuarter i _).1 (Deep i I M)
  · intro i I M
    exact (h452NewPhysicalRawBottom i _).1 (Bottom i I M)
  · intro i I
    have H := h452OldPhysicalRawQuarter (j+13+i) (L.reverse[i])
    apply H.mp
    have D : j+13+i+4=j+17+i := by omega
    have K : j+13+i+2=j+15+i := by omega
    simpa only [D,K] using Older i I

#print axioms bH452LaterD2ThroughF4FromPhysicalQuarters

#print axioms h452GeoWidthPhysicalAt
#print axioms h452NewPhysicalRawQuarter
#print axioms h452OldPhysicalRawQuarter
#print axioms h452NewPhysicalRawFromScoped
end BB6.H452
