import StripOutputReserve
import MixedZeroWritten
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452O2WritesAtSucc (a : Nat) (B : List Nat) (i : Nat) (I : i+1<B.length) :
    (h452O2Writes a B)[i+1]'(by rwa [h452O2WritesLength])=2*B[i]'(by omega)+3 := by
  induction i generalizing a B with
  | zero =>
    cases B with
    | nil => simp at I
    | cons h B =>
      cases B with
      | nil => simp at I
      | cons x B => rfl
  | succ i ih =>
    cases B with
    | nil => simp at I
    | cons h B =>
      simp only [List.length_cons] at I
      exact ih h B (by omega)

theorem h452StripRailAt (a b p : Nat) (W : List Nat) (i : Nat) (I : i+1<W.length) :
    ∃ (R : List Nat), R=(h452NormalizeStripResult a b W [2*p+1,9]).2.2.1 ∧
      ∃ (J : W.length-2-i<R.length),
        R[W.length-2-i]'J=2*(b::W)[i]'(by simp only [List.length_cons]; omega)+3-
          postPeelO2Reserve (W.length-2-i) := by
  let ps := (b::W).take W.length
  have LP : ps.length=W.length := by simp [ps]
  let R := (h452NormalizeStripResult a b W [2*p+1,9]).2.2.1
  obtain ⟨p',q',E⟩ := h452O2PrefixIndependent a ps [] (2*p+1) 9
  change (postPeelO2Result a ps [2*p+1,9]).1=h452O2Prefix a ps []++[p',q'] at E
  have RE : R=h452O2Age 0 (h452O2Writes a ps).reverse++[p',q'] := by
    dsimp only [R]
    rw [h452StripRightIsO2,E,h452O2PrefixVector]
    simp only [sweepOlderPrefix,List.append_nil]
  let k := W.length-2-i
  have KI : k<(h452O2Writes a ps).reverse.length := by
    simp only [List.length_reverse,h452O2WritesLength,LP]
    dsimp [k]; omega
  have J : k<R.length := by
    rw [RE,List.length_append,h452O2AgeLength]
    omega
  refine ⟨R,rfl,J,?_⟩
  have K : k<(h452O2Age 0 (h452O2Writes a ps).reverse).length := by rwa [h452O2AgeLength]
  rw [show R[k]'J=(h452O2Age 0 (h452O2Writes a ps).reverse)[k]'K by
    simp only [RE,List.getElem_append_left,K]]
  rw [h452O2AgeAt 0 _ k KI,Nat.zero_add,List.getElem_reverse]
  have F : (h452O2Writes a ps).length-1-k=i+1 := by
    rw [h452O2WritesLength,LP]
    dsimp [k]; omega
  have I' : i+1<ps.length := by rwa [LP]
  simp only [F,h452O2WritesAtSucc a ps i I']
  simp only [ps,List.getElem_take,k]

#print axioms h452StripRailAt
end BB6.H452
