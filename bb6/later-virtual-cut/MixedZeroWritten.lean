import MixedCutPinnedRails
import MixedUniformBudget
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def h452O2Writes : Nat → List Nat → List Nat
  | _,[] => []
  | a,b::B => (2*a+3)::h452O2Writes b B

def h452O2Age (i : Nat) : List Nat → List Nat
  | [] => []
  | h::R => (h-postPeelO2Reserve i)::h452O2Age (i+1) R

theorem h452O2WritesLength (a : Nat) (B : List Nat) :
    (h452O2Writes a B).length=B.length := by
  induction B generalizing a with
  | nil => rfl
  | cons h B ih => simp only [h452O2Writes,List.length_cons,ih]

theorem h452O2AgeLength (i : Nat) (A : List Nat) :
    (h452O2Age i A).length=A.length := by
  induction A generalizing i with
  | nil => rfl
  | cons h A ih => simp only [h452O2Age,List.length_cons,ih]

theorem h452O2AgeAppend (i : Nat) (A R : List Nat) :
    h452O2Age i (A++R)=h452O2Age i A++h452O2Age (i+A.length) R := by
  induction A generalizing i with
  | nil => rfl
  | cons h A ih =>
    simp only [List.cons_append,h452O2Age,ih,List.length_cons]
    rw [show i+1+A.length=i+(A.length+1) by omega]

theorem h452O2AgeAt (j : Nat) (A : List Nat) (i : Nat) (I : i<A.length) :
    (h452O2Age j A)[i]'(by rwa [h452O2AgeLength])=
      A[i]-postPeelO2Reserve (j+i) := by
  induction A generalizing i j with
  | nil => simp at I
  | cons a A ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have T := ih (j+1) i (by simp only [List.length_cons] at I; omega)
      simp only [h452O2Age,List.getElem_cons_succ]
      rw [show j+(i+1)=j+1+i by omega]
      exact T

theorem h452O2PrefixVector (p : Nat) (ps P : List Nat) :
    h452O2Prefix p ps P=h452O2Age 0 (h452O2Writes p ps).reverse++
      sweepOlderPrefix (postPeelO2Reserve ps.length) P := by
  induction ps generalizing p P with
  | nil =>
    have H (P : List Nat) : sweepOlderPrefix 0 P=P := by
      induction P with
      | nil => rfl
      | cons h P ih => simp [sweepOlderPrefix,ih]
    simp [h452O2Writes,h452O2Age,postPeelO2Reserve,h452O2Prefix,H]
  | cons q qs ih =>
    rw [h452O2Prefix,ih]
    simp only [h452O2Writes,List.reverse_cons,h452O2AgeAppend,List.length_reverse,
      h452O2WritesLength,Nat.zero_add,h452O2Age,List.cons_append,List.nil_append,List.append_assoc,
      sweepOlderPrefix,h452SweepOlderPrefixAdd,List.length_cons,postPeelO2Reserve]

theorem h452O2WriteAtThree (p : Nat) (B : List Nat) (I : 3<B.length) :
    (h452O2Writes p B)[3]'(by rwa [h452O2WritesLength])=2*B[2]'(by omega)+3 := by
  cases B with
  | nil => simp at I
  | cons a B =>
    cases B with
    | nil => simp at I
    | cons b B =>
      cases B with
      | nil => simp at I
      | cons c B =>
        cases B with
        | nil => simp at I
        | cons d B => rfl

#print axioms h452O2PrefixVector
#print axioms h452O2WriteAtThree
end BB6.H452
