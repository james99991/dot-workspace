import H452NextUpperSweep
namespace BB6.H452
set_option maxHeartbeats 1500000

theorem h452GapCorePackAppend (A B : List Nat) :
    corePack (A++B)=corePack A++corePack B := by
  induction A with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append,corePack,ih]

theorem h452NormalizeElevenWriteVector (a c u v : Nat) (W : List Nat)
    (R : List (TokR × Nat)) :
    h452NormalizeElevenWrite a c (W++[u,v]) R =
      (v,u+1,corePack (((a::W).reverse.map (fun x => 2*x+3))++[2*c+1])++R) := by
  induction W generalizing a c R with
  | nil => rfl
  | cons b W ih =>
    simp only [List.cons_append,h452NormalizeElevenWrite]
    rw [ih]
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,h452GapCorePackAppend,corePack]
    have T : 2*(a+1)+1=2*a+3 := by omega
    rw [T]
    simp only [List.append_assoc,List.cons_append,List.nil_append]

#print axioms h452NormalizeElevenWriteVector
end BB6.H452
