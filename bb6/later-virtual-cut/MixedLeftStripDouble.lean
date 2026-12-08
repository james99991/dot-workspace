import MixedLeftUniform
namespace BB6.H452
set_option maxHeartbeats 1500000
theorem h452UniformRepeatThreeSlotsDouble {n e a b : Nat} {T U : List (TokL × Nat)}
    (H : H452LeftLedgerUniform e 4 a T (List.replicate n 3) b U)
    (E : 8≤e) (A : 8≤a) (O : a%2=0) :
    ∃ (h : Nat) (W : List Nat), 3≤h ∧ b=2*h+2 ∧ W.length=n ∧ (∀ v∈W, 3≤v) ∧ U=h452MixedUniformLeftSlots W T := by
  induction n generalizing e a b T U with
  | zero =>
    cases H
    exact ⟨(a-2)/2,[],by omega,by omega,rfl,by simp,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ] at H
    cases H with
    | cons x B R =>
      have R' : H452LeftLedgerUniform e 4 (2*x) (tallChildSuffix a T 3)
          (List.replicate n 3) b U := by
        simpa only [show (4*(4-3):Nat)=4 by decide,show (2*x+3-3:Nat)=2*x by omega] using R
      obtain ⟨h,W,Pos,Y,L,WP,F⟩ := ih R' (by omega) (by omega) (by omega)
      have V : 2*((a-2)/2)+2=a := by omega
      refine ⟨h,W++[(a-2)/2],Pos,Y,by simp [L],?_,?_⟩
      · intro w M
        simp only [List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at M
        rcases M with M | rfl
        · exact WP w M
        · omega
      · rw [F]
        simp only [h452MixedUniformLeftSlots,List.foldr_append,List.foldr_cons,List.foldr_nil,V,tallChildSuffix]


#print axioms h452UniformRepeatThreeSlotsDouble
end BB6.H452
