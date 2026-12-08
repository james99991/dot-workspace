import MixedUniformMark
namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def h452MixedUniformLeftSlots (W : List Nat) (T : List (TokL × Nat)) :=
  W.foldr (fun b L => (.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+2)::L) T

theorem h452UniformRepeatThreeSlots {n e a b : Nat} {T U : List (TokL × Nat)}
    (H : H452LeftLedgerUniform e 4 a T (List.replicate n 3) b U)
    (E : 2≤e) (A : 2≤a) (O : a%2=0) :
    ∃ (h : Nat) (W : List Nat), b=2*h+2 ∧ W.length=n ∧ U=h452MixedUniformLeftSlots W T := by
  induction n generalizing e a b T U with
  | zero =>
    cases H
    exact ⟨(a-2)/2,[],by omega,rfl,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ] at H
    cases H with
    | cons x B R =>
      have R' : H452LeftLedgerUniform e 4 (2*x) (tallChildSuffix a T 3)
          (List.replicate n 3) b U := by
        simpa only [show (4*(4-3):Nat)=4 by decide,show (2*x+3-3:Nat)=2*x by omega] using R
      obtain ⟨h,W,Y,L,F⟩ := ih R' (by omega) (by omega) (by omega)
      have V : 2*((a-2)/2)+2=a := by omega
      refine ⟨h,W++[(a-2)/2],Y,by simp [L],?_⟩
      rw [F]
      simp only [h452MixedUniformLeftSlots,List.foldr_append,List.foldr_cons,List.foldr_nil,V,tallChildSuffix]

#print axioms h452UniformRepeatThreeSlots
end BB6.H452
