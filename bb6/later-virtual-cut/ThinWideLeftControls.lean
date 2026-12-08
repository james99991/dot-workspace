import ThinWideLedgerSuffix
import ThinFixedWideMargins
import MixedLeftStripDouble
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452WideLeftControls
    (j a f : Nat) (A : List Nat) (T U : List (TokL × Nat))
    (J : 2≤j) (LA : A.length=j+366) (BA : 8≤a) (OA : a%2=0)
    (AS : h452UniformDeposit 4 67108864 A)
    (H : H452LeftLedgerInput 4 a A T
      (List.replicate j 3++[2,3,1,3,1,0,2,0,0,2,1,1,2,2]) f U)
    (Wide : ∀ (i : Nat) (I : i<A.length), j-2≤i → i≤j+13 →
       4*4^i+8589934595≤A[i]) :
    ∃ (h : Nat) (W : List Nat), 4294967296≤h ∧ W.length=j ∧
      (∀ w∈W, 3≤w) ∧ 4294967296≤W.head?.getD 0 ∧
      H452LeftLedgerUniform 8589934594 4 (2*h+2) (h452MixedUniformLeftSlots W T)
        [2,3,1,3,1,0,2,0,0,2,1,1,2,2] f U := by
  let Q : List Nat := [3,3,2,3,1,3,1,0,2,0,0,2,1,1,2,2]
  let l := j-2
  have E : List.replicate j 3++[2,3,1,3,1,0,2,0,0,2,1,1,2,2]=List.replicate l 3++Q := by
    have A (n : Nat) : List.replicate (n+2) 3=List.replicate n 3++[3,3] := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [show n+1+2=(n+2)+1 by omega]
        change (3::List.replicate (n+2) 3)=(3::List.replicate n 3)++[3,3]
        rw [ih]
        rfl
    rw [←show l+2=j by dsimp [l]; omega,A,List.append_assoc]
    rfl
  rw [E] at H
  have QL : Q.length=16 := rfl
  have L : l+Q.length≤A.length := by dsimp [l]; omega
  have B : ∀ (i : Nat) (I : i<Q.length),
    A[l+i]'(by omega)%2=1 ∧ 4*4^(l+i)+8589934594+1≤A[l+i]'(by omega) := by
    intro i I
    have B0 := h452UniformAll 4 67108864 A AS _ (List.getElem_mem (by omega : l+i<A.length))
    exact ⟨B0.1, Wide (l+i) (by omega) (by dsimp [l]; omega) (by dsimp [l]; omega)⟩
  have Dq : ∀ k∈Q, k≤3 := by decide
  obtain ⟨b,M,V,P,Exact,High⟩ :=
    h452WideInputLedgerLast l a 8589934594 f A Q T U L H Dq B
  have Dp : ∀ k∈List.replicate l 3, k≤3 := by
    intro i I
    have J := List.eq_of_mem_replicate I
    omega
  have Pref : h452UniformDeposit 4 67108864 (A.take (List.replicate l 3).length) :=
    h452UniformTake 4 67108864 A AS _
  have Left := h452InputLedgerUniformOnPrefix P (by decide) Dp Pref
  obtain ⟨h0,W0,HP,EQ,LW,WP,VE⟩ := h452UniformRepeatThreeSlotsDouble Left (by decide) BA OA
  change H452LeftLedgerUniform 8589934594 4 b V
    (3::3::[2,3,1,3,1,0,2,0,0,2,1,1,2,2]) f U at High
  cases High with
  | cons b0 B0 H0 =>
    have H0' : H452LeftLedgerUniform 8589934594 4 (2*b0) (tallChildSuffix b V 3)
        (3::[2,3,1,3,1,0,2,0,0,2,1,1,2,2]) f U := by simpa using H0
    cases H0' with
    | cons b1 B1 H1 =>
      have B0' : 4294967297≤b0 := by omega
      have B1' : 4294967297≤b1 := by omega
      let S := (b0-1)::h0::W0
      have E2 : 2*(b1-1)+2=2*b1 := by omega
      have E0 : 2*(b0-1)+2=2*b0 := by omega
      have E1 : 2*h0+2=b := EQ.symm
      refine ⟨b1-1,S,by omega,by simp [S,LW,l]; omega,?_,by change 4294967296≤b0-1; omega,?_⟩
      · intro w M
        simp only [S,List.mem_cons] at M
        rcases M with rfl|rfl|M
        · omega
        · omega
        · exact WP w M
      · rw [E2]
        simpa only [S,h452MixedUniformLeftSlots,List.foldr_cons,E0,E1,tallChildSuffix,
          VE,show (4*(4-3):Nat)=4 by decide,show ∀ x : Nat, 2*x+3-3=2*x by intro x; omega]
          using H1

#print axioms h452WideLeftControls
end BB6.H452
