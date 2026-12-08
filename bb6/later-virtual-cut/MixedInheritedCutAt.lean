import MixedCutPinnedRails
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452NormalizeWritesLength (a b c d : Nat) (W : List Nat) :
    (h452Normalize33Writes a b c d W).length=W.length := by
  induction W generalizing a b c d with
  | nil => rfl
  | cons h W ih => simp only [h452Normalize33Writes,List.length_cons,ih]

theorem h452Normalize33WriteAtTail (a b c d : Nat) (W : List Nat) (i : Nat) (I : i+4<W.length) :
    (h452Normalize33Writes a b c d W)[i+4]'(by rwa [h452NormalizeWritesLength])=
      2*(W[i]'(by omega)-2)+1 := by
  induction i generalizing a b c d W with
  | zero =>
    cases W with
    | nil => simp at I
    | cons h W =>
      cases W with
      | nil => simp at I
      | cons h' W =>
        cases W with
        | nil => simp at I
        | cons h'' W =>
          cases W with
          | nil => simp at I
          | cons h''' W =>
            cases W with
            | nil => simp at I
            | cons h'''' W => rfl
  | succ i ih =>
    cases W with
    | nil => simp at I
    | cons h W =>
      have T := ih (b-1) c (d-1) h W (by simp only [List.length_cons] at I; omega)
      simpa only [h452Normalize33Writes,show (i+1)+4=(i+4)+1 by omega,List.getElem_cons_succ] using T

private theorem depositSweepEq (k : Nat) (V : List Nat) :
    dTwoFloorDepositSweep k V=sweepOlderPrefix k V := by
  induction V generalizing k with
  | nil => rfl
  | cons h V ih =>
    simp only [dTwoFloorDepositSweep,sweepOlderPrefix,ih]

theorem h452FirstPeelWordAt (V W : List Nat) (u i : Nat) (I : i+3<V.length)
    (Def : W=((dTwoFloorDepositSweep 16 V).reverse.drop 3).map (fun n => (n-1)/2)++[u-2,0]) :
    W[i]'(by rw [Def]; simp only [List.length_append,List.length_map,List.length_drop,List.length_reverse,depositSweepEq,h452SweepOlderPrefixLength,List.length_cons,List.length_nil]; omega)
      = (V[V.length-4-i]'(by omega)-16*4^(V.length-4-i)-1)/2 := by
  subst W
  have B : i<(((dTwoFloorDepositSweep 16 V).reverse.drop 3).map (fun n => (n-1)/2)).length := by
    simp only [List.length_map,List.length_drop,List.length_reverse,depositSweepEq,h452SweepOlderPrefixLength]
    omega
  rw [List.getElem_append_left B,List.getElem_map,List.getElem_drop,List.getElem_reverse]
  simp only [depositSweepEq,h452SweepOlderPrefixLength]
  have F : V.length-1-(3+i)=V.length-4-i := by omega
  simp only [F]
  rw [h452SweepOlderPrefixAt 16 V (V.length-4-i) (by omega)]

def h452NormalizeCutWrites (a b c d : Nat) (W : List Nat) : List Nat :=
    (h452Normalize33Writes a b c d (W++[0])).drop 1

def h452NormalizeCutOld (y a b c d : Nat) (W : List Nat) : List Nat :=
    (2*y+7)::sweepOlderPrefix 44 (h452Normalize33Age 0 (h452NormalizeCutWrites a b c d W).reverse)

theorem h452NormalizeCutWritesLength (a b c d : Nat) (W : List Nat) :
    (h452NormalizeCutWrites a b c d W).length=W.length := by
  simp [h452NormalizeCutWrites,h452NormalizeWritesLength]

theorem h452NormalizeCutOldLength (y a b c d : Nat) (W : List Nat) :
    (h452NormalizeCutOld y a b c d W).length=W.length+1 := by
  simp only [h452NormalizeCutOld,List.length_cons,h452SweepOlderPrefixLength,h452NormalizeAgeLength,
    List.length_reverse,h452NormalizeCutWritesLength]

private theorem h452ConsGetStep (a : Nat) (A : List Nat) (i : Nat)
    (I0 : 1≤i) (I : i<(a::A).length) :
    (a::A)[i] = A[i-1]'(by simp only [List.length_cons] at I; omega) := by
  cases i with
  | zero => omega
  | succ i => rfl

theorem h452InheritedCutAt (y a b c d u : Nat) (V W : List Nat) (i : Nat)
    (Len : V.length=W.length+1) (I0 : 1≤i) (I1 : i+4≤V.length)
    (Def : W=((dTwoFloorDepositSweep 16 V).reverse.drop 3).map (fun n => (n-1)/2)++[u-2,0])
    (P : V[i]'(by omega)%2=1) (Pay : 32*4^i+1≤V[i]'(by omega)) :
    (h452NormalizeCutOld y a b c d W)[i]'(by rw [h452NormalizeCutOldLength,←Len]; omega)=
      V[i]'(by omega)-28*4^i := by
  let S := h452NormalizeCutWrites a b c d W
  have SS : S.length=W.length := h452NormalizeCutWritesLength a b c d W
  let k := V.length-4-i
  have K : k+3<V.length := by dsimp [k]; omega
  have WK := h452FirstPeelWordAt V W u k K Def
  have KI : k<W.length := by omega
  have WK' : W[k]= (V[i]'(by omega)-16*4^i-1)/2 := by
    have F : V.length-4-k=i := by dsimp [k]; omega
    simpa only [F] using WK
  have WI : k+4<(W++[0]).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    dsimp [k]
    omega
  have QW := h452Normalize33WriteAtTail a b c d (W++[0]) k WI
  rw [List.getElem_append_left KI] at QW
  have I : i-1<S.reverse.length := by simp only [List.length_reverse,SS]; omega
  have ES : S.reverse[i-1]=2*(W[k]-2)+1 := by
    rw [List.getElem_reverse]
    change (h452NormalizeCutWrites a b c d W)[S.length-1-(i-1)]'(by rw [h452NormalizeCutWritesLength]; omega) = _
    simp only [h452NormalizeCutWrites,List.getElem_drop]
    have F : 1+(S.length-1-(i-1))=k+4 := by dsimp [k]; omega
    simpa only [F] using QW
  have Ei : i=(i-1)+1 := by omega
  unfold h452NormalizeCutOld
  rw [h452ConsGetStep _ _ i I0]
  rw [h452SweepOlderPrefixAt 44 _ (i-1) (by rw [h452NormalizeAgeLength]; exact I)]
  rw [h452NormalizeAgeAt 0 _ (i-1) I,Nat.zero_add,ES,WK']
  have A0 := h452Normalize33ReserveClosed (i-1)
  have BP : 4^i=4*4^(i-1) := by
    have E1 := congrArg (fun k : Nat => (4:Nat)^k) Ei
    rw [Nat.pow_succ] at E1
    exact E1.trans (Nat.mul_comm _ _)
  have Odd : (16*(4:Nat)^i)%2=0 := by omega
  have N : 1≤(4:Nat)^(i-1) := Nat.one_le_pow _ _ (by decide)
  omega

#print axioms h452InheritedCutAt
end BB6.H452
