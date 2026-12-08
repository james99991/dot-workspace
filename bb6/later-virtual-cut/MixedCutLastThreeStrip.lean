import MixedInheritedCutAt
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem getConsAfter (a : Nat) (A : List Nat) (i : Nat)
    (I0 : 1≤i) (I : i<(a::A).length) :
    (a::A)[i] = A[i-1]'(by simp only [List.length_cons] at I; omega) := by
  cases i with
  | zero => omega
  | succ i => rfl

theorem h452NormalizeCutAtRaw (y a b c d : Nat) (W : List Nat) (i : Nat)
    (I0 : 1≤i) (I : i<(h452NormalizeCutOld y a b c d W).length) :
    (h452NormalizeCutOld y a b c d W)[i]=
      (h452Normalize33Writes a b c d (W++[0]))[W.length+1-i]'(by
        rw [h452NormalizeWritesLength,List.length_append]
        simp only [List.length_cons,List.length_nil]
        omega)-(48*4^(i-1)-4) := by
  let S := h452NormalizeCutWrites a b c d W
  have SS : S.length=W.length := h452NormalizeCutWritesLength a b c d W
  have IW : i<W.length+1 := by simpa only [h452NormalizeCutOldLength] using I
  have IL : i-1<S.reverse.length := by
    rw [h452NormalizeCutOldLength] at I
    rw [List.length_reverse,SS]
    omega
  have Layout : h452NormalizeCutOld y a b c d W=
      (2*y+7)::sweepOlderPrefix 44 (h452Normalize33Age 0 S.reverse) := rfl
  rw [List.getElem_of_eq Layout I]
  rw [getConsAfter (2*y+7) (sweepOlderPrefix 44 (h452Normalize33Age 0 S.reverse)) i I0 (by simpa only [←Layout] using I)]
  rw [h452SweepOlderPrefixAt 44 _ (i-1) (by rwa [h452NormalizeAgeLength])]
  rw [h452NormalizeAgeAt 0 _ (i-1) IL,Nat.zero_add,List.getElem_reverse]
  have F : S.length-1-(i-1)=W.length-i := by
    rw [h452NormalizeCutOldLength] at I
    omega
  have E : S[S.length-1-(i-1)]'(by rw [SS]; omega)=
      (h452Normalize33Writes a b c d (W++[0]))[W.length+1-i]'(by
        rw [h452NormalizeWritesLength,List.length_append]
        simp only [List.length_cons,List.length_nil]
        omega) := by
    let X := h452Normalize33Writes a b c d (W++[0])
    have ES : S=X.drop 1 := rfl
    have IK : S.length-1-(i-1)<S.length := by rw [SS]; omega
    have IK' : S.length-1-(i-1)<(X.drop 1).length := by simpa only [←ES] using IK
    have K : 1+(S.length-1-(i-1))=W.length+1-i := by omega
    change S[S.length-1-(i-1)] = X[W.length+1-i]'(by dsimp only [X]; rw [h452NormalizeWritesLength,List.length_append]; simp only [List.length_cons,List.length_nil]; omega)
    calc
      _ = (X.drop 1)[S.length-1-(i-1)] := List.getElem_of_eq ES IK
      _ = _ := by simp only [List.getElem_drop,K]
  rw [E]
  have K := h452Normalize33ReserveClosed (i-1)
  have P : 1≤(4:Nat)^(i-1) := Nat.one_le_pow _ _ (by decide)
  omega

theorem h452NormalizeEarlyWrites (a b c d : Nat) (W : List Nat) (L : 4≤W.length) :
    let V := h452Normalize33Writes a b c d W
    V[1]'(by rw [h452NormalizeWritesLength];omega)=2*(b-1)+1 ∧
    V[2]'(by rw [h452NormalizeWritesLength];omega)=2*(c-1)+1 ∧
    V[3]'(by rw [h452NormalizeWritesLength];omega)=2*(d-2)+1 := by
  cases W with
  | nil => simp at L
  | cons h W =>
    cases W with
    | nil => simp at L
    | cons h' W =>
      cases W with
      | nil => simp at L
      | cons h'' W =>
        cases W with
        | nil => simp at L
        | cons h''' W =>
          exact ⟨rfl,rfl,by simp [h452Normalize33Writes,Nat.sub_sub]⟩

theorem h452CalibratedCutLastThreeStrip (j y a : Nat) (W : List Nat)
    (L : W.length=j+365) :
    let N := 4^(j+360)
    let C := 76250534*4^348
    let b := 8192*N+128*C+1391619
    let c := 116736*N+32*C-440626
    let d := 12800*N+8*C-17401
    let V := h452NormalizeCutOld y a b c d W
    ∀ (i : Nat) (I : i<V.length), j+363≤i →
      V[i]%2=1 ∧ (4*4^(j+14)+134217728)*4^(i-(j+14))+1≤V[i] := by
  intro N C b c d V i I J
  have LN : V.length=j+366 := by dsimp only [V]; rw [h452NormalizeCutOldLength,L]
  have Z : i=j+363 ∨ i=j+364 ∨ i=j+365 := by omega
  have Q := h452NormalizeCutAtRaw y a b c d W i (by omega) I
  have W4 : 4≤(W++[0]).length := by simp only [List.length_append,L,List.length_cons,List.length_nil]; omega
  have E := h452NormalizeEarlyWrites a b c d (W++[0]) W4
  have P : 1≤(4:Nat)^(j+360) := Nat.one_le_pow _ _ (by decide)
  have N0 : (4:Nat)^360≤N := Nat.pow_le_pow_right (by decide) (by omega)
  rcases Z with rfl|rfl|rfl
  · have K : W.length+1-(j+363)=3 := by omega
    have H : j+363-1=j+362 := by omega
    have F : j+363-(j+14)=349 := by omega
    simp only [K,E.2.2,H] at Q
    rw [Q,F]
    have T : (4:Nat)^(j+362)=16*N := by dsimp only [N]; rw [show j+362=(j+360)+2 by omega,Nat.pow_add,show (4:Nat)^2=16 by decide,Nat.mul_comm]
    have J0 : (4:Nat)^(j+14)*4^349=64*N := by dsimp only [N]; rw [←Nat.pow_add,show j+14+349=(j+360)+3 by omega,Nat.pow_add,show (4:Nat)^3=64 by decide,Nat.mul_comm]
    rw [T]
    rw [Nat.add_mul,Nat.mul_assoc,J0]
    dsimp only [d]
    have K0 : 134217728*(4:Nat)^349≤(4:Nat)^360*1280 := by decide +kernel
    omega
  · have K : W.length+1-(j+364)=2 := by omega
    have H : j+364-1=j+363 := by omega
    have F : j+364-(j+14)=350 := by omega
    simp only [K,E.2.1,H] at Q
    rw [Q,F]
    have T : (4:Nat)^(j+363)=64*N := by dsimp only [N]; rw [show j+363=(j+360)+3 by omega,Nat.pow_add,show (4:Nat)^3=64 by decide,Nat.mul_comm]
    have J0 : (4:Nat)^(j+14)*4^350=256*N := by dsimp only [N]; rw [←Nat.pow_add,show j+14+350=(j+360)+4 by omega,Nat.pow_add,show (4:Nat)^4=256 by decide,Nat.mul_comm]
    rw [T]
    rw [Nat.add_mul,Nat.mul_assoc,J0]
    dsimp only [c]
    have K0 : 134217728*(4:Nat)^350≤(4:Nat)^360*1280 := by decide +kernel
    omega
  · have K : W.length+1-(j+365)=1 := by omega
    have H : j+365-1=j+364 := by omega
    have F : j+365-(j+14)=351 := by omega
    simp only [K,E.1,H] at Q
    rw [Q,F]
    have T : (4:Nat)^(j+364)=256*N := by dsimp only [N]; rw [show j+364=(j+360)+4 by omega,Nat.pow_add,show (4:Nat)^4=256 by decide,Nat.mul_comm]
    have J0 : (4:Nat)^(j+14)*4^351=1024*N := by dsimp only [N]; rw [←Nat.pow_add,show j+14+351=(j+360)+5 by omega,Nat.pow_add,show (4:Nat)^5=1024 by decide,Nat.mul_comm]
    rw [T]
    rw [Nat.add_mul,Nat.mul_assoc,J0]
    dsimp only [b,C]
    have K0 : 134217728*(4:Nat)^351≤256*(76250534*(4:Nat)^348) := by decide +kernel
    omega

#print axioms h452CalibratedCutLastThreeStrip
end BB6.H452
