import MixedCutLastThreeStrip
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452CalibratedCutLastThreeStripDouble (j y a : Nat) (W : List Nat)
    (L : W.length=j+365) :
    let N := 4^(j+360)
    let C := 76250534*4^348
    let b := 8192*N+128*C+1391619
    let c := 116736*N+32*C-440626
    let d := 12800*N+8*C-17401
    let V := h452NormalizeCutOld y a b c d W
    ∀ (i : Nat) (I : i<V.length), j+363≤i →
      V[i]%2=1 ∧ (4*4^(j+14)+268435456)*4^(i-(j+14))+1≤V[i] := by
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
    have K0 : 268435456*(4:Nat)^349≤(4:Nat)^360*1280 := by decide +kernel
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
    have K0 : 268435456*(4:Nat)^350≤(4:Nat)^360*1280 := by decide +kernel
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
    have K0 : 268435456*(4:Nat)^351≤256*(76250534*(4:Nat)^348) := by decide +kernel
    omega

#print axioms h452CalibratedCutLastThreeStripDouble
end BB6.H452
