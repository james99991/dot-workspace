import F321HFOneSwitchReset
namespace BB6.F321
set_option maxHeartbeats 1500000

/-- After a first High block retain B=a+2 and S=(d+3)2^h+6m.
The additional Far block and last High block yield this two-switch
terminal equation. The guard checks remain essential. -/
theorem returnHighGateArithmetic (B S r P Q : Int)
    (H : 2*(B+S+r+P*((Q-1)*B-S))=B+S+r) :
    (2*P*(Q-1)+1)*B+r=(2*P-1)*S := by
  simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_assoc] at H ⊢
  omega

theorem returnHighGuardEquation (a d h m r : Nat)
    (H : ∀ j<h, highBlockGood a d j)
    (b v w : Nat)
    (B : b = a+d+h-((d+3)*2^h-3))
    (F : ∀ j<m, farBlockGood b ((d+3)*2^h-3) j)
    (V : v=(b+2)*4^m-2)
    (W : w=b+((d+3)*2^h-3)+6*m-v)
    (R : ∀ j<r, highBlockGood v w j)
    (G : ∃ k, run (h+m+r) (a,d)=some (k+1,k)) :
    let S := ((d+3:Nat)*2^h+6*m : Nat)
    let P := (2:Int)^r
    let Q := (4:Int)^m
    (2*P*(Q-1)+1)*(b+2)+r=(2*P-1)*S := by
  dsimp only
  let N := (d+3)*2^h
  let D := N-3
  have P₁ : 1≤(2:Nat)^h := Nat.pow_pos (by decide)
  have P₂ : 1≤(4:Nat)^m := Nat.pow_pos (by decide)
  have P₃ : 1≤(2:Nat)^r := Nat.pow_pos (by decide)
  have NN : 3≤N := by
    have X := Nat.mul_le_mul_left (d+3) P₁
    simp only [Nat.mul_one] at X
    dsimp [N]
    omega
  obtain ⟨HC,HR⟩ := highGuardBlock h a d H
  change D≤a+d+h at HC
  change run h (a,d)=some (a+d+h-D,D) at HR
  change b=a+d+h-D at B
  rw [←B] at HR
  obtain ⟨FC,FR⟩ := farGuardBlock m b D F
  change (b+2)*4^m-2≤b+D+6*m at FC
  change run m (b,D)=some ((b+2)*4^m-2,b+D+6*m-((b+2)*4^m-2)) at FR
  change w=b+D+6*m-v at W
  rw [←V,←W] at FR
  let Z := (w+3)*2^r-3
  obtain ⟨RC,RR⟩ := highGuardBlock r v w R
  change Z≤v+w+r at RC
  change run r (v,w)=some (v+w+r-Z,Z) at RR
  have End : run (h+m+r) (a,d)=some (v+w+r-Z,Z) := by
    rw [show h+m+r=h+(m+r) by omega,run_add_exact,HR]
    change run (m+r) (b,D)=_
    rw [run_add_exact,FR]
    exact RR
  obtain ⟨k,K⟩ := G
  have E := Option.some.inj (End.symm.trans K)
  have E1 := congrArg Prod.fst E
  have E2 := congrArg Prod.snd E
  change v+w+r-Z=k+1 at E1
  change Z=k at E2
  have J : (w+3)*2^r=Z+3 := by
    have Kt := Nat.mul_le_mul_left (w+3) P₃
    simp only [Nat.mul_one] at Kt
    dsimp [Z]
    omega
  have Vv : (b+2)*4^m=v+2 := by
    have Kt := Nat.mul_le_mul_left (b+2) P₂
    simp only [Nat.mul_one] at Kt
    omega
  have vd : v≤b+D+6*m := by omega
  have WD : v+w+5=b+2+(N+6*m) := by dsimp [D] at *; omega
  let S : Int := (N:Int)+6*(m:Int)
  let A : Int := (b:Int)+2
  let P : Int := (2:Int)^r
  let Q : Int := (4:Int)^m
  have Ai := congrArg (fun n : Nat => (n:Int)) Vv
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at Ai
  change A*Q=(v:Int)+2 at Ai
  have WDi := congrArg (fun n : Nat => (n:Int)) WD
  simp only [Int.natCast_add,Int.natCast_mul] at WDi
  change (v:Int)+(w:Int)+5=A+S at WDi
  have Wd : (w:Int)+3=A+S-A*Q := by omega
  have JI := congrArg (fun n : Nat => (n:Int)) J
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at JI
  change ((w:Int)+3)*P=(Z:Int)+3 at JI
  rw [Wd] at JI
  have Eeq : (Q-1)*A-S=-(A+S-A*Q) := by
    rw [Int.sub_mul,Int.one_mul,Int.mul_comm Q A]
    omega
  have PZ : P*((Q-1)*A-S) = -((Z:Int)+3) := by
    rw [Eeq,Int.mul_neg,Int.mul_comm P,JI]
  have Gt : v+w+r=2*Z+1 := by omega
  have Gti := congrArg (fun n : Nat => (n:Int)) Gt
  simp only [Int.natCast_add,Int.natCast_mul] at Gti
  change (v:Int)+(w:Int)+(r:Int)=2*(Z:Int)+1 at Gti
  change (2*P*(Q-1)+1)*A+r=(2*P-1)*((N+6*m:Nat):Int)
  rw [Int.natCast_add,Int.natCast_mul]
  change (2*P*(Q-1)+1)*A+r=(2*P-1)*S
  apply returnHighGateArithmetic
  omega

#print axioms returnHighGuardEquation
end BB6.F321
