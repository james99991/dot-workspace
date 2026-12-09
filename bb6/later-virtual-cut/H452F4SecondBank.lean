import H452F4FirstBank
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 4500000
set_option maxRecDepth 32768

def H452SecondBankGoal (n j x : Nat) (Pay : List Nat → Prop := fun _ => True) (Carry : (List (TokL × Nat)) → Nat → Prop := fun _ _ => True) : Prop :=
  ∃ (t a b p k v f h w : Nat) (T : List (TokL × Nat)), n≤t ∧
    39040273408*4^349-11132928=6*(k+1)+46 ∧
    2*a+1=8192*4^(j+360)-43805 ∧
    2*b+3=24576*4^(j+360)-208753 ∧
    2*(p+k)+7=229376*4^(j+360)-1577057 ∧
    100000000000*4^350-44642304≤24*k+2*v+203 ∧
    24*k+2*v+204=1048576*4^(j+360)-h452UpperEDebt ∧ H452ElevenTail h w T Pay Carry ∧
    MacroAt t
      ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*p+1)::
        (.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,2)::
        (.Z,0)::(.W,448*4^(j+360)+2*x-14522)::h452UpperCarry h w T,
        [(.Z,0),(.O,0),(.W,2*v+1),(.O,1),(.W,96*k+2*f+809)]⟩

private theorem h452SecondBankParameters
    (ra rb rc rd e f q : Nat)
    (AO : ra%2=1) (BO : rb%2=1) (CO : rc%2=1) (EO : e%2=1) (FO : f%2=1)
    (A : 1≤ra) (B : 3≤rb) (C : rd≤rc) (E : 4*rd+203≤e)
    (J : 1≤q) (K : rd=6*q+46) :
    ∃ (a b p k v h : Nat), rd=6*(k+1)+46 ∧ rd-1=6*k+51 ∧
      2*a+1=ra ∧ 2*b+3=rb ∧ 2*(p+k)+7=rc ∧ 24*k+2*v+203=e ∧ 2*h+1=f := by
  let k := q-1
  refine ⟨(ra-1)/2,(rb-3)/2,(rc-7)/2-k,k,(e-(24*k+203))/2,(f-1)/2,?_⟩
  dsimp only [k]
  omega

private theorem h452F4ALongConstant :
    ∃ q, 1≤q ∧ (39040273408:Nat)*4^349-11132928=6*q+46 := by
  refine ⟨(39040273408*4^349-11132974)/6,?_,?_⟩ <;> decide +kernel

theorem bH452SecondBankFromFirst {Pay : List Nat → Prop} {Carry : (List (TokL × Nat)) → Nat → Prop} (n j x : Nat) (H : H452FirstBankGoal n j x Pay Carry) :
    H452SecondBankGoal n j x Pay Carry := by
  obtain ⟨t,e,f,g,w,T,Tm,EO,FO,EL,EE,Shape,At⟩ := H
  let N := (4:Nat)^(j+360)
  have NS : (4:Nat)^360≤N := Nat.pow_le_pow_right (by decide) (by omega)
  have N0 : 1000000≤N := Nat.le_trans (by decide +kernel) NS
  let ra := 8192*N-43805
  let rb := 24576*N-208753
  let rc := 229376*N-1577057
  let rd := (39040273408:Nat)*4^349-11132928
  obtain ⟨q,J,K⟩ := h452F4ALongConstant
  have K0 : rd=6*q+46 := K
  have L1 : rc≥rd := by
    have H : (39040273408:Nat)*4^349 +1577057≤229376*4^360 := by decide +kernel
    dsimp only [rc,rd]
    omega
  have L2 : 4*rd+203≤e := by
    have H : 4*((39040273408:Nat)*4^349-11132928)+203≤100000000000*4^350-44642304 := by decide +kernel
    exact Nat.le_trans H EL
  obtain ⟨a,b,p,k,v,h,K1,K2,HA,HB,HP,HV,HF⟩ :=
    h452SecondBankParameters ra rb rc rd e f q (by dsimp only [ra]; omega)
      (by dsimp only [rb]; omega) (by dsimp only [rc]; omega) EO FO
      (by dsimp only [ra]; omega) (by dsimp only [rb]; omega) L1 L2 J K0
  have D1 : rd-1=39040273408*4^349-11132929 := by dsimp only [rd]
  let U := (.Z,0)::(.W,448*N+2*x-14522)::h452UpperCarry g w T
  have At0 : MacroAt t ⟨.mFL,(.O,0)::(.W,3)::U,
    [(.Z,0),(.O,0),(.W,2*a+1),(.O,1),(.W,2*b+3),(.O,1),(.W,2*(p+k)+7),
     (.O,1),(.W,11),(.O,1),(.W,6*k+51),(.O,1),(.W,24*k+2*v+203),(.O,1),(.W,2*h+1)]⟩ := by
    rw [HA,HB,HP,←K2,D1,HV,HF]
    exact At
  have C := bH452NormalizeFirstFourThroughSecondFour a b p k v h U At0
  exact ⟨_,a,b,p,k,v,h,g,w,T,Nat.le_trans Tm (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),K1,HA,HB,HP,HV ▸ EL,by rw [show 24*k+2*v+204=e+1 by omega,EE],Shape,C⟩

#print axioms bH452SecondBankFromFirst
end BB6.H452
