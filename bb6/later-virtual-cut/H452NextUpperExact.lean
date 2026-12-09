import H452NextUpperJoin
import H452NextUpperArithmetic
import H452F4PhysicalBank
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 5500000
set_option maxRecDepth 65536

def H452ElevenGoal (n j x : Nat) (Pay : List Nat → Prop := fun _ => True) (Carry : (List (TokL × Nat)) → Nat → Prop := fun _ _ => True) : Prop :=
  let Q : Nat := 4^(j+360)
  let N := 1024*Q
  let J := h452FirstALongJ
  let C := 224*N-1577056
  let D := 448*Q+2*x-14522+1
  let E := 1024*N-h452UpperEDebt
  let z := (61*N-383604-J)/3
  let K := D-5-2*(N-8700)-2*z
  let M := E-4*C-16*J-168
  ∃ (t h w F : Nat) (T : List (TokL × Nat)), n≤t ∧ 6≤K ∧ 42≤M ∧ 2≤F ∧
    3*K+521*N/4=3*(1216*Q+2*x-1)+2*J+775833 ∧ H452ElevenTail h w T Pay Carry ∧
    (K%2=0 ∧ M%2=0 ∧ F%2=0 ∧ 102*N-168≤M) ∧
    MacroAt (t+(64512*N-576*J-454189980))
      ⟨.mBR,(.O,0)::(.W,w)::T,
        [(.O,0),(.Z,0),(.O,0),(.Z,0),(.W,2*h+6),(.O,1),(.W,K-5),
         (.O,1),(.W,M-41),(.O,1),(.W,F+16*C+64*J+831)]⟩

theorem bH452SecondBankToEleven {Pay : List Nat → Prop} {Carry : (List (TokL × Nat)) → Nat → Prop} (n j x : Nat) (JJ : 1≤j)
    (Head : 1045*(1024*4^(j+360))/8≤3*(1216*4^(j+360)+2*x-1)+775823)
    (At : H452SecondBankGoal n j x Pay Carry) :
    H452ElevenGoal n j x Pay Carry := by
  obtain ⟨t,a,b,p,k,v,f,h,w,T,Nt,EK,EA,EB,EC,_,EE,Shape,H0⟩ := At
  let Q : Nat := 4^(j+360)
  let N := 1024*Q
  let J := h452FirstALongJ
  let A := 8*N-43804
  let B := 24*N-208752
  let C := 224*N-1577056
  let D := 448*Q+2*x-14522+1
  let E := 1024*N-h452UpperEDebt
  let F := 2*f+2
  let G := 2*h+8
  let q := N-8700
  let m := N+4192
  let z := (61*N-383604-J)/3
  have KJ : k+1=J := by have H := h452FirstALongJSpec.1; omega
  have Qb : 1000000≤Q :=
    Nat.le_trans (by decide +kernel : 1000000≤4^360) (Nat.pow_le_pow_right (by decide) (by omega))
  have NB : 1000000≤N := by dsimp only [N]; omega
  have NM : N%3=1 := by
    change (1024*(4:Nat)^(j+360))%3=1
    rw [Nat.mul_mod,h452PowFourModThree]
  obtain ⟨JB,GB⟩ := h452UpperFixedDebts j JJ
  change 16*J≤7*N at JB
  change h452UpperEDebt≤19*N at GB
  obtain ⟨A0,B0,C0,Time⟩ := h452UpperClosedCounts N J NB h452FirstALongJSpec.2 NM JB
  change A=2*m+6*q+12 at A0
  change B=24*q+48 at B0
  change C=6*z+200+2*J+96*q+6*m at C0
  change 59748+27648*q+1728*m+1728*z=64512*N-576*J-454189980 at Time
  have Z0 : 3*z=61*N-383604-J := by
    have H := C0
    dsimp only [C,q,m] at H
    omega
  obtain ⟨DP,DL,DK⟩ := h452UpperLeftPaysFromOrdinary Q x J q z (by omega) (by exact JB) rfl Z0 Head
  obtain ⟨EL,EM⟩ := h452UpperRightPaysExact N C J E NB rfl JB GB rfl
  change 2*a+1=8192*Q-43805 at EA
  change 2*b+3=24576*Q-208753 at EB
  change 2*(p+k)+7=229376*Q-1577057 at EC
  have E0 : 24*k+2*v+204=E := by
    change 24*k+2*v+204=1048576*Q-h452UpperEDebt at EE
    simpa only [E,N,←Nat.mul_assoc,Nat.reduceMul] using EE
  have WA : A-1=2*a+1 := by
    calc
      _ = 8192*Q-43805 := by simp only [A,N,←Nat.mul_assoc,Nat.reduceMul,Nat.sub_sub,Nat.reduceAdd]
      _ = _ := EA.symm
  have WB : B-3=2*b+1 := by
    have H : B-3=(2*b+3)-2 := by rw [EB]; simp only [B,N,←Nat.mul_assoc,Nat.reduceMul,Nat.sub_sub,Nat.reduceAdd]
    rw [H]
    omega
  have WC : C-2*(k+1)-5=2*p+1 := by dsimp only [C,N]; omega
  have WE : E-24*(k+1)-179=2*v+1 := by omega
  have WF : F+96*(k+1)+711=96*k+2*f+809 := by dsimp only [F]; omega
  have At1 : MacroAt t
      ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,C-2*(k+1)-5)::
        (.O,1)::(.W,0)::(.Z,0)::(.W,B-3)::(.O,1)::(.W,A-1)::(.O,1)::(.W,2)::
        (.Z,0)::(.W,D-1)::(.Z,0)::(.W,G-1)::(.O,1)::(.W,0)::(.Z,0)::(.W,w)::T,
        [(.Z,0),(.O,0),(.W,E-24*(k+1)-179),(.O,1),(.W,F+96*(k+1)+711)]⟩ := by
    rw [WA,WB,WC,WE,WF]
    simpa only [D,G,h452UpperCarry,Nat.add_sub_cancel,show ∀ h : Nat, 2*h+8-1=2*h+7 by intro x; omega] using H0
  have Run := bH452JoinUpperToEleven A B C D E F G k q m z w T A0 B0 (by rw [KJ]; exact C0)
    ⟨DP,by omega,by dsimp only [F]; omega,by dsimp only [G]; omega⟩
    ⟨DL,by rw [KJ]; exact EL,by dsimp only [F]; omega,by dsimp only [G]; omega,by dsimp only [m]; omega⟩ At1
  have DE : h452UpperEDebt%2=0 := by decide +kernel
  have EO : E%2=0 := by dsimp only [E]; omega
  have F0 : F%2=0 := by dsimp only [F]; omega
  refine ⟨t,h,w,F,T,Nt,by omega,by omega,by dsimp only [F]; omega,DK,Shape,
    ⟨by omega,by omega,F0,EM⟩,?_⟩
  have ETime : t+59748+27648*q+1728*m+1728*z=t+(64512*N-576*J-454189980) := by
    simpa only [Nat.add_assoc] using congrArg (fun t' : Nat => t+t') Time
  rw [ETime] at Run
  simpa only [KJ,G,show ∀ h : Nat, 2*h+8-2=2*h+6 by intro x; omega,
    show ∀ v : Nat, v+672+159=v+831 by intro x; omega] using Run

#print axioms bH452SecondBankToEleven
end BB6.H452
