import H452NextTallRetired
import ThinNextStartup8
import H452F4RightDebit
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452NormalizeTallMarkedReadyTail
    (j p r : Nat) (A R S : List Nat) (L : A.length=j+1) (N : R≠[])
    (E : clockSweep (16*(4^j-1)) ((A++(16*4^A.length-25)::R).drop j)=
      (2*p+23)::39::(2*r+155)::S) :
    (2*r+155)::S=clockSweep (256*(4^j-1)) R := by
  obtain ⟨x,EX⟩ : ∃ x,A.drop j=[x] := List.length_eq_one_iff.mp
    (by simp only [List.length_drop,L]; omega)
  rw [List.drop_append_of_le_length (by omega),EX] at E
  let k := 16*(4^j-1)
  let m := 16*4^A.length-25
  change clockSweep k ([x,m]++R)=(2*p+23)::39::(2*r+155)::S at E
  rw [h452ClockSweepPrefix k [x,m] R N] at E
  have P := congrArg (List.drop 2) E
  have LX : (sweepOlderPrefix k [x,m]).length=2 := by rw [h452SweepOlderPrefixLength]; rfl
  rw [←LX,List.drop_left,LX] at P
  simp only [List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero] at P
  have K : k*4^2=256*(4^j-1) := by dsimp only [k]; omega
  rw [K] at P
  exact P.symm

theorem h452NormalizeTallMarkedReadyHead
    (j p r : Nat) (A R S : List Nat) (L : A.length=j+1)
    (E : clockSweep (16*(4^j-1)) ((A++(16*4^A.length-25)::R).drop j)=
      (2*p+23)::39::(2*r+155)::S) :
    2*p+23=A.getLast?.getD 0-16*(4^j-1) := by
  obtain ⟨x,EX⟩ : ∃ x,A.drop j=[x] := List.length_eq_one_iff.mp
    (by simp only [List.length_drop,L]; omega)
  have AL := congrArg List.getLast? EX
  simp only [List.getLast?_drop,show ¬A.length≤j by omega,ite_false,List.getLast?_singleton] at AL
  rw [List.drop_append_of_le_length (by omega),EX] at E
  have P := congrArg List.head? E
  change some (x-16*(4^j-1))=some (2*p+23) at P
  rw [AL,Option.getD_some]
  exact (Option.some.inj P).symm

theorem bH452NormalizeTallRunToFourWithHeadTail {n : Nat}
    (j a b : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (L : A.length=j+1) (LR : 2≤R.length) (HA : 1≤a) (HJ : 2≤j)
    (G : h452NormalizeTallHealth 16 (A++(16*4^A.length+9)::R))
    (H : MacroAt n ⟨.mBR,h452NormalizeTallFrame a b T,
      oddRelayFeed (A++(16*4^A.length-25)::R)⟩) :
    ∃ (t x y p r : Nat) (U : List (TokL × Nat)) (S : List Nat),
      t + 11*j + 72*4^(R.length+2)=72*4^(R.length+2+j) ∧
      S.length+1=R.length ∧ S≠[] ∧
      2*p+23=A.getLast?.getD 0-16*(4^j-1) ∧
      (2*r+7)::clockSweep 592 S=clockSweep 148 (clockSweep (256*(4^j-1)) R) ∧
      x=(h452TallPaidAt (A++(16*4^A.length-25)::R) (j-1)-21)/2 ∧
      y=(h452TallPaidAt (A++(16*4^A.length-25)::R) (j-2)-21)/2-1 ∧
      (∃ W : List Nat, W=(h452TallRetired j a b (A++(16*4^A.length-25)::R)).reverse ∧ W.length=j ∧ (0<j → W.getLast?=some (b+2)) ∧
        (.Z,0)::(.W,0)::U=h452NormalizeElevenLeft W ((.Z,0)::(.W,0)::T)) ∧
      MacroAt (n+t+2*coreCount (S.length+2)+coreCount (S.length+1)+coreCount S.length+59)
        ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+14)::(.Z,0)::(.W,2*x+7)::
          (.O,1)::(.W,0)::(.Z,0)::(.W,2*y+6)::(.Z,0)::(.W,0)::U,
          (.Z,0)::(.O,0)::(.W,2*r+7)::corePack (clockSweep 592 S)⟩ := by
  let V := A++(16*4^A.length-25)::R
  have LD : V.length=R.length+2+j := by simp only [V,List.length_append,List.length_cons,L]; omega
  have N : R≠[] := by intro E; simp [E] at LR
  have B := h452NormalizeTallRunToMarked j a A R L N HA G
  have E := h452NormalizeTallRunVector j a b V T B (by omega)
  have F := h452NormalizeTallRunClock j a b V T B
  obtain ⟨SL0,Shape⟩ := h452TallRetiredShape j a b V T B
  have C := bH452NormalizeTallRun j a b V T B H
  obtain ⟨p,r,S,SN,BR,RR⟩ := h452NormalizeTallMarkedReady j A R L LR G
  cases X_original : h452NormalizeTallRun j a b V T with
  | mk x P =>
    rcases P with ⟨y,W,U,t⟩
    rw [X_original] at E F C Shape
    change W=clockSweep (16*(4^j-1)) (V.drop j) at E
    rw [RR] at E
    rw [E,LD] at F
    rw [E] at C
    obtain ⟨S1,T1⟩ := F
    have SL : S.length+1=R.length := by simp only [List.length_cons] at S1; omega
    have EQ : ((2*p+23)::39::(2*r+155)::S).length=R.length+2 := by
      simp only [List.length_cons]
      omega
    rw [EQ] at T1
    have Tail := h452NormalizeTallMarkedReadyTail j p r A R S L N RR
    have X : (2*r+7)::clockSweep 592 S=clockSweep 148 (clockSweep (256*(4^j-1)) R) := by
      rw [←Tail]
      cases S with
      | nil => exact (SN rfl).elim
      | cons s S =>
        change (2*r+7)::clockSweep 592 (s::S)=((2*r+155)-148)::clockSweep (4*148) (s::S)
        rw [show 2*r+155-148=2*r+7 by omega]
    have Last : 0<j → (h452TallRetired j a b V).reverse.getLast?=some (b+2) := by
      intro J
      rw [List.getLast?_reverse]
      have BV : h452NormalizeTallRunBudget j a V := B
      cases j with
      | zero => omega
      | succ j =>
        cases E : V with
        | nil =>
          rw [E] at BV
          exact False.elim BV
        | cons p V' =>
          cases V' with
          | nil =>
            rw [E] at BV
            exact False.elim BV
          | cons q R' => rfl
    have Sh : ∃ W : List Nat, W=(h452TallRetired j a b V).reverse ∧ W.length=j ∧ (0<j → W.getLast?=some (b+2)) ∧
        (.Z,0)::(.W,0)::U=h452NormalizeElevenLeft W ((.Z,0)::(.W,0)::T) :=
      ⟨_,rfl,by simpa only [List.length_reverse] using SL0,Last,Shape⟩
    have CX : x=(h452TallPaidAt V (j-1)-21)/2 := by
      have BJ : h452NormalizeTallRunBudget ((j-1)+1) a V := by
        rwa [show j-1+1=j by omega]
      have P := h452TallRunFirstControl (j-1) a b V T BJ (by omega)
      rwa [show j-1+1=j by omega,X_original] at P
    have CY : y=(h452TallPaidAt V (j-2)-21)/2-1 := by
      have BJ : h452NormalizeTallRunBudget ((j-2)+2) a V := by
        rwa [show j-2+2=j by omega]
      have P := h452TallRunSecondControl (j-2) a b V T BJ (by omega)
      rwa [show j-2+2=j by omega,X_original] at P
    exact ⟨t,x,y,p,r,U,S,T1,SL,SN,h452NormalizeTallMarkedReadyHead j p r A R S L RR,X,CX,CY,Sh,bH452NormalizeMarkedExitToFour x y p r S U SN BR C⟩
#print axioms bH452NormalizeTallRunToFourWithHeadTail
end BB6.H452
