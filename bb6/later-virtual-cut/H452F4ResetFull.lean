import H452F4ExactLeftRail
import H452QuarterResetFirst
import ThinStartupTailAffine
import ThinBroadHealth
import MixedResetPeelRailDoubleMargin
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 4500000
set_option maxRecDepth 65536
section
theorem bH452QuarterResetToF4CalibratedPeel {n : Nat} {G : Prop}
    (j m a p q f u b0 b1 b2 b3 ee x0 : Nat) (U P Q : List Nat)
    (W : 3*m+76250530=136*4^(j+14)) (LU : U.length=j+361) (LP : P.length=j+12)
    (Real : (peelDonors p q (b0::b1::b2::b3::U)).reverse=P++(m-44*4^(j+14)-3)::Q)
    (PRaw : h452UniformDeposit 192 ee P)
    (QRaw : dTwoFloorDepositBudget (64*4^(j+13)-28) Q)
    (A0 : 2*a+3=64*4^(b0::b1::b2::b3::U).length+2783241)
    (P0 : 2*p+3=61440*4^U.length-881249)
    (Q0 : 2*q+3=7168*4^U.length-34801)
    (B0 : 2*b0+3=2304*4^U.length-317)
    (B1 : 2*b1+3=64*4^U.length-25)
    (End : peelEnd p q (b0::b1::b2::b3::U)=(f,u+1)) (EL : ee≤67108864) (EM : 2≤ee) (F0 : 24≤f) (F : 46+ee≤2*f) (UP : 4≤u) (Ju : 17≤j)
    (Q347 : Q[347]?.getD 0=512*4^(j+360)+2*x0+1)
    (Q349 : Q[349]?.getD 0=9216*4^(j+360)-319)
    (Broad : G → ∀ (k : Nat) (I : k<Q.length), 4≤k → k≤347 → 64*4^(j+13+k)+7≤Q[k])
    (PW : ∀ (i : Nat) (I : i<P.length), 11≤i → 256*4^i-1≤P[i])
    (QW : ∀ (r : Nat) (I : r<Q.length), r≤3 → 128*4^(j+13+r)-1≤Q[r])
    (H : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
         peelLeft [(.Z,1),(.W,1),(.O,1)] (b0::b1::b2::b3::U),[(.O,0)]⟩) :
    let N := 4^(j+360)
    let C := 76250534*4^348
    ∃ (t : Nat) (cS : List Nat), n≤t ∧ cS.length=j+367 ∧
      ClockBudget (32*4^(j+14)+268435456) (cS.drop (j+14)) ∧
      ClockBudget 32 cS ∧ h452UniformDeposit 32 ee (cS.take (cS.length-1)) ∧ 35≤cS.head?.getD 0 ∧
      (h452FirstPeelLayout u cS).take 5 =
        [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
         233472*N+64*C-881249,25600*N+16*C-34801] ∧
      (cS.drop (j+361)).head?.getD 0=128*N+C-25 ∧
      (cS.drop (j+360)).head?.getD 0=480*4^(j+360)+76250534*4^347+2*x0+3 ∧
      (cS.drop (j+362)).head?.getD 0=8704*4^(j+360)+76250534*4^349-317 ∧
      (G → ∀ r : Nat, 4≤r → r≤347 →
        32*4^(j+13+r)+76250534*4^r+9≤(cS.drop (j+13+r)).head?.getD 0) ∧
      (∀ i : Nat, j-2≤i → i≤j+16 → 32*4^i+8589934595≤(cS.drop i).head?.getD 0) ∧
      (∀ w∈h452FirstPeelLayout u cS, w%2=1) ∧
      (cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
        ((debitPrefix (16*4^(j+13)-2) Q)++[48*4^(j+365)+2783241,64*4^(j+365)+1])).drop 2) ∧
      (∀ q : Nat, 1≤q → q<j → cS[q]?.getD 0=P[q-1]?.getD 0-(16*4^q-2)) ∧
      (∀ i : Nat, i<13 → P[j+i-1]?.getD 0-(16*4^(j+i)-2)≤cS[j+i]?.getD 0) ∧
      (∀ r : Nat, r<2 → Q[r]?.getD 0-32*4^(j+13+r)≤cS[j+13+r]?.getD 0) ∧
      cS.head?.getD 0=2*f-13 ∧
      MacroAt t ⟨.mBR,passWidthStack (h452FirstPeelLayout u cS)
        [(.W,1),(.O,1)],[(.O,0)]⟩ := by
  let U' := b0::b1::b2::b3::U
  have LU' : U'.length=j+365 := by simp only [U',List.length_cons,LU]
  obtain ⟨t,cS,Pos,Anc,Lower,B32,New,Top,Full,Odd,NewRead,Fresh,OlderRead,HeadRead,At⟩ := bH452QuarterResetThroughPeel
    j m a p q f u ee U' P Q W LU' LP Real PRaw QRaw A0 End EL EM F0 F UP Ju PW QW H
  obtain ⟨B,LB,YS⟩ := h452FirstCutOlderDepositSuffix j p q b0 b1 b2 b3
    (m-44*4^(j+14)-3) U P Q LU LP Real P0 Q0 B0 B1
  have Old := Anc
  rw [YS] at Anc
  have Head := h452FirstPeelFullHeadFromResetTail j u B cS LB Anc
  have Len : cS.length=j+367 := by
    have H := congrArg List.length Anc
    simp only [List.length_drop,clockSweep_length,List.length_append,LB,List.length_cons,List.length_nil] at H
    omega
  have H5 := congrArg (List.take 5) Head
  rw [List.take_take] at H5
  have LQ : Q.length=352 := by
    have H := congrArg List.length Real
    simp only [List.length_reverse,peelDonors_length,List.length_append,List.length_cons,LU,LP] at H
    omega
  have D := h452OldPeelStripTailBudgetDouble j P Q LP LQ (by omega)
  have E : ClockBudget (32*4^(j+15)+1073741824) (cS.drop (j+15)) := by
    rw [Old]
    exact D QRaw
  have Dc : ClockBudget (32*4^(j+15)+1073741824) (cS.drop (j+15)) := E
  have E' : ClockBudget (32*4^(j+15)+1073741824) (cS.drop (j+15)) := Dc
  have Extra := h452PeelUniformMerge 32 ee (j+15) 1073741824 cS (by omega) (by omega) New E'
  let k := 32*4^(j+14)+268435456
  have Cut : ClockBudget k (cS.drop (j+14)) := by
    have X : cS.drop (j+15)=(cS.drop (j+14)).drop 1 := by rw [List.drop_drop]
    cases C : cS.drop (j+14) with
    | nil =>
      rw [C,List.drop_nil] at X
      rw [X] at E
      exact False.elim E
    | cons h R =>
      have NR : R≠[] := by
        intro Z
        rw [C,Z] at X
        rw [X] at E
        exact E
      have O : h%2=1 := by
        apply h452BudgetAllOdd 32 cS B32 h
        apply List.mem_of_mem_drop
        rw [C]
        simp
      have H : k+1≤h := by simpa only [C,List.head?_cons,Option.getD_some,k] using Lower
      have N : ClockBudget (4*k) R := by
        have K : 4*k=32*4^(j+15)+1073741824 := by
          have J : (4:Nat)^(j+15)=4*4^(j+14) :=
            (Nat.pow_succ 4 (j+14)).trans (Nat.mul_comm _ _)
          have D : (4:Nat)*268435456=1073741824 := by decide
          dsimp only [k]
          rw [Nat.mul_add,D,J,show (4:Nat)*(32*4^(j+14))=32*(4*4^(j+14)) by ac_rfl]
        have Dq : cS.drop (j+15)=R := by simpa only [C,List.drop_succ_cons,List.drop_zero] using X
        have V : ClockBudget (32*4^(j+15)+1073741824) R :=
          Eq.mp (congrArg (fun A => ClockBudget (32*4^(j+15)+1073741824) A) Dq) E
        exact Eq.mpr (congrArg (fun b => ClockBudget b R) K) V
      cases R with
      | nil => exact False.elim (NR rfl)
      | cons h' R => exact ⟨O,H,N⟩
  have Rail := h452CalibratedFifthLastExact j B cS LB Anc
  have EC : 6+4*peelCharge 14 P.length=16*4^(j+13)-2 := by
    rw [peelCharge_formula,LP,(Nat.pow_succ 4 (j+12))]
    have N0 : 1≤(4:Nat)^(j+12) := Nat.one_le_pow _ _ (by decide)
    omega
  have Ewide : G → ∀ r : Nat, 4≤r → r≤347 →
      32*4^(j+13+r)+76250534*4^r+9≤(cS.drop (j+13+r)).head?.getD 0 := by
    intro Go
    rw [EC] at Old
    exact h452CalibratedOlderStartupMargins j Q cS _ LQ (by simp) Old (Broad Go)
  have Anc' := Old
  rw [EC] at Anc'
  have Qx : Q[349]'(by omega)=9216*4^(j+360)-319 := by
    simpa only [List.getElem?_eq_getElem (by omega : 349<Q.length),Option.getD_some] using Q349
  have P4 := h452CalibratedFixedStartupFour j Q cS _ LQ (by simp) Anc' Qx
  have QxL : Q[347]'(by omega)=512*4^(j+360)+2*x0+1 := by
    simpa only [List.getElem?_eq_getElem (by omega : 347<Q.length),Option.getD_some] using Q347
  have PL := h452CalibratedF4LeftRail j x0 Q cS _ LQ (by simp) Anc' QxL
  exact ⟨t,cS,Pos,Len,Cut,B32,Extra,Top,H5,Rail,PL,P4,Ewide,Full,Odd,Anc',NewRead,Fresh,OlderRead,HeadRead,At⟩

#print axioms bH452QuarterResetToF4CalibratedPeel
end
end BB6.H452
