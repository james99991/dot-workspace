import ShallowD2Caps
namespace BB6.H452
set_option exponentiation.threshold 4096
private theorem dTwoLaterDebitPrefixLength (j : Nat) (A : List Nat) :
    (debitPrefix j A).length=A.length := by
  induction A generalizing j with
  | nil => rfl
  | cons a A ih => simp only [debitPrefix,List.length_cons,ih]

section
/-- The remaining leading normalization coefficients depend only on
these four further inherited rails. The rest of the tape stays
opaque while the first seven coordinates are identified exactly. -/
theorem h452FirstPeelLayoutTakeSeven (u x y z r s t : Nat) (V : List Nat)
    (HY : y%2=1 ∧ 3≤y) (HZ : z%2=1 ∧ 3≤z)
    (HR : r%2=1 ∧ 3≤r) (HS : s%2=1 ∧ 3≤s) (HT : t%2=1 ∧ 3≤t) :
    let N := 4^V.length
    (h452FirstPeelLayout u (V++[t,s,r,z,y,x])).take 7 =
      [65536*N+1,(x-2)-(16384*N-2),y-4096*N,z-1024*N,
        r-256*N,s-64*N,t-16*N] := by
  let U := (V.reverse.map (fun v => (v-3)/2))++[u-1]
  have L : U.length=V.length+1 := by simp [U]
  have E : (V++[t,s,r,z,y,x]).reverse=x::y::z::r::s::t::V.reverse := by simp
  rw [h452FirstPeelLayout,E]
  simp only [List.map_cons,List.cons_append,List.length_cons]
  change ((256*4^(U.length+3)+1)::((x-2)-(64*4^(U.length+3)-2))::
      sealedDebit (((y-3)/2)::((z-3)/2)::((r-3)/2)::((s-3)/2)::((t-3)/2)::U)).take 7 = _
  have K : U≠[] := by simp [U]
  obtain ⟨a,A,EU⟩ := List.exists_cons_of_ne_nil K
  rw [EU] at L
  simp only [List.length_cons,Nat.add_right_cancel_iff] at L
  rw [EU]
  simp only [sealedDebit,List.take_succ_cons,List.take_zero,List.length_cons,List.cons.injEq,and_true]
  simp only [L,Nat.pow_succ]
  repeat' apply And.intro
  all_goals omega
#print axioms h452FirstPeelLayoutTakeSeven
end
section
/-- Full seven-coordinate entrance vector in the units of the
oldest inherited reset-seven suffix. -/
theorem h452FirstPeelSevenArithmetic (n c u : Nat) (V : List Nat)
    (N : 881249≤n) (C : c≤64*n) (Even : c%2=0) (NV : 4^V.length=4*n) :
    let S := clockSweep (64*n-c)
      [192*n-25,8960*n-317,27648*n-34801,241664*n-881249,
       49152*n+2783241,65536*n+1]
    (h452FirstPeelLayout u (V++S)).take 7 =
      [262144*n+1,65536*n+1-1024*c,16384*n+256*c+2783241,
       233472*n+64*c-881249,25600*n+16*c-34801,8448*n+4*c-317,64*n+c-25] := by
  have E : clockSweep (64*n-c)
      [192*n-25,8960*n-317,27648*n-34801,241664*n-881249,
       49152*n+2783241,65536*n+1] =
      [128*n+c-25,8704*n+4*c-317,26624*n+16*c-34801,
       237568*n+64*c-881249,32768*n+256*c+2783241,131072*n+1-1024*c] := by
    simp only [clockSweep,List.cons.injEq,and_true]
    omega
  dsimp only
  rw [E,h452FirstPeelLayoutTakeSeven,NV]
  · simp only [List.cons.injEq,and_true]
    omega
  all_goals constructor <;> omega
#print axioms h452FirstPeelSevenArithmetic
end
section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
/-- Use the four inherited reset rails together with the old terminal
pair to identify all seven controlling words, despite an arbitrary
remaining packet at the cut. -/
theorem h452FirstPeelFullHeadFromResetTail (j u : Nat) (Y0 cS : List Nat)
    (LY : Y0.length=348)
    (Ancestor :
      let n := 4^(j+360)
      let Y := Y0++[192*n-25,8960*n-317,27648*n-34801,241664*n-881249]
      cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
        (Y++[48*4^(j+365)+2783241,64*4^(j+365)+1])).drop 2) :
    let n := 4^(j+360)
    let c := 76250534*4^348
    (h452FirstPeelLayout u cS).take 7 =
      [262144*n+1,65536*n+1-1024*c,16384*n+256*c+2783241,
       233472*n+64*c-881249,25600*n+16*c-34801,8448*n+4*c-317,64*n+c-25] := by
  let n := 4^(j+360)
  let c := 76250534*4^348
  let b := 16*4^(j+13)-76250534
  let Old := [192*n-25,8960*n-317,27648*n-34801,241664*n-881249,
       49152*n+2783241,65536*n+1]
  let V := (cS.take (j+15))++(dTwoFloorDepositSweep b Y0).drop 2
  have P : 4^(j+365)=1024*n := by
    dsimp only [n]
    rw [show j+365=(j+360)+5 by omega,Nat.pow_add,show (4:Nat)^5=1024 by decide,Nat.mul_comm]
  have EE : b*4^Y0.length=64*n-c := by
    rw [LY]
    dsimp only [n,c,b]
    rw [Nat.sub_mul,Nat.mul_assoc 16,←Nat.pow_add,
      show j+13+348=(j+360)+1 by omega,Nat.pow_succ,
      show ∀ a : Nat, 16*(a*4)=64*a by intro a; omega]
  change cS.drop (j+15)=(clockSweep b
      ((Y0++[192*n-25,8960*n-317,27648*n-34801,241664*n-881249])++
        [48*4^(j+365)+2783241,64*4^(j+365)+1])).drop 2 at Ancestor
  have A : (Y0++[192*n-25,8960*n-317,27648*n-34801,241664*n-881249])++
        [48*4^(j+365)+2783241,64*4^(j+365)+1]=Y0++Old := by
    have P48 : 48*4^(j+365)=49152*n := by rw [P,←Nat.mul_assoc]
    have P64 : 64*4^(j+365)=65536*n := by rw [P,←Nat.mul_assoc]
    simp only [P48,P64,List.append_assoc,List.cons_append,List.nil_append,Old]
  have Q : ∀ (k : Nat) (A : List Nat), (dTwoFloorDepositSweep k A).length=A.length := by
    intro k A
    induction A generalizing k with
    | nil => rfl
    | cons a A ih => simp [dTwoFloorDepositSweep,ih]
  rw [A,dTwoFloorSweepPrefix _ _ _ (by simp [Old]),EE,
    List.drop_append_of_le_length (by rw [Q,LY]; decide)] at Ancestor
  have L : cS.length=j+367 := by
    have H := congrArg List.length Ancestor
    simp only [List.length_drop,List.length_append,clockSweep_length,Old,List.length_cons,
      List.length_nil,Q,LY] at H
    omega
  have Form : cS=V++clockSweep (64*n-c) Old := by
    calc
      _ = cS.take (j+15)++cS.drop (j+15) := (List.take_append_drop _ _).symm
      _ = _ := by rw [Ancestor]; simp only [V,List.append_assoc]
  have LL : V.length=j+361 := by
    have S := congrArg List.length Form
    simp only [List.length_append,clockSweep_length,Old,List.length_cons,List.length_nil,L] at S
    omega
  have NV : 4^V.length=4*n := by simpa only [LL,Nat.pow_succ,n] using Nat.mul_comm (4^(j+360)) 4
  have NN : 881249≤n := Nat.le_trans (by decide : 881249≤(4:Nat)^10)
    (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega))
  have CC : c≤64*n := by
    dsimp only [n,c]
    rw [show j+360=(j+12)+348 by omega,Nat.pow_add,←Nat.mul_assoc]
    apply Nat.mul_le_mul_right _
    exact Nat.le_trans (by decide : 76250534≤64*4^12)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega)))
  have Even : c%2=0 := by dsimp only [c]
  change (h452FirstPeelLayout u cS).take 7 = _
  rw [Form]
  exact h452FirstPeelSevenArithmetic n c u V NN CC Even NV
#print axioms h452FirstPeelFullHeadFromResetTail
end
section
/-- Four inherited reset rails survive in their exact reverse order.
The other donors, including the marked one, can be arbitrary. -/
theorem h452PeelDonorsReverseFour (p q a b c d : Nat) (U : List Nat) :
    (peelDonors p q (a::b::c::d::U)).reverse =
      (peelDonors c d U).reverse++[2*b+1,2*a+1,2*q+1,2*p+1] := by
  simp only [peelDonors,List.reverse_cons,List.nil_append,List.append_assoc,
    List.cons_append]

theorem h452FirstCutInheritsFour (p q a b c d : Nat) (U : List Nat)
    (PP : 2*p+3=61440*4^U.length-881249)
    (PQ : 2*q+3=7168*4^U.length-34801)
    (PA : 2*a+3=2304*4^U.length-317)
    (PB : 2*b+3=64*4^U.length-25) :
    ∃ V, debitPrefix 14 (peelDonors p q (a::b::c::d::U)).reverse=
      V++[48*4^U.length-25,2240*4^U.length-317,
          6912*4^U.length-34801,60416*4^U.length-881249] := by
  rw [h452PeelDonorsReverseFour,dTwoLaterDebitPrefixAppend]
  let Z := (peelDonors c d U).reverse
  refine ⟨debitPrefix 14 Z,?_⟩
  have E : Z.length=U.length := by simp [Z]
  have N : 1≤(4:Nat)^U.length := Nat.one_le_pow _ _ (by decide)
  change debitPrefix 14 Z++_ = debitPrefix 14 Z++_
  apply (List.append_right_inj (debitPrefix 14 Z)).2
  rw [E,peelCharge_formula]
  simp only [debitPrefix,List.cons.injEq,and_true]
  omega

/-- If two prefixes share an exactly positioned trailing list then
the tail of the shorter prefix still ends in that trailing list. -/
theorem h452TailSharesSuffix {α : Type} (P Q V S : List α)
    (E : P++Q=V++S) (L : P.length≤V.length) :
    Q=V.drop P.length++S := by
  have D := congrArg (List.drop P.length) E
  simpa only [List.drop_left,List.drop_append_of_le_length L] using D

#print axioms h452PeelDonorsReverseFour
#print axioms h452FirstCutInheritsFour
#print axioms h452TailSharesSuffix
end
section
set_option maxRecDepth 8192
/-- Expose the calibrated suffix of the actual first-cut older
packet, even though its marked cut changes the inner position. -/
theorem h452FirstCutOlderDepositSuffix (j p q a b c d mark : Nat)
    (U P Q : List Nat) (LU : U.length=j+361) (LP : P.length=j+12)
    (Real : (peelDonors p q (a::b::c::d::U)).reverse=P++mark::Q)
    (PP : 2*p+3=61440*4^U.length-881249)
    (PQ : 2*q+3=7168*4^U.length-34801)
    (PA : 2*a+3=2304*4^U.length-317)
    (PB : 2*b+3=64*4^U.length-25) :
    let n := 4^(j+360)
    ∃ B, B.length=348 ∧
      debitPrefix (6+4*peelCharge 14 P.length) Q=
        B++[192*n-25,8960*n-317,27648*n-34801,241664*n-881249] := by
  let n := 4^(j+360)
  let X := debitPrefix 14 P
  let w := mark-peelCharge 14 P.length
  let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
  let S := [192*n-25,8960*n-317,27648*n-34801,241664*n-881249]
  obtain ⟨V,V0⟩ := h452FirstCutInheritsFour p q a b c d U PP PQ PA PB
  have E : 4^U.length=4*n := by
    calc
      _ = 4^((j+360)+1) := congrArg (fun m : Nat => 4^m) LU
      _ = _ := by rw [Nat.pow_succ]; exact Nat.mul_comm n 4
  rw [E,show ∀ x : Nat, 48*(4*x)=192*x by intro x; omega,
    show ∀ x : Nat, 2240*(4*x)=8960*x by intro x; omega,
    show ∀ x : Nat, 6912*(4*x)=27648*x by intro x; omega,
    show ∀ x : Nat, 60416*(4*x)=241664*x by intro x; omega] at V0
  have R : debitPrefix 14 (peelDonors p q (a::b::c::d::U)).reverse=(X++[w])++Y := by
    rw [Real,dTwoLaterDebitPrefixAppend,List.append_assoc]
    rfl
  have DLen : (debitPrefix 14 (peelDonors p q (a::b::c::d::U)).reverse).length=j+365 := by
    rw [dTwoLaterDebitPrefixLength,List.length_reverse,peelDonors_length]
    simp only [List.length_cons,LU]
  have XLen : (X++[w]).length=j+13 := by
    simp only [X,dTwoLaterDebitPrefixLength,List.length_append,List.length_cons,List.length_nil,LP]
  have VLen : V.length=j+361 := by
    rw [V0] at DLen
    simp only [List.length_append,List.length_cons,List.length_nil] at DLen
    omega
  have Suf : Y=V.drop (X++[w]).length++S :=
    h452TailSharesSuffix (X++[w]) Y V S (R.symm.trans V0) (by omega)
  refine ⟨V.drop (X++[w]).length,?_ ,Suf⟩
  rw [List.length_drop,VLen,XLen]
  omega
#print axioms h452FirstCutOlderDepositSuffix
end
section
theorem h452FirstPeelLayoutLength (u : Nat) (R : List Nat) (N : 3≤R.length) :
    (h452FirstPeelLayout u R).length=R.length+2 := by
  have K : 3≤R.reverse.length := by simpa only [List.length_reverse] using N
  cases E : R.reverse with
  | nil => simp [E] at K
  | cons x S =>
    cases S with
    | nil => simp [E] at K
    | cons y S =>
      cases S with
      | nil => simp [E] at K
      | cons z S =>
        have Q := congrArg List.length E
        simp only [List.length_reverse,List.length_cons] at Q
        rw [h452FirstPeelLayout,E]
        have LL : ∀ A : List Nat, (sealedDebit A).length=A.length := by
          intro A
          induction A with
          | nil => rfl
          | cons x A ih =>
            cases A with
            | nil => rfl
            | cons y T => simp only [sealedDebit,List.length_cons,ih]
        simp only [List.length_cons,LL,List.length_append,List.length_map,List.length_nil]
        omega
#print axioms h452FirstPeelLayoutLength
end
section
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000
/-- With the four ancient reset widths calibrated, the sharp first
peel preserves every coordinate needed at the next entry. -/
theorem bH452LaterBuriedResetSevenToCalibratedPeel32 {n : Nat}
    (j m a p q f u b0 b1 b2 b3 : Nat) (U P Q : List Nat)
    (W : 3*m+76250530=136*4^(j+14)) (LU : U.length=j+361) (LP : P.length=j+12)
    (Real : (peelDonors p q (b0::b1::b2::b3::U)).reverse=P++(m-44*4^(j+14)-3)::Q)
    (PRaw : dTwoFloorDepositBudget 192 P)
    (QRaw : dTwoFloorDepositBudget (64*4^(j+13)-28) Q)
    (A0 : 2*a+3=64*4^(b0::b1::b2::b3::U).length+2783241)
    (P0 : 2*p+3=61440*4^U.length-881249)
    (Q0 : 2*q+3=7168*4^U.length-34801)
    (B0 : 2*b0+3=2304*4^U.length-317)
    (B1 : 2*b1+3=64*4^U.length-25)
    (End : peelEnd p q (b0::b1::b2::b3::U)=(f,u+1)) (F : 24≤f) (UP : 4≤u) (Ju : 1≤j)
    (H : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
         peelLeft [(.Z,1),(.W,1),(.O,1)] (b0::b1::b2::b3::U),[(.O,0)]⟩) :
    let N := 4^(j+360)
    let C := 76250534*4^348
    ∃ (t : Nat) (cS : List Nat), n≤t ∧ cS.length=j+367 ∧
      ClockBudget 32 cS ∧ 35≤cS.head?.getD 0 ∧
      (h452FirstPeelLayout u cS).take 5 =
        [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
         233472*N+64*C-881249,25600*N+16*C-34801] ∧
      (∀ w∈h452FirstPeelLayout u cS, w%2=1) ∧
      MacroAt t ⟨.mBR,passWidthStack (h452FirstPeelLayout u cS)
        [(.W,1),(.O,1)],[(.O,0)]⟩ := by
  let U' := b0::b1::b2::b3::U
  have LU' : U'.length=j+365 := by simp only [U',List.length_cons,LU]
  obtain ⟨t,cS,Pos,Anc,B32,Top,Odd,At⟩ := bH452LaterBuriedResetSevenThroughFirstPeelReserve32
    j m a p q f u U' P Q W LU' LP Real PRaw QRaw A0 End F UP Ju H
  obtain ⟨B,LB,YS⟩ := h452FirstCutOlderDepositSuffix j p q b0 b1 b2 b3
    (m-44*4^(j+14)-3) U P Q LU LP Real P0 Q0 B0 B1
  rw [YS] at Anc
  have Head := h452FirstPeelFullHeadFromResetTail j u B cS LB Anc
  have Len : cS.length=j+367 := by
    have H := congrArg List.length Anc
    simp only [List.length_drop,clockSweep_length,List.length_append,LB,List.length_cons,List.length_nil] at H
    omega
  have H5 := congrArg (List.take 5) Head
  rw [List.take_take] at H5
  exact ⟨t,cS,Pos,Len,B32,Top,H5,Odd,At⟩
#print axioms bH452LaterBuriedResetSevenToCalibratedPeel32
end
end BB6.H452
