import TerminalSecondCut
namespace BB6.H452
section
/-- The last two seal inputs set the restart half-counts, and
do not appear in the older donated packet. -/
theorem h452PeelDonorsDropFinalPair (p q g l : Nat) (V : List Nat) :
    peelDonors p q (V++[g,l])=(2*p+1)::(2*q+1)::V.map (fun v => 2*v+1) := by
  induction V generalizing p q with
  | nil => rfl
  | cons h V ih =>
    simp only [List.cons_append,peelDonors,ih,List.map_cons]

theorem h452PeelFinalPair (p q g l : Nat) (V : List Nat) :
    peelEnd p q (V++[g,l])=(g,l) := by
  induction V generalizing p q with
  | nil => rfl
  | cons h V ih => exact ih q h

theorem h452GeoZeroWidths (A : List Nat) :
    geoWidths 0 A=A.map (fun a => 2*a+1) := by
  induction A with
  | nil => rfl
  | cons h A ih => simp only [geoWidths,Nat.zero_mul,Nat.zero_add,ih,List.map_cons]

theorem h452PeelStackForGeoZero (A : List Nat) (T : List (TokL × Nat))
    (P : ∀ a∈A, 1≤a) :
    (.Z,1)::passWidthStack (geoWidths 0 A) T=
      peelLeft ((.Z,1)::T) (A.map (fun a => a-1)) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have H := P a (by simp)
    have Q : ∀ b∈A, 1≤b := fun b M => P b (by simp [M])
    change (.Z,1)::(.W,0*4^A.length+2*a+1)::(.Z,1)::passWidthStack (geoWidths 0 A) T=
      (.Z,1)::(.W,2*(a-1)+3)::peelLeft ((.Z,1)::T) _
    rw [ih Q]
    simp only [Nat.zero_mul,Nat.zero_add]
    rw [show 2*(a-1)+3=2*a+1 by omega]

/-- Position of the marked rail in the reset donation vector.
Ordinary inherited raw slack t appears as stored donation 2t−1. -/
theorem h452ResetOlderDonationsSplit (p q b0 b1 h : Nat) (L R : List Nat)
    (g u : Nat) (One : ∀ a∈L++h::R, 1≤a) :
    (peelDonors p q (b0::b1::((L++h::R).map (fun a => a-1))++[g,u])).reverse=
      ((R.reverse.map (fun a => 2*a-1))++(2*h-1)::
        (L.reverse.map (fun a => 2*a-1)))++[2*b1+1,2*b0+1,2*q+1,2*p+1] := by
  change (peelDonors p q ((b0::b1::((L++h::R).map (fun a => a-1)))++[g,u])).reverse=_
  rw [h452PeelDonorsDropFinalPair]
  have E : ((L++h::R).map (fun a => a-1)).map (fun a => 2*a+1)=
      (L++h::R).map (fun a => 2*a-1) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a M
    have H := One a M
    dsimp only [Function.comp_apply]
    omega
  simp only [List.map_cons]
  rw [E]
  simp only [List.reverse_cons,List.reverse_append,←List.map_reverse,List.map_append,List.map_cons,
    List.cons_append,List.append_assoc,List.nil_append]
#print axioms h452PeelDonorsDropFinalPair
#print axioms h452PeelFinalPair
#print axioms h452GeoZeroWidths
#print axioms h452PeelStackForGeoZero
#print axioms h452ResetOlderDonationsSplit
end
section
set_option maxRecDepth 8192
/-- The sealed reset-seven output has an explicit initial five
half-counts, with all inherited words translated in place. -/
theorem bH452ResetSevenOutputCoordinates {n : Nat} (P : Nat) (T : List Nat)
    (HP : 1≤P) (One : ∀ a∈T, 1≤a)
    (H : MacroAt n ⟨.mBR,passWidthStack
      ((p7SealRightEndSpent P).reverse++geoWidths 0 T) passBase,[(.O,0)]⟩) :
    ∃ (a p q b0 b1 : Nat),
      2*a+3=67108864*P+2783241 ∧ 2*p+3=251658240*P-881249 ∧
      2*q+3=29360128*P-34801 ∧ 2*b0+3=9437184*P-317 ∧ 2*b1+3=262144*P-25 ∧
      MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
        peelLeft [(.Z,1),(.W,1),(.O,1)] (b0::b1::T.map (fun v => v-1)),[(.O,0)]⟩ := by
  let a := (67108864*P+2783241-3)/2
  let p := (251658240*P-881249-3)/2
  let q := (29360128*P-34801-3)/2
  let b0 := (9437184*P-317-3)/2
  let b1 := (262144*P-25-3)/2
  have E0 : 2*a+3=67108864*P+2783241 := by dsimp [a]; omega
  have E1 : 2*p+3=251658240*P-881249 := by dsimp [p]; omega
  have E2 : 2*q+3=29360128*P-34801 := by clear E0 E1; dsimp only [q]; omega
  have E3 : 2*b0+3=9437184*P-317 := by clear E0 E1 E2; dsimp only [b0]; omega
  have E4 : 2*b1+3=262144*P-25 := by clear E0 E1 E2 E3; dsimp only [b1]; omega
  refine ⟨a,p,q,b0,b1,E0,E1,E2,E3,E4,?_⟩
  have R : (p7SealRightEndSpent P).reverse=[2*a+3,2*p+3,2*q+3,2*b0+3,2*b1+3] := by
    rw [E0,E1,E2,E3,E4]
    rfl
  rw [R] at H
  simp only [passWidthStack,List.cons_append,List.nil_append,List.foldr_cons] at H
  change MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
    (.Z,1)::(.W,2*b0+3)::(.Z,1)::(.W,2*b1+3)::(.Z,1)::
      passWidthStack (geoWidths 0 T) passBase,[(.O,0)]⟩ at H
  rw [h452PeelStackForGeoZero T passBase One] at H
  exact H

#print axioms bH452ResetSevenOutputCoordinates
end
section
theorem h452P6SlackAppend (k : Nat) (A B : List Nat) :
    dTwoP6SlackFrom k (A++B) ↔
    dTwoP6SlackFrom k A ∧ dTwoP6SlackFrom (k*4^A.length) B := by
  induction A generalizing k with
  | nil => simp [dTwoP6SlackFrom]
  | cons a A ih =>
    simp only [List.cons_append,dTwoP6SlackFrom,ih,List.length_cons]
    have E : k*4^(A.length+1)=(4*k)*4^A.length := by rw [Nat.pow_succ]; ac_rfl
    rw [E,and_assoc]

theorem h452P6SlackOfRaw (s k : Nat) (A : List Nat)
    (S : 2*s≤k) (B : dTwoFloorDepositBudget k (A.map (fun v => 2*v-1))) :
    dTwoP6SlackFrom s A := by
  induction A generalizing s k with
  | nil => trivial
  | cons a A ih =>
    obtain ⟨O,H,B⟩ := B
    change k+1≤2*a-1 at H
    exact ⟨by omega,ih _ _ (by omega) B⟩

private theorem h452DepositIgnoreSuffix (k : Nat) (A B : List Nat)
    (H : dTwoFloorDepositBudget k (A++B)) :
    dTwoFloorDepositBudget k A := by
  induction A generalizing k with
  | nil => trivial
  | cons a A ih =>
    obtain ⟨O,M,H⟩ := H
    exact ⟨O,M,ih (4*k) H⟩

theorem h452LaterD2LowSlackFromRaw (j h y T : Nat) (L R Q : List Nat)
    (LR : R.length=j+12)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (BP : dTwoFloorDepositBudget 192 (R.reverse.map (fun v => 2*v-1)))
    (BQ : dTwoFloorDepositBudget (64*4^(j+13)-28)
      (((T::y::L).reverse.map (fun v => 2*v-1))++Q)) :
    dTwoP6SlackFrom 4 (L++h::R).reverse := by
  have B : dTwoP6SlackFrom 4 R.reverse := h452P6SlackOfRaw 4 192 _ (by decide) BP
  have C : dTwoFloorDepositBudget (64*4^(j+13)-28) (L.reverse.map (fun v => 2*v-1)) := by
    have H := BQ
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append] at H
    exact h452DepositIgnoreSuffix _ _ _ H
  have H0 : 1≤(4:Nat)^(j+13) := Nat.one_le_pow _ _ (by decide)
  have D : dTwoP6SlackFrom (4*4^(j+13)) L.reverse :=
    h452P6SlackOfRaw _ _ _ (by omega) C
  have Power : (4:Nat)^(j+14)=16*4^(j+12) := by
    rw [show j+14=(j+12)+2 by omega,Nat.pow_add,show (4:Nat)^2=16 by decide,Nat.mul_comm]
  have H1 : 16777216≤(4:Nat)^(j+12) :=
    Nat.le_trans (by decide : 16777216≤(4:Nat)^12)
      (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega))
  have HH : 4*4^(j+12)≤h := by
    rw [Power] at Mark
    omega
  rw [List.reverse_append,List.reverse_cons,List.append_assoc,h452P6SlackAppend]
  refine ⟨B,?_⟩
  rw [List.length_reverse,LR]
  change 4*4^(j+12)≤h ∧ dTwoP6SlackFrom (4*(4*4^(j+12))) L.reverse
  exact ⟨HH,by
    rw [show (4:Nat)^(j+13)=4^(j+12)*4 by exact Nat.pow_succ 4 (j+12)] at D
    simpa only [show ∀ x : Nat, 4*(4*x)=4*(x*4) by intro x; omega] using D⟩

theorem h452SlackAllPositive (k : Nat) (V : List Nat)
    (K : 1≤k) (B : dTwoP6SlackFrom k V) :
    ∀ v∈V, 1≤v := by
  induction V generalizing k with
  | nil => simp
  | cons a V ih =>
    obtain ⟨H,B⟩ := B
    intro w M
    rcases List.mem_cons.mp M with rfl | M
    · omega
    · exact ih _ (by omega) B w M

theorem h452LaterD2LowSuffixFromRaw (j h y T g l : Nat) (L R Q : List Nat)
    (LR : R.length=j+12) (G : 28≤g)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (BP : dTwoFloorDepositBudget 192 (R.reverse.map (fun v => 2*v-1)))
    (BQ : dTwoFloorDepositBudget (64*4^(j+13)-28)
      (((T::y::L).reverse.map (fun v => 2*v-1))++Q)) :
    (∀ a∈L++h::R, 1≤a) ∧
    ∀ (V : List Nat) (v w : Nat), (L++h::R)++[g,l]=V.reverse++[v,w] →
      dTwoP6SlackFrom 4 V ∧ 28≤v := by
  have H := h452LaterD2LowSlackFromRaw j h y T L R Q LR Mark BP BQ
  refine ⟨?_,?_⟩
  · intro a M
    exact h452SlackAllPositive 4 _ (by decide) H a (List.mem_reverse.mpr M)
  · intro V v w E
    obtain ⟨A,B⟩ := List.append_inj' E (by rfl)
    have D := congrArg List.reverse A
    rw [List.reverse_reverse] at D
    rw [D] at H
    exact ⟨H,by simpa only [List.cons.injEq] using (show g=v from (List.cons.inj B).1) ▸ G⟩
#print axioms h452P6SlackAppend
#print axioms h452P6SlackOfRaw
#print axioms h452LaterD2LowSlackFromRaw
#print axioms h452LaterD2LowSuffixFromRaw
end
section
theorem h452DepositBudgetOfIndex (k : Nat) (A : List Nat)
    (B : ∀ (i : Nat) (I : i<A.length), A[i]%2=1 ∧ k*4^i+1≤A[i]) :
    dTwoFloorDepositBudget k A := by
  induction A generalizing k with
  | nil => trivial
  | cons a A ih =>
    have H := B 0 (by simp)
    change a%2=1 ∧ k*1+1≤a at H
    refine ⟨H.1,by simpa only [Nat.mul_one] using H.2,ih _ ?_⟩
    intro i I
    have H := B (i+1) (by simp only [List.length_cons]; omega)
    have E : k*4^(i+1)=(4*k)*4^i := by rw [Nat.pow_succ]; ac_rfl
    simpa only [List.getElem_cons_succ,E] using H

/-- Raw nonmarked reset donors have an exact debit against their
D2 ancestor. The new 192-unit prefix needs only two extra bits
over an ordinary paying rail; the post-mark raw packet still
has slack at the ordinary threshold. -/
theorem h452ResetRawLeftFromOrdinaryMargin (i w : Nat)
    (O : w%2=0) (B : 896*4^i+4≤w) :
    let a := w-704*4^i-3
    a%2=1 ∧ 192*4^i+1≤a := by
  dsimp only
  constructor <;> omega

theorem h452ResetRawRightFromOrdinaryMargin (i w : Nat)
    (O : w%2=0) (B : 896*4^i+2≤w) :
    let a := w-704*4^i-3
    a%2=1 ∧ 64*4^i+1≤a := by
  have P : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
  dsimp only
  constructor <;> omega

#print axioms h452DepositBudgetOfIndex
#print axioms h452ResetRawLeftFromOrdinaryMargin
#print axioms h452ResetRawRightFromOrdinaryMargin
end
section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
/-- Reach the marked second cut from the canonical later D2 frame.
The assumptions describe the already-present old rails, including
the one marked width; no later transition guards are free inputs. -/
theorem bH452LaterD2ThroughMarkedSecondCut {n : Nat}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 1≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 28≤g) (F : 6≤l)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (PRaw : dTwoFloorDepositBudget 192 (R.reverse.map (fun v => 2*v-1)))
    (QRaw :
      let Q := 4^(U.length+6)
      let P := 4^(U.length+1)
      dTwoFloorDepositBudget (64*4^(j+13)-28)
        ((((256*Q+x+1)::y::L).reverse.map (fun v => 2*v-1))++
          [262144*P-27,9437184*P-319,29360128*P-34803,251658240*P-881251]))
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    let k := j+366
    let D0 := 4^(k+1)
    let mark := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,2*(l-6)+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed (A++[mark,4*D0+1,48*D0+1])⟩ := by
  let Q : Nat := 4^(U.length+6)
  let N := 1024*Q
  let P : Nat := 4^(U.length+1)
  let T := 256*Q+x
  let Ly := (T+1)::y::L
  let S := (Ly++h::R)++[g,l]
  let V := (L++h::R).map (fun v => v-1)
  let U' := V++[g-1,l-1]
  let m := 44*4^(j+14)+2*h+2
  let Pr := R.reverse.map (fun v => 2*v-1)
  have LPr : Pr.length=j+12 := by simp [Pr,LR]
  have LU' : U'.length=j+361 := by
    simp only [U',V,List.length_append,List.length_cons,List.length_nil,List.length_map,LL,LR]
    omega
  have Ppos : 1≤P := Nat.one_le_pow _ _ (by decide)
  let Past := [262144*P-27,9437184*P-319,29360128*P-34803,251658240*P-881251]
  obtain ⟨Left,HS0⟩ := h452LaterD2LowSuffixFromRaw j h y (T+1) g l L R Past LR G Mark PRaw QRaw
  have HS : ∀ (V : List Nat) (v w : Nat), z::s1::s2::s3::s4::s5::s6::U=V.reverse++[v,w] →
      dTwoP6SlackFrom 4 V ∧ 28≤v := by
    intro V v w E
    exact HS0 V v w (Split.symm.trans E)
  have One : ∀ a∈S, 1≤a := by
    intro a M
    dsimp only [S,Ly] at M
    simp only [List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at M
    rcases M with ((rfl | rfl | M) | rfl | M) | rfl | rfl
    · omega
    · exact Y
    · exact Left a (by simp [M])
    · exact Left a (by simp)
    · exact Left a (by simp [M])
    · omega
    · omega
  have Reset := dTwoThroughResetSevenLow x y z s1 s2 s3 s4 s5 s6 U (by omega) HS H
  have EQ : (T+1)::y::z::s1::s2::s3::s4::s5::s6::U=S := by
    dsimp only [S,Ly]
    rw [Split]
    simp only [List.cons_append]
  change MacroAt _ ⟨.mBR,passWidthStack
       ((p7SealRightEndSpent P).reverse++geoWidths 0 ((T+1)::y::z::s1::s2::s3::s4::s5::s6::U))
       passBase,[(.O,0)]⟩ at Reset
  rw [EQ] at Reset
  obtain ⟨a,p,q,b0,b1,A0,P0,Q0,B0,B1,At⟩ := bH452ResetSevenOutputCoordinates P S Ppos One Reset
  have TM : S.map (fun v => v-1)=T::(y-1)::U' := by
    simp only [S,Ly,U',V,List.map_append,List.map_cons,List.map_nil,List.cons_append]
    rw [show T+1-1=T by omega]
  rw [TM] at At
  let Qr := (Ly.reverse.map (fun v => 2*v-1))++[2*b1+1,2*b0+1,2*q+1,2*p+1]
  have Raw : dTwoFloorDepositBudget (64*4^(j+13)-28) Qr := by
    dsimp only [Qr]
    rw [show 2*b1+1=262144*P-27 by omega,show 2*b0+1=9437184*P-319 by omega,
      show 2*q+1=29360128*P-34803 by omega,show 2*p+1=251658240*P-881251 by omega]
    exact QRaw
  have M : 2*h-1=m-44*4^(j+14)-3 := by
    dsimp only [m]
    have HH := Left h (by simp)
    omega
  have Donor := h452ResetOlderDonationsSplit p q b0 b1 h Ly R (g-1) (l-1)
    (fun a K => One a (List.mem_append.mpr (Or.inl K)))
  have DX : (peelDonors p q (b0::b1::T::(y-1)::U')).reverse=Pr++(m-44*4^(j+14)-3)::Qr := by
    rw [←M]
    dsimp only [Pr,Qr]
    simpa only [Ly,U',V,List.cons_append,List.map_cons,Nat.add_sub_cancel,List.append_assoc] using Donor
  have End : peelEnd p q (b0::b1::T::(y-1)::U')=(g-1,l-2+1) := by
    change peelEnd p q ((b0::b1::T::(y-1)::V)++[g-1,l-1])=_
    rw [h452PeelFinalPair,show l-2+1=l-1 by omega]
  have PN : 4^U'.length=4096*P := by
    rw [LU']
    dsimp only [P]
    rw [LU,show j+361=(j+354+1)+6 by omega,Nat.pow_add,show (4:Nat)^6=4096 by decide,Nat.mul_comm]
  have N0 : 4^(b0::b1::T::(y-1)::U').length=1048576*P := by
    simp only [List.length_cons]
    rw [show U'.length+1+1+1+1=U'.length+4 by omega,Nat.pow_add,show (4:Nat)^4=256 by decide,PN]
    rw [show ∀ x : Nat, 4096*x*256=1048576*x by intro x; omega]
  have R0 : 2*a+3=64*4^(b0::b1::T::(y-1)::U').length+2783241 := by rw [N0,←Nat.mul_assoc]; exact A0
  have R1 : 2*p+3=61440*4^U'.length-881249 := by rw [PN,←Nat.mul_assoc]; exact P0
  have R2 : 2*q+3=7168*4^U'.length-34801 := by rw [PN,←Nat.mul_assoc]; exact Q0
  have R3 : 2*b0+3=2304*4^U'.length-317 := by rw [PN,←Nat.mul_assoc]; exact B0
  have R4 : 2*b1+3=64*4^U'.length-25 := by rw [PN,←Nat.mul_assoc]; exact B1
  obtain ⟨t,A,Pos,Len,Out⟩ := bH452LaterBuriedResetSevenThroughMarkedSecondCut
    j m a p q (g-1) (l-2) b0 b1 T (y-1) U' Pr Qr Mark LU' LPr DX PRaw Raw
    R0 R1 R2 R3 R4 End (by omega) (by omega) J At
  refine ⟨t,A,by omega,Len,?_⟩
  simpa only [show l-2-4=l-6 by omega] using Out
#print axioms bH452LaterD2ThroughMarkedSecondCut
end
section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
/-- Reach the marked second cut from the canonical later D2 frame.
The assumptions describe the already-present old rails, including
the one marked width; no later transition guards are free inputs. -/
theorem bH452LaterD2ThroughVirtualSecondCut {n : Nat}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 1≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 28≤g) (F : 6≤l)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (PRaw : dTwoFloorDepositBudget 192 (R.reverse.map (fun v => 2*v-1)))
    (QRaw :
      let Q := 4^(U.length+6)
      let P := 4^(U.length+1)
      dTwoFloorDepositBudget (64*4^(j+13)-28)
        ((((256*Q+x+1)::y::L).reverse.map (fun v => 2*v-1))++
          [262144*P-27,9437184*P-319,29360128*P-34803,251658240*P-881251]))
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    let k := j+366
    let D0 := 4^(k+1)
    let mark := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
      ClockBudget 4 (A++[D0+1,4*D0+1,48*D0+1]) ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,2*(l-6)+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed (A++[mark,4*D0+1,48*D0+1])⟩ := by
  let Q : Nat := 4^(U.length+6)
  let N := 1024*Q
  let P : Nat := 4^(U.length+1)
  let T := 256*Q+x
  let Ly := (T+1)::y::L
  let S := (Ly++h::R)++[g,l]
  let V := (L++h::R).map (fun v => v-1)
  let U' := V++[g-1,l-1]
  let m := 44*4^(j+14)+2*h+2
  let Pr := R.reverse.map (fun v => 2*v-1)
  have LPr : Pr.length=j+12 := by simp [Pr,LR]
  have LU' : U'.length=j+361 := by
    simp only [U',V,List.length_append,List.length_cons,List.length_nil,List.length_map,LL,LR]
    omega
  have Ppos : 1≤P := Nat.one_le_pow _ _ (by decide)
  let Past := [262144*P-27,9437184*P-319,29360128*P-34803,251658240*P-881251]
  obtain ⟨Left,HS0⟩ := h452LaterD2LowSuffixFromRaw j h y (T+1) g l L R Past LR G Mark PRaw QRaw
  have HS : ∀ (V : List Nat) (v w : Nat), z::s1::s2::s3::s4::s5::s6::U=V.reverse++[v,w] →
      dTwoP6SlackFrom 4 V ∧ 28≤v := by
    intro V v w E
    exact HS0 V v w (Split.symm.trans E)
  have One : ∀ a∈S, 1≤a := by
    intro a M
    dsimp only [S,Ly] at M
    simp only [List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at M
    rcases M with ((rfl | rfl | M) | rfl | M) | rfl | rfl
    · omega
    · exact Y
    · exact Left a (by simp [M])
    · exact Left a (by simp)
    · exact Left a (by simp [M])
    · omega
    · omega
  have Reset := dTwoThroughResetSevenLow x y z s1 s2 s3 s4 s5 s6 U (by omega) HS H
  have EQ : (T+1)::y::z::s1::s2::s3::s4::s5::s6::U=S := by
    dsimp only [S,Ly]
    rw [Split]
    simp only [List.cons_append]
  change MacroAt _ ⟨.mBR,passWidthStack
       ((p7SealRightEndSpent P).reverse++geoWidths 0 ((T+1)::y::z::s1::s2::s3::s4::s5::s6::U))
       passBase,[(.O,0)]⟩ at Reset
  rw [EQ] at Reset
  obtain ⟨a,p,q,b0,b1,A0,P0,Q0,B0,B1,At⟩ := bH452ResetSevenOutputCoordinates P S Ppos One Reset
  have TM : S.map (fun v => v-1)=T::(y-1)::U' := by
    simp only [S,Ly,U',V,List.map_append,List.map_cons,List.map_nil,List.cons_append]
    rw [show T+1-1=T by omega]
  rw [TM] at At
  let Qr := (Ly.reverse.map (fun v => 2*v-1))++[2*b1+1,2*b0+1,2*q+1,2*p+1]
  have Raw : dTwoFloorDepositBudget (64*4^(j+13)-28) Qr := by
    dsimp only [Qr]
    rw [show 2*b1+1=262144*P-27 by omega,show 2*b0+1=9437184*P-319 by omega,
      show 2*q+1=29360128*P-34803 by omega,show 2*p+1=251658240*P-881251 by omega]
    exact QRaw
  have M : 2*h-1=m-44*4^(j+14)-3 := by
    dsimp only [m]
    have HH := Left h (by simp)
    omega
  have Donor := h452ResetOlderDonationsSplit p q b0 b1 h Ly R (g-1) (l-1)
    (fun a K => One a (List.mem_append.mpr (Or.inl K)))
  have DX : (peelDonors p q (b0::b1::T::(y-1)::U')).reverse=Pr++(m-44*4^(j+14)-3)::Qr := by
    rw [←M]
    dsimp only [Pr,Qr]
    simpa only [Ly,U',V,List.cons_append,List.map_cons,Nat.add_sub_cancel,List.append_assoc] using Donor
  have End : peelEnd p q (b0::b1::T::(y-1)::U')=(g-1,l-2+1) := by
    change peelEnd p q ((b0::b1::T::(y-1)::V)++[g-1,l-1])=_
    rw [h452PeelFinalPair,show l-2+1=l-1 by omega]
  have PN : 4^U'.length=4096*P := by
    rw [LU']
    dsimp only [P]
    rw [LU,show j+361=(j+354+1)+6 by omega,Nat.pow_add,show (4:Nat)^6=4096 by decide,Nat.mul_comm]
  have N0 : 4^(b0::b1::T::(y-1)::U').length=1048576*P := by
    simp only [List.length_cons]
    rw [show U'.length+1+1+1+1=U'.length+4 by omega,Nat.pow_add,show (4:Nat)^4=256 by decide,PN]
    rw [show ∀ x : Nat, 4096*x*256=1048576*x by intro x; omega]
  have R0 : 2*a+3=64*4^(b0::b1::T::(y-1)::U').length+2783241 := by rw [N0,←Nat.mul_assoc]; exact A0
  have R1 : 2*p+3=61440*4^U'.length-881249 := by rw [PN,←Nat.mul_assoc]; exact P0
  have R2 : 2*q+3=7168*4^U'.length-34801 := by rw [PN,←Nat.mul_assoc]; exact Q0
  have R3 : 2*b0+3=2304*4^U'.length-317 := by rw [PN,←Nat.mul_assoc]; exact B0
  have R4 : 2*b1+3=64*4^U'.length-25 := by rw [PN,←Nat.mul_assoc]; exact B1
  obtain ⟨t,A,Pos,Len,VB,Out⟩ := bH452LaterBuriedResetSevenThroughVirtualSecondCut
    j m a p q (g-1) (l-2) b0 b1 T (y-1) U' Pr Qr Mark LU' LPr DX PRaw Raw
    R0 R1 R2 R3 R4 End (by omega) (by omega) J At
  refine ⟨t,A,by omega,Len,VB,?_⟩
  simpa only [show l-2-4=l-6 by omega] using Out
#print axioms bH452LaterD2ThroughVirtualSecondCut
end
section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
/-- The extra six raw right rails are supplied by the two head
words and four fixed reset-seven rails. Only the inherited
length-346 proper prefix needs a separate lower bound. -/
theorem h452RawQCalibratedSuffix (j x y : Nat) (L : List Nat)
    (LL : L.length=346)
    (B : dTwoFloorDepositBudget (64*4^(j+13)-28)
      (L.reverse.map (fun v => 2*v-1)))
    (Y : 8*4^(j+360)+1≤y) :
    let Q := 4^(j+360)
    let P := 4^(j+355)
    dTwoFloorDepositBudget (64*4^(j+13)-28)
      ((((256*Q+x+1)::y::L).reverse.map (fun v => 2*v-1))++
       [262144*P-27,9437184*P-319,29360128*P-34803,251658240*P-881251]) := by
  let Q := 4^(j+360)
  let P := 4^(j+355)
  let A := L.reverse.map (fun v => 2*v-1)
  let k := 64*4^(j+13)-28
  let r := k*4^A.length
  have E : Q=1024*P := by
    change 4^(j+360)=1024*4^(j+355)
    rw [show j+360=(j+355)+5 by omega,Nat.pow_add,show (4:Nat)^5=1024 by decide,Nat.mul_comm]
  have N : 881249≤P :=
    Nat.le_trans (by decide : 881249≤(4:Nat)^10)
      (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega))
  have Hr : r+28*4^346=16*Q := by
    have HN : 28≤64*4^(j+13) := by
      have Z : 1≤(4:Nat)^(j+13) := Nat.one_le_pow _ _ (by decide)
      omega
    have HH : A.length=346 := by simp [A,LL]
    dsimp only [r,k,Q]
    rw [HH,←Nat.add_mul,Nat.sub_add_cancel HN,Nat.mul_assoc,←Nat.pow_add]
    change 64*4^(j+13+346)=16*4^(j+360)
    have E0 : (4:Nat)^(j+360)=4^(j+359)*4 := Nat.pow_succ 4 (j+359)
    rw [E0,show j+13+346=j+359 by omega]
    omega
  have Hbig : 1≤4^346 := Nat.one_le_pow _ _ (by decide)
  have RY : 1≤y := by omega
  have T : dTwoFloorDepositBudget r
      [2*y-1,2*(256*Q+x+1)-1,262144*P-27,9437184*P-319,29360128*P-34803,251658240*P-881251] := by
    simp only [dTwoFloorDepositBudget,and_true]
    change 8*Q+1≤y at Y
    repeat' apply And.intro
    all_goals omega
  have C := (dTwoFloorDepositAppend k A
    [2*y-1,2*(256*Q+x+1)-1,262144*P-27,9437184*P-319,29360128*P-34803,251658240*P-881251]).2 ⟨B,T⟩
  simpa only [A,Q,P,k,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
    List.cons_append,List.append_assoc,List.nil_append] using C
#print axioms h452RawQCalibratedSuffix
end
section
theorem h452RawBudgetFromHalfCounts (k : Nat) (A : List Nat)
    (H : ∀ (i : Nat) (I : i<A.length), k*4^i+2≤2*A[i]) :
    dTwoFloorDepositBudget k (A.map (fun v => 2*v-1)) := by
  apply h452DepositBudgetOfIndex
  intro i I
  have LI : i<A.length := by simpa only [List.length_map] using I
  have Q := H i LI
  rw [List.getElem_map]
  exact ⟨by omega,by omega⟩

theorem h452RawPrefixFromOrdinaryHalfCounts (R : List Nat)
    (H : ∀ (i : Nat) (I : i<R.reverse.length), 96*4^i+1≤R.reverse[i]) :
    dTwoFloorDepositBudget 192 (R.reverse.map (fun v => 2*v-1)) := by
  apply h452RawBudgetFromHalfCounts
  intro i I
  have Q := H i I
  omega

theorem h452RawOlderBeforeMarkFromHalfCounts (j : Nat) (L : List Nat)
    (H : ∀ (i : Nat) (I : i<L.reverse.length), 32*4^(j+13+i)+1≤L.reverse[i]) :
    dTwoFloorDepositBudget (64*4^(j+13)-28) (L.reverse.map (fun v => 2*v-1)) := by
  apply h452RawBudgetFromHalfCounts
  intro i I
  have Q := H i I
  have E : (64*4^(j+13)-28)*4^i≤64*4^(j+13+i) := calc
    _ ≤ (64*4^(j+13))*4^i := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = 64*(4^(j+13)*4^i) := Nat.mul_assoc _ _ _
    _ = _ := congrArg (64 * ·) (Nat.pow_add 4 (j+13) i).symm
  have K : 64*4^(j+13+i)+2≤2*L.reverse[i] := by
    have H := Nat.mul_le_mul_left 2 Q
    simpa only [Nat.mul_add,←Nat.mul_assoc] using H
  exact Nat.le_trans (Nat.add_le_add_right E 2) K

#print axioms h452RawBudgetFromHalfCounts
#print axioms h452RawPrefixFromOrdinaryHalfCounts
#print axioms h452RawOlderBeforeMarkFromHalfCounts
end
section
set_option exponentiation.threshold 4096
/-- The guarded D2-to-second-cut corridor with coordinate
inequalities stated directly on the original half-counts. -/
theorem bH452LaterD2ThroughVirtualSecondCutOfHalfCounts {n : Nat}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 1≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 28≤g) (F : 6≤l)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (YP : 8*4^(j+360)+1≤y)
    (RP : ∀ (i : Nat) (I : i<R.reverse.length), 96*4^i+1≤R.reverse[i])
    (LP : ∀ (i : Nat) (I : i<L.reverse.length), 32*4^(j+13+i)+1≤L.reverse[i])
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    let k := j+366
    let D0 := 4^(k+1)
    let mark := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
      ClockBudget 4 (A++[D0+1,4*D0+1,48*D0+1]) ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,2*(l-6)+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed (A++[mark,4*D0+1,48*D0+1])⟩ := by
  have P := h452RawPrefixFromOrdinaryHalfCounts R RP
  have Q := h452RawQCalibratedSuffix j x y L LL (h452RawOlderBeforeMarkFromHalfCounts j L LP) YP
  have E : U.length+6=j+360 := by omega
  have PF : U.length+1=j+355 := by omega
  exact bH452LaterD2ThroughVirtualSecondCut j x y z s1 s2 s3 s4 s5 s6 h g l U L R
    J LU LL LR Split Y G F Mark P (by simpa only [E,PF] using Q) H

#print axioms bH452LaterD2ThroughVirtualSecondCutOfHalfCounts
end
end BB6.H452
