import MixedRawMargin
import MixedCutLastSource
import MixedInheritedCutAt
namespace BB6.H452
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
private theorem h452Normalize33AgeSnoc (i v : Nat) (V : List Nat) :
    h452Normalize33Age i (V++[v]) =
      h452Normalize33Age i V++[v-h452Normalize33Reserve (i+V.length)] := by
  induction V generalizing i with
  | nil => simp [h452Normalize33Age]
  | cons h V ih =>
    simp only [List.cons_append,h452Normalize33Age,ih,List.length_cons]
    rw [show i+1+V.length=i+(V.length+1) by omega]

private theorem h452Normalize33WritesLength (a b c d : Nat) (W : List Nat) :
    (h452Normalize33Writes a b c d W).length=W.length := by
  induction W generalizing a b c d with
  | nil => rfl
  | cons e W ih => simp only [h452Normalize33Writes,List.length_cons,ih]

theorem bH452NormalizeRestartThroughSecondCutStripMarginDouble {n : Nat}
    (X Xv : H452Normalize33Tape) (W : List Nat) (a b p : Nat)
    (Same : Xv.b=X.b ∧ Xv.c=X.c ∧ Xv.d=X.d)
    (GV : h452Normalize33Guards Xv W)
    (DV : let Y := h452Normalize33Result Xv W
       Y.a=p+30 ∧ 120≤Y.p ∧ ClockBudget 1008 Y.R ∧ Y.R≠[])
    (P0v : (2*Xv.p+13)::Xv.R=[16*4^(W.length+2)-3,17])
    (MV : 2*Xv.a+1=64*4^W.length-3)
    (G : h452Normalize33Guards X W)
    (D : let Y := h452Normalize33Result X W
      Y.a=p+30 ∧ Y.b=b+8 ∧ Y.c=a+1 ∧ Y.d=0 ∧ 88≤Y.p ∧
        ClockBudget 752 Y.R ∧ Y.R≠[])
    (K0 : 366≤W.length+1)
    (P0 : (2*X.p+13)::X.R=[16*4^(W.length+2)-3,17])
    (M0 : 2*X.a+1=64*4^W.length-76250534*4^353-3)
    (Lead : 67108864≤2*b+2)
    (Paid : ∃ h W', W=h::W' ∧ h452Normalize33UniformPaid 67108864 (X.b-1) X.c (X.d-1) h W')
    (H : MacroAt n (h452Normalize33Frame X W [(.O,1)])) :
    let k := W.length+1
    let D0 : Nat := 4^(k+1)
    let w : Nat := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
      ClockBudget 4 (A++[D0+1,4*D0+1,48*D0+1]) ∧ h452UniformDeposit 4 67108864 A ∧
      A=h452NormalizeCutOld b X.a X.b X.c X.d W ∧
      A.getLast?.getD 0=2*(X.b-1)+1-(48*4^(W.length-1)-4) ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed (A++[w,4*D0+1,48*D0+1])⟩ := by
  let Y := h452Normalize33Result X W
  let U := (2*Y.p+1)::clockSweep 48 Y.R
  let k := W.length+1
  let D0 : Nat := 4^(k+1)
  let w : Nat := D0-76250534*4^353+1
  obtain ⟨A,B,C,DD,HY,HR,NY⟩ := D
  change Y.a=p+30 at A
  change Y.b=b+8 at B
  change Y.c=a+1 at C
  change Y.d=0 at DD
  change 88≤Y.p at HY
  obtain ⟨t,Eq,J⟩ := bH452NormalizeTallShortSweep X W [(.O,1)] G H
  have K := bH452NormalizeTallShort33 Y.a Y.b Y.c Y.d Y.p Y.R [(.O,1)] NY
    (clockBudgetMono (by decide : 48≤752) _ HR) J
  have SU : ClockBudget 704 (clockSweep 48 Y.R) := clockBudgetSweep 48 704 Y.R (by decide) HR
  have NU : clockSweep 48 Y.R≠[] := by
    intro E
    have L := clockSweep_length 48 Y.R
    rw [E] at L
    exact NY (List.length_eq_zero_iff.mp L.symm)
  have U176 : ClockBudget 176 U := by
    dsimp [U]
    cases E : clockSweep 48 Y.R with
    | nil => exact (NU E).elim
    | cons h R => exact ⟨by omega,by omega,E ▸ SU⟩
  have A' : 2*Y.a+1=2*p+61 := by omega
  have B' : 2*Y.b+2=2*b+18 := by omega
  have C' : 2*Y.c+3=2*a+5 := by omega
  have D' : 2*Y.d=0 := by omega
  have Turn := bH452NormalizeTopThroughSecondCut b a p U (by simp [U]) U176 (by
      simpa only [A',B',C',D',U,Nat.add_assoc] using K)
  have NX : X.R≠[] := by
    intro E
    simp [E] at P0
  have AX : 6≤Y.a := by omega
  have V := h452Normalize33VectorOfAnchor X (W++[0]) NX (h452Normalize33AnchorSnoc X W 0 G AX)
  rw [h452Normalize33ResultSnoc] at V
  change (2*(Y.a-6)+13)::U =
    h452Normalize33Age 0 (h452Normalize33Writes X.a X.b X.c X.d (W++[0])).reverse ++
    clockSweep (h452Normalize33Reserve (W++[0]).length) ((2*X.p+13)::X.R) at V
  have KW : List.length (List.append W [0])=k := by simp [k]
  have WV : 2*(Y.a-6)+13=2*p+61 := by omega
  rw [WV,P0] at V
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at V
  obtain ⟨S,LS,HS⟩ : ∃ S, S.length=W.length ∧
     h452Normalize33Writes X.a X.b X.c X.d (W++[0])=(2*X.a+1)::S := by
    cases W with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons e W =>
      exact ⟨_,by simp [h452Normalize33WritesLength],rfl⟩
  rw [HS,List.reverse_cons,h452Normalize33AgeSnoc,List.length_reverse,LS,Nat.zero_add]
    at V
  let P := h452Normalize33Age 0 S.reverse
  have PL : P.length+1=k := by
    have LL : ∀ i V, (h452Normalize33Age i V).length=V.length := by
      intro i V
      induction V generalizing i with
      | nil => rfl
      | cons h V ih => simp only [h452Normalize33Age,List.length_cons,ih]
    simp only [P,LL,List.length_reverse,LS,k]
  have F := h452NormalizeThreeCutRails k X.a P K0 PL (by
    have E : k-1=W.length := by simp [k]
    rw [E]
    exact M0)
  have YL : W.length=k-1 := by simp [k]
  rw [show h452Normalize33Reserve W.length=h452Normalize33Reserve (k-1) by rw [←YL]] at V
  change (2*p+61)::U =
    ((P++[2*X.a+1-h452Normalize33Reserve (k-1)])++
      clockSweep (h452Normalize33Reserve k) [16*D0-3,17]) at V
  let Head := (2*b+7)::sweepOlderPrefix 44 P
  have V' : clockSweep 44 ((2*p+61)::U)=
      (2*p+17)::clockSweep 176 U := by
    cases E : U with
    | nil => simp [U] at E
    | cons h R =>
      simp only [clockSweep,Nat.reduceMul,List.cons.injEq,and_true]
      omega
  have E : (2*p+17)::clockSweep 176 U=sweepOlderPrefix 44 P++[w,4*D0+1,48*D0+1] := by
    rw [←V',V]
    exact F
  have OP : (2*b+7)::(2*p+17)::clockSweep 176 U=Head++[w,4*D0+1,48*D0+1] := by
    rw [E]
    rfl
  have Laux (d : Nat) (R : List Nat) : (sweepOlderPrefix d R).length=R.length := by
    induction R generalizing d with
    | nil => rfl
    | cons h R ih => simp only [sweepOlderPrefix,List.length_cons,ih]
  have Len : Head.length=k := by
    simp only [Head,List.length_cons,Laux]
    omega
  let Yv := h452Normalize33Result Xv W
  let Uv := (2*Yv.p+1)::clockSweep 48 Yv.R
  obtain ⟨VA,VP,VRight,VNR⟩ := DV
  change Yv.a=p+30 at VA
  have XVN : Xv.R≠[] := by intro E; simp [E] at P0v
  have YA : 6≤Yv.a := by omega
  have VW := h452Normalize33VectorOfAnchor Xv (W++[0]) XVN (h452Normalize33AnchorSnoc Xv W 0 GV YA)
  rw [h452Normalize33ResultSnoc] at VW
  change (2*(Yv.a-6)+13)::Uv =
    h452Normalize33Age 0 (h452Normalize33Writes Xv.a Xv.b Xv.c Xv.d (W++[0])).reverse ++
    clockSweep (h452Normalize33Reserve (W++[0]).length) ((2*Xv.p+13)::Xv.R) at VW
  obtain ⟨SB,SC,SD⟩ := Same
  have HH : h452Normalize33Writes Xv.a Xv.b Xv.c Xv.d (W++[0])=(2*Xv.a+1)::S := by
    cases W with
    | nil =>
      simp only [List.nil_append,h452Normalize33Writes,List.cons.injEq,true_and] at HS ⊢
      exact HS
    | cons h W =>
      simp only [List.cons_append,h452Normalize33Writes,List.cons.injEq,true_and] at HS ⊢
      rw [SB,SC,SD]
      exact HS
  have WVA : 2*(Yv.a-6)+13=2*p+61 := by omega
  rw [WVA,P0v,HH,List.reverse_cons,h452Normalize33AgeSnoc,List.length_reverse,LS,Nat.zero_add] at VW
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at VW
  rw [show h452Normalize33Reserve W.length=h452Normalize33Reserve (k-1) by rw [←YL]] at VW
  change (2*p+61)::Uv = ((P++[2*Xv.a+1-h452Normalize33Reserve (k-1)])++
      clockSweep (h452Normalize33Reserve k) [16*D0-3,17]) at VW
  have FV := h452NormalizeThreeCutRailsOfDeficit k Xv.a 0 P (by omega) PL (by
    have H : 1≤(4:Nat)^(k+1) := Nat.one_le_pow _ _ (by decide)
    have H' : (4:Nat)^1≤4^(k+1) := Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega)
    omega) (by rw [←YL,Nat.sub_zero]; exact MV)
  have VUv : Uv≠[] := by simp [Uv]
  have VF : clockSweep 44 ((2*p+61)::Uv)=(2*p+17)::clockSweep 176 Uv := by
    cases E : Uv with
    | nil => exact (VUv E).elim
    | cons h R =>
      simp only [clockSweep,Nat.reduceMul,List.cons.injEq,and_true]
      omega
  have VE : (2*p+17)::clockSweep 176 Uv=sweepOlderPrefix 44 P++[D0+1,4*D0+1,48*D0+1] := by
    rw [←VF,VW]
    simpa only [Nat.sub_zero] using FV
  have VB := h452NormalizeTopOutputVirtualBudget p b Yv.p Yv.R VNR VRight VP
  change ClockBudget 4 ((2*b+7)::(2*p+17)::clockSweep 176 Uv) at VB
  rw [VE] at VB
  rw [OP] at Turn
  have EH : h452UniformDeposit 4 67108864 Head := by
    obtain ⟨h,W',E0,U0⟩ := Paid
    have WS : S=h452Normalize33Writes (X.b-1) X.c (X.d-1) h (W'++[0]) := by
      rw [E0,List.cons_append,h452Normalize33Writes] at HS
      exact (List.cons.inj HS).2.symm
    rw [show Head=(2*b+7)::sweepOlderPrefix 44 (h452Normalize33Age 0 S.reverse) from rfl,WS]
    exact h452MixedCutUniformFromRaw b 67108864 (X.b-1) X.c (X.d-1) h W' U0 Lead
  have TLast : Head.getLast?.getD 0=2*(X.b-1)+1-(48*4^(W.length-1)-4) := by
    obtain ⟨h,W',E0,U0⟩ := Paid
    have WS : S=h452Normalize33Writes (X.b-1) X.c (X.d-1) h (W'++[0]) := by
      rw [E0,List.cons_append,h452Normalize33Writes] at HS
      exact (List.cons.inj HS).2.symm
    have S0 : S≠[] := by
      intro N
      rw [N,List.length_nil] at LS
      omega
    have SP : S.head?.getD 0=2*(X.b-1)+1 := by
      rw [WS]
      cases W' <;> rfl
    have NS : sweepOlderPrefix 44 P≠[] := by
      intro N
      have R := Laux 44 P
      rw [N,List.length_nil] at R
      omega
    change ((2*b+7)::sweepOlderPrefix 44 P).getLast?.getD 0=_
    rw [List.getLast?_cons_of_ne_nil NS,←LS]
    exact h452NormalizeCutLastOfHead X.b S S0 SP
  have Layout : Head=h452NormalizeCutOld b X.a X.b X.c X.d W := by
    have FS : h452NormalizeCutWrites X.a X.b X.c X.d W=S := by
      unfold h452NormalizeCutWrites
      rw [HS]
      rfl
    unfold h452NormalizeCutOld
    rw [FS]
  exact ⟨_,Head,by omega,Len,VB,EH,Layout,TLast,Turn⟩

#print axioms bH452NormalizeRestartThroughSecondCutStripMarginDouble
end BB6.H452
