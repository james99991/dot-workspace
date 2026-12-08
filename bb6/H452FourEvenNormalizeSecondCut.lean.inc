private theorem h452NormalizeCutSweepMiddle (j b c : Nat) (A R : List Nat) :
    clockSweep j (A++b::c::R)=sweepOlderPrefix j A++
      (b-j*4^A.length)::clockSweep (4*(j*4^A.length)) (c::R) := by
  induction A generalizing j with
  | nil => simp only [sweepOlderPrefix,List.nil_append,List.length_nil,Nat.pow_zero,Nat.mul_one,clockSweep]
  | cons a A ih =>
    have E : clockSweep j ((a::A)++b::c::R)=(a-j)::clockSweep (4*j) (A++b::c::R) := by
      cases A <;> rfl
    rw [E,ih]
    simp only [sweepOlderPrefix,List.length_cons,Nat.pow_succ,List.cons_append]
    rw [show j*(4^A.length*4)=(4*j)*4^A.length by ac_rfl]

set_option linter.unusedSimpArgs false in
/-- At the second buried cut the run takes the first 68
calls of the later common top connector. It has not paid
the fourth tall core; the old right packet has paid 44. -/
theorem bH452NormalizeTopThroughSecondCut {n : Nat} (a b p : Nat) (R : List Nat) (N : R≠[])
    (B : ClockBudget 176 R)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+18)::(.Z,0)::(.W,2*b+5)::(.O,0)::(.W,0)::(.O,1)::[],
      oddRelayFeed ((2*p+61)::R)⟩) :
    MacroAt (n+(792*4^R.length-6))
      ⟨.mBR,(.O,2)::(.W,2*b+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed ((2*a+7)::(2*p+17)::clockSweep 176 R)⟩ := by
  let X := fun k => clockSweep k R
  have NX (k : Nat) : X k ≠ [] := by
    intro E
    have L := clockSweep_length k R
    change (X k).length=R.length at L
    rw [E] at L
    exact N (List.length_eq_zero_iff.mp L.symm)
  have D (k j : Nat) (K : k+j≤176) (Even : k%2=0) : ClockBudget j (X k) :=
    clockBudgetSweep k j R Even (clockBudgetMono K R B)
  have F (k : Nat) : (X k).length=R.length := clockSweep_length k R
  have B0 : ClockBudget 4 ((2*p+61)::R) := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h R => exact ⟨by omega,by omega,clockBudgetMono (by decide : 16≤176) _ B⟩
  have S1 : clockSweep 4 ((2*p+61)::R)=(2*p+57)::X 16 := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h R =>
      simp only [X,clockSweep,Nat.reduceMul,List.cons.injEq,and_true]
      omega
  have A1 := h452NormalizeFCore (2*a+16) (2*p+61) R
      [(.Z,0),(.W,2*b+5),(.O,0),(.W,0),(.O,1)] B0 H
  rw [S1] at A1
  have A2 := h452NormalizeTurnTopL18 a b p (corePack (X 16)) (by
    simpa [h452NormalizeFCoreOutput,Nat.add_assoc] using A1)
  have B2 : ClockBudget 2 ((2*a+17)::(2*p+57)::X 16) := by
    apply h452NormalizeTurnPairBudget _ _ _ _ (NX 16)
    · exact D 16 32 (by decide) (by decide)
    all_goals omega
  have A3 := h452NormalizeTurnShortCore (2*b+3) (2*a+17) ((2*p+57)::X 16)
    [(.O,0),(.W,0),(.O,1)] B2 A2
  rw [h452NormalizeTurnPairSweep _ _ _ _ (NX 16)] at A3
  have X48 : clockSweep 32 (X 16)=X 48 := by simp [X,clockSweep_add]
  rw [X48] at A3
  have A4 := h452NormalizeTurnTopL10 a b p (corePack (X 48)) (by
    simp only [h452NormalizeFCoreOutput,corePack] at A3
    have E1 : 2*a+17-2+1=2*a+16 := by omega
    have E2 : 2*p+57-4*2=2*p+49 := by omega
    simpa only [E1,E2] using A3)
  have B3 : ClockBudget 4 ((2*a+15)::(2*p+49)::X 48) := by
    apply h452NormalizeTurnPairBudget _ _ _ _ (NX 48)
    · exact D 48 64 (by decide) (by decide)
    all_goals omega
  have A5 := h452NormalizeFCore (2*b+2) (2*a+15) ((2*p+49)::X 48)
    [(.Z,0),(.W,0)] B3 A4
  rw [h452NormalizeTurnPairSweep _ _ _ _ (NX 48)] at A5
  have X112 : clockSweep 64 (X 48)=X 112 := by simp [X,clockSweep_add]
  rw [X112] at A5
  have A6 := h452NormalizeTurnTopL29 a b p (corePack (X 112)) (by
    simp only [h452NormalizeFCoreOutput,corePack] at A5
    have E1 : 2*a+15-4+1=2*a+12 := by omega
    have E2 : 2*p+49-4*4=2*p+33 := by omega
    simpa only [E1,E2,Nat.add_assoc,Nat.reduceAdd] using A5)
  have B4 : ClockBudget 4 ((2*a+11)::(2*p+33)::X 112) := by
    apply h452NormalizeTurnPairBudget _ _ _ _ (NX 112)
    · exact D 112 64 (by decide) (by decide)
    all_goals omega
  have A7 := h452NormalizeFCore (2*b+1) (2*a+11) ((2*p+33)::X 112)
    [(.O,1),(.W,0),(.Z,0),(.O,0)] B4 A6
  rw [h452NormalizeTurnPairSweep _ _ _ _ (NX 112)] at A7
  have X176 : clockSweep 64 (X 112)=X 176 := by simp [X,clockSweep_add]
  rw [X176] at A7
  have A8 := h452NormalizeTurnTopL7 a b p (corePack (X 176)) (by
    simp only [h452NormalizeFCoreOutput,corePack] at A7
    have E1 : 2*a+11-4+1=2*a+8 := by omega
    have E2 : 2*p+33-4*4=2*p+17 := by omega
    simpa only [E1,E2,Nat.add_assoc,Nat.reduceAdd] using A7)
  simp only [List.length_cons,F] at A8
  have P : 1≤(4:Nat)^R.length := Nat.one_le_pow _ _ (by decide)
  have C := coreCount_formula R.length
  have C' := coreCount_formula (R.length+1)
  have S := shortCount_formula (R.length+1)
  simp only [Nat.pow_succ] at C' S
  have W : n+coreCount R.length+18+shortCount (R.length+1)+10+
      coreCount (R.length+1)+29+coreCount (R.length+1)+7 =
      n+(792*4^R.length-6) := by omega
  rw [←W]
  simpa only [X,oddRelayFeed,corePack,Nat.add_assoc] using A8
#print axioms bH452NormalizeTopThroughSecondCut
section
/-- The two original right rails have exact widths before the
second cut, independent of the intervening deposit data. -/
theorem h452NormalizeTwoCutRails (k : Nat) (P : List Nat) (L : P.length=k) :
    let D : Nat := 4^(k+1)
    clockSweep 44 (P++clockSweep (h452Normalize33Reserve k) [16*D-3,17]) =
      sweepOlderPrefix 44 P++[4*D+1,48*D+1] := by
  let D : Nat := 4^(k+1)
  have D4 : D=4*4^k := by simp [D,Nat.pow_succ,Nat.mul_comm]
  have K := h452Normalize33ReserveClosed k
  have Ppos : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
  have E : clockSweep (h452Normalize33Reserve k) [16*D-3,17] =
      [15*D+1,4*D+1] := by
    simp only [clockSweep,List.cons.injEq,and_true]
    constructor <;> omega
  change clockSweep 44 (P++clockSweep (h452Normalize33Reserve k) [16*D-3,17])=_
  rw [E,h452NormalizeCutSweepMiddle,L]
  simp only [clockSweep,List.cons.injEq,List.append_assoc,List.singleton_append]
  have E1 : 15*D+1-44*4^k=4*D+1 := by omega
  have E2 : 4*D+1+4*(44*4^k)=48*D+1 := by omega
  rw [E1,E2]

/-- At the terminal peel frame, one literal macro makes an
empty-right entrance to the already checked restart. -/
theorem bH452NormalizeBarePeelThroughRestart {n : Nat} (a b c d : Nat)
    (T : List (TokL × Nat))
    (H : MacroAt n ⟨.mBR,(.W,2*a+5)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::
      (.Z,1)::(.W,2*d+1)::T,[(.O,0)]⟩) :
    MacroAt (n+332) ⟨.mBR,(.O,2)::(.W,2*b+2)::(.Z,0)::(.W,2*c+1)::(.O,0)::(.W,2*d)::T,
        oddRelayFeed [2*a+1,17]⟩ := by
  have B : MacroAt (n+1)
      ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+5)::(.Z,1)::(.W,2*b+3)::
        (.Z,1)::(.W,2*c+1)::(.Z,1)::(.W,2*d+1)::T,[]⟩ :=
    .next H (by core_step)
  exact bH452NormalizeEmptyThroughRestart a b c d T B
#print axioms h452NormalizeTwoCutRails
#print axioms bH452NormalizeBarePeelThroughRestart
end
section
set_option exponentiation.threshold 4096 in
/-- The oldest new deposit is the marked second-cut rail.
The next two rails are the surviving original ones. -/
theorem h452NormalizeThreeCutRails (k a : Nat) (P : List Nat)
    (K0 : 366≤k) (L : P.length+1=k)
    (A : 2*a+1=64*4^(k-1)-76250534*4^353-3) :
    let D : Nat := 4^(k+1)
    let w : Nat := D-76250534*4^353+1
    clockSweep 44
      ((P++[2*a+1-h452Normalize33Reserve (k-1)])++
        clockSweep (h452Normalize33Reserve k) [16*D-3,17]) =
      sweepOlderPrefix 44 P++[w,4*D+1,48*D+1] := by
  let D : Nat := 4^(k+1)
  let C : Nat := 76250534*4^353
  let q := 4^(k-1)
  have KP : k-1+1=k := by omega
  have Pq : (4:Nat)^k=4*q := calc
    (4:Nat)^k = 4^(k-1+1) := congrArg (fun z : Nat => (4:Nat)^z) KP.symm
    _ = 4*q := by simp only [q,Nat.pow_succ,Nat.mul_comm]
  have Dq : D=16*q := by
    dsimp [D]
    rw [Nat.pow_succ,Pq]
    omega
  have CP : C+2≤D := Nat.le_trans (by decide : C+2≤4^367)
      (Nat.pow_le_pow_right (by decide : 0<4) (by omega))
  have Cbig : 3≤C := by decide
  have qpos : 1≤q := Nat.one_le_pow _ _ (by decide)
  have F := h452Normalize33ReserveClosed k
  have G : h452Normalize33Reserve (k-1)+4=4*q := h452Normalize33ReserveClosed (k-1)
  have U : clockSweep (h452Normalize33Reserve k) [16*D-3,17]=[15*D+1,4*D+1] := by
    simp only [clockSweep,List.cons.injEq,and_true]
    constructor <;> omega
  have LL : P.length=k-1 := by omega
  change clockSweep 44
      ((P++[2*a+1-h452Normalize33Reserve (k-1)])++
        clockSweep (h452Normalize33Reserve k) [16*D-3,17]) =
      sweepOlderPrefix 44 P++[D-C+1,4*D+1,48*D+1]
  rw [U,List.append_assoc,List.singleton_append,h452NormalizeCutSweepMiddle,LL]
  simp only [clockSweep,List.cons.injEq,List.append_assoc]
  have E1 : 2*a+1-h452Normalize33Reserve (k-1)-44*4^(k-1)=D-C+1 := by
    change 2*a+1=64*q-C-3 at A
    change 2*a+1-h452Normalize33Reserve (k-1)-44*q=D-C+1
    omega
  have E2 : 15*D+1-4*(44*4^(k-1))=4*D+1 := by
    change 15*D+1-4*(44*q)=4*D+1
    omega
  have E3 : 4*D+1+4*(4*(44*4^(k-1)))=48*D+1 := by
    change 4*D+1+4*(4*(44*q))=48*D+1
    omega
  rw [E1,E2,E3]
#print axioms h452NormalizeThreeCutRails
end
section
def h452Normalize33Anchor (X : H452Normalize33Tape) : List Nat → Prop
  | [] => True
  | e::W => 6≤X.a ∧ h452Normalize33Anchor (h452Normalize33Advance X e) W

theorem h452Normalize33ResultSnoc (X : H452Normalize33Tape) (W : List Nat) (e : Nat) :
    h452Normalize33Result X (W++[e])=h452Normalize33Advance (h452Normalize33Result X W) e := by
  induction W generalizing X with
  | nil => rfl
  | cons h W ih => exact ih (h452Normalize33Advance X h)

theorem h452Normalize33AnchorSnoc (X : H452Normalize33Tape) (W : List Nat)
    (e : Nat) (G : h452Normalize33Guards X W) (A : 6≤(h452Normalize33Result X W).a) :
    h452Normalize33Anchor X (W++[e]) := by
  induction W generalizing X with
  | nil => exact ⟨A,trivial⟩
  | cons h W ih =>
    obtain ⟨⟨N,B,E,C,D⟩,G'⟩ := G
    exact ⟨E,ih (h452Normalize33Advance X h) G' A⟩

theorem h452Normalize33VectorOfAnchor (X : H452Normalize33Tape) (W : List Nat)
    (N : X.R≠[]) (P : h452Normalize33Anchor X W) :
    let Y := h452Normalize33Result X W
    (2*Y.p+13)::Y.R =
      h452Normalize33Age 0 (h452Normalize33Writes X.a X.b X.c X.d W).reverse ++
      clockSweep (h452Normalize33Reserve W.length) ((2*X.p+13)::X.R) := by
  induction W generalizing X with
  | nil => simp [h452Normalize33Result,h452Normalize33Writes,h452Normalize33Age,
      h452Normalize33Reserve,h452Normalize33SweepZero]
  | cons e W ih =>
    obtain ⟨A,P'⟩ := P
    let Z := h452Normalize33Advance X e
    let V := h452Normalize33Writes Z.a Z.b Z.c Z.d W
    let J := h452Normalize33Reserve W.length
    have NZ : Z.R≠[] := by simp [Z,h452Normalize33Advance]
    have T := ih Z NZ P'
    have M : (2*Z.p+13)::Z.R=(2*X.a+1)::clockSweep 12 ((2*X.p+13)::X.R) := by
      rw [h452Normalize33Debit X.p X.R N]
      change (2*(X.a-6)+13)::(2*X.p+1)::clockSweep 48 X.R=_
      rw [show 2*(X.a-6)+13=2*X.a+1 by omega]
    have Q : clockSweep J ((2*Z.p+13)::Z.R) =
        (2*X.a+1-J)::clockSweep (12+4*J) ((2*X.p+13)::X.R) := by
      rw [M]
      let S := clockSweep 12 ((2*X.p+13)::X.R)
      have NN : S≠[] := by
        intro F
        have K := clockSweep_length 12 ((2*X.p+13)::X.R)
        change S.length=_ at K
        simp [F] at K
      change clockSweep J ((2*X.a+1)::S)=_
      cases E : S with
      | nil => exact (NN E).elim
      | cons h R =>
        have F : clockSweep J ((2*X.a+1)::h::R)=(2*X.a+1-J)::clockSweep (4*J) (h::R) := rfl
        rw [F,←E,show S=clockSweep 12 ((2*X.p+13)::X.R) from rfl,clockSweep_add]
    change (2*(h452Normalize33Result Z W).p+13)::(h452Normalize33Result Z W).R =
      h452Normalize33Age 0 ((2*X.a+1)::V).reverse ++
        clockSweep (12+4*J) ((2*X.p+13)::X.R)
    change (2*(h452Normalize33Result Z W).p+13)::(h452Normalize33Result Z W).R =
       h452Normalize33Age 0 V.reverse ++ clockSweep J ((2*Z.p+13)::Z.R) at T
    rw [T,Q,List.reverse_cons,h452Normalize33AgeSnoc,
      List.length_reverse,show V.length=W.length from h452Normalize33WritesLength _ _ _ _ _,Nat.zero_add,
      List.append_assoc]
    rfl
#print axioms h452Normalize33VectorOfAnchor
end
section
set_option exponentiation.threshold 4096 in
set_option linter.unusedSimpArgs false in
/-- Compose the full post-peel tall/short sweep and the genuine
68-call prefix. Identify the marked rail and both old final rails
before asking whether the next core can execute. -/
theorem bH452NormalizeRestartThroughSecondCut {n : Nat}
    (X : H452Normalize33Tape) (W : List Nat) (a b p : Nat)
    (G : h452Normalize33Guards X W)
    (D : let Y := h452Normalize33Result X W
      Y.a=p+30 ∧ Y.b=b+8 ∧ Y.c=a+1 ∧ Y.d=0 ∧ 88≤Y.p ∧
        ClockBudget 752 Y.R ∧ Y.R≠[])
    (K0 : 366≤W.length+1)
    (P0 : (2*X.p+13)::X.R=[16*4^(W.length+2)-3,17])
    (M0 : 2*X.a+1=64*4^W.length-76250534*4^353-3)
    (H : MacroAt n (h452Normalize33Frame X W [(.O,1)])) :
    let k := W.length+1
    let D0 : Nat := 4^(k+1)
    let w : Nat := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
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
  rw [OP] at Turn
  exact ⟨_,Head,by omega,Len,Turn⟩
#print axioms bH452NormalizeRestartThroughSecondCut
end
