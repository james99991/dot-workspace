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
section
/-- Each deposited rail covers the remaining regular calls and the
chosen terminal reserve. For end reserve 188 the final right tail
gets 752, precisely the reserve for the extra 33 calls and top cut. -/
def h452Normalize33LeftPaidTo (q a b c d : Nat) : List Nat → Prop
  | [] => True
  | e::W =>
    6≤a ∧ 1≤b ∧ 1≤d ∧ h452Normalize33Reserve W.length+q*4^W.length≤2*a ∧
    h452Normalize33LeftPaidTo q (b-1) c (d-1) e W

theorem h452Normalize33GuardsAndEndBudget (q : Nat)
    (X : H452Normalize33Tape) (W : List Nat)
    (N : X.R≠[])
    (B : ClockBudget (h452Normalize33Reserve W.length+q*4^W.length) ((2*X.p+13)::X.R))
    (L : h452Normalize33LeftPaidTo q X.a X.b X.c X.d W) :
    let Y := h452Normalize33Result X W
    h452Normalize33Guards X W ∧ Y.R≠[] ∧ ClockBudget (4*q) Y.R := by
  induction W generalizing X with
  | nil =>
    have H : ClockBudget q ((2*X.p+13)::X.R) := by simpa [h452Normalize33Reserve] using B
    cases C : X.R with
    | nil => exact (N C).elim
    | cons h R =>
      rw [C] at H
      change True ∧ X.R≠[] ∧ ClockBudget (4*q) X.R
      refine ⟨trivial,N,?_⟩
      rw [C]
      exact H.2.2
  | cons e W ih =>
    obtain ⟨A,C,D,Pay,Left⟩ := L
    let V := (2*X.p+13)::X.R
    let J := h452Normalize33Reserve W.length+q*4^W.length
    have B' : ClockBudget (12+4*J) V := by
      have E : h452Normalize33Reserve (e::W).length+q*4^(e::W).length=12+4*J := by
        dsimp only [J]
        simp only [List.length_cons,h452Normalize33Reserve,Nat.pow_succ]
        rw [show q*(4^W.length*4)=4*(q*4^W.length) by ac_rfl]
        omega
      change ClockBudget _ V at B
      rwa [E] at B
    have B48 : ClockBudget 48 X.R := by
      cases C : X.R with
      | nil => exact (N C).elim
      | cons h R =>
        dsimp only [V] at B'
        rw [C] at B'
        exact clockBudgetMono (by omega : 48≤4*(12+4*J)) _ B'.2.2
    have Surv := clockBudgetSweep 12 (4*J) V (by decide) B'
    change ClockBudget (4*J) (clockSweep 12 ((2*X.p+13)::X.R)) at Surv
    rw [h452Normalize33Debit X.p X.R N] at Surv
    let Y := h452Normalize33Advance X e
    have NY : Y.R≠[] := by simp [Y,h452Normalize33Advance]
    have BY : ClockBudget J ((2*Y.p+13)::Y.R) := by
      have K : 2*(X.a-6)+13=2*X.a+1 := by omega
      change ClockBudget J ((2*(X.a-6)+13)::(2*X.p+1)::clockSweep 48 X.R)
      rw [K]
      exact ⟨by omega,by dsimp only [J]; omega,Surv⟩
    obtain ⟨M,Rest,Final⟩ := ih Y NY BY Left
    exact ⟨⟨⟨N,B48,A,C,D⟩,M⟩,Rest,Final⟩

theorem h452Normalize33InitialBudget188 (p k : Nat) (E : 2*p+13=16*4^(k+2)-3) :
    ClockBudget (h452Normalize33Reserve k+188*4^k) [2*p+13,17] := by
  have B := h452Normalize33ReserveClosed k
  have P : 16*4^(k+2)=256*4^k := by
    rw [Nat.pow_add,show (4:Nat)^2=16 by decide]
    omega
  have N : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
  change (2*p+13)%2=1 ∧ h452Normalize33Reserve k+188*4^k+1≤2*p+13 ∧ 17%2=1
  omega

#print axioms h452Normalize33GuardsAndEndBudget
#print axioms h452Normalize33InitialBudget188
end
section
/-- After five shifts the terminal left coordinates and the new
right head depend exclusively on the final five input words. -/
theorem h452Normalize33FiveFinal (X : H452Normalize33Tape) (W : List Nat)
    (v w x y z : Nat) :
    let Y := h452Normalize33Result X (W++[v,w,x,y,z])
    Y.a=w-2 ∧ Y.b=x-1 ∧ Y.c=y-1 ∧ Y.d=z ∧ Y.p=v-8 := by
  induction W generalizing X with
  | nil =>
    simp only [List.nil_append,h452Normalize33Result,h452Normalize33Advance]
    exact ⟨by omega,trivial,trivial,trivial,by omega⟩
  | cons h W ih => exact ih _

/-- Suffix-only test for choosing the free parameters of the
68-call proof after the last regular sweep. -/
theorem h452Normalize33FiveFinalReady (X : H452Normalize33Tape) (W : List Nat)
    (v w x y : Nat) (V : 96≤v) (B : 32≤w) (C : 9≤x) (D : 2≤y) :
    let Y := h452Normalize33Result X (W++[v,w,x,y,0])
    Y.a=(w-32)+30 ∧ Y.b=(x-9)+8 ∧ Y.c=(y-2)+1 ∧ Y.d=0 ∧ 88≤Y.p := by
  obtain ⟨A,H,I,J,K⟩ := h452Normalize33FiveFinal X W v w x y 0
  exact ⟨by omega,by omega,by omega,J,by omega⟩
#print axioms h452Normalize33FiveFinal
#print axioms h452Normalize33FiveFinalReady
end
section
set_option exponentiation.threshold 4096
/-- Reach the marked second cut using one left reserve ledger and
five terminal word checks; no separate right budget is assumed. -/
theorem bH452NormalizeRestartThroughSecondCutFromLedger {n : Nat}
    (X : H452Normalize33Tape) (V : List Nat) (v w x y : Nat)
    (V0 : 96≤v) (W0 : 32≤w) (X0 : 9≤x) (Y0 : 2≤y)
    (R : X.R=[17])
    (K0 : 366≤V.length+6)
    (P0 : 2*X.p+13=16*4^(V.length+7)-3)
    (M0 : 2*X.a+1=64*4^(V.length+5)-76250534*4^353-3)
    (L : h452Normalize33LeftPaidTo 188 X.a X.b X.c X.d (V++[v,w,x,y,0]))
    (H : MacroAt n (h452Normalize33Frame X (V++[v,w,x,y,0]) [(.O,1)])) :
    let k := V.length+6
    let D0 : Nat := 4^(k+1)
    let mark : Nat := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,2*(y-2)+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed (A++[mark,4*D0+1,48*D0+1])⟩ := by
  let W := V++[v,w,x,y,0]
  have Len : W.length=V.length+5 := by simp [W]
  have NN : X.R≠[] := by rw [R]; simp
  have E : 2*X.p+13=16*4^(W.length+2)-3 := by rwa [Len]
  have B : ClockBudget (h452Normalize33Reserve W.length+188*4^W.length) ((2*X.p+13)::X.R) := by
    rw [R]
    exact h452Normalize33InitialBudget188 X.p W.length E
  obtain ⟨G,NY,HR⟩ := h452Normalize33GuardsAndEndBudget 188 X W NN B L
  obtain ⟨EA,EB,EC,ED,EP⟩ := h452Normalize33FiveFinalReady X V v w x y V0 W0 X0 Y0
  have W0' : 366≤W.length+1 := by rw [Len]; omega
  have M0' : 2*X.a+1=64*4^W.length-76250534*4^353-3 := by rwa [Len]
  have S := bH452NormalizeRestartThroughSecondCut X W (y-2) (x-9) (w-32) G
    ⟨EA,EB,EC,ED,EP,HR,NY⟩ W0' (by rw [R,E]) M0' H
  simpa only [Len] using S
#print axioms bH452NormalizeRestartThroughSecondCutFromLedger
end
section
/-- Rewrite the bare alternating peel tape in the orientation
used by the regular sweep. Its unpaired final W2 becomes input 0. -/
theorem h452NormalizePeelPack (V : List Nat) :
    (.Z,1)::passWidthStack (V.map (fun v => 2*v+1)) [(.W,1),(.O,1)] =
      (V++[0]).foldr (fun d U => (.Z,1)::(.W,2*d+1)::U) [(.O,1)] := by
  induction V with
  | nil => rfl
  | cons h V ih =>
    simpa only [List.map_cons,passWidthStack,List.foldr_cons,List.cons_append] using
      congrArg (fun U : List (TokL × Nat) => (.Z,1)::(.W,2*h+1)::U) ih

theorem bH452NormalizePeelToTallShortFrame {n : Nat}
    (a b c d p : Nat) (V : List Nat)
    (H : MacroAt n ⟨.mBR,passWidthStack
      ([2*p+17,2*a+5,2*b+3,2*c+3,2*d+1]++V.map (fun v => 2*v+1))
      [(.W,1),(.O,1)],[(.O,0)]⟩) :
    MacroAt (n+332) (h452Normalize33Frame ⟨a,b,c,d,p,[17]⟩ (V++[0]) [(.O,1)]) := by
  let T := (.Z,1)::(.W,2*d+1)::(.Z,1)::
    passWidthStack (V.map (fun v => 2*v+1)) [(.W,1),(.O,1)]
  have Q : MacroAt n ⟨.mBR,(.W,2*(p+6)+5)::(.Z,1)::(.W,2*(a+1)+3)::(.Z,1)::
      (.W,2*(b+1)+1)::(.Z,1)::(.W,2*(c+1)+1)::T,[(.O,0)]⟩ := by
    simpa only [T,passWidthStack,List.cons_append,List.foldr_cons,List.nil_append,
      show 2*(p+6)+5=2*p+17 by omega,show 2*(a+1)+3=2*a+5 by omega,
      show 2*(b+1)+1=2*b+3 by omega,show 2*(c+1)+1=2*c+3 by omega] using H
  have E := bH452NormalizeBarePeelThroughRestart (p+6) (a+1) (b+1) (c+1) T Q
  simpa only [T,h452NormalizePeelPack,h452Normalize33Frame,
    show 2*(p+6)+1=2*p+13 by omega,show 2*(a+1)+2=2*a+4 by omega,
    show 2*(b+1)+1=2*b+3 by omega,show 2*(c+1)=2*c+2 by omega] using E
#print axioms h452NormalizePeelPack
#print axioms bH452NormalizePeelToTallShortFrame
end
section
set_option exponentiation.threshold 4096
/-- Start the complete second-cut path at the bare first-peel
configuration rather than at an independently prepared restart. -/
theorem bH452NormalizeBareThroughSecondCutFromLedger {n : Nat}
    (a b c d p : Nat) (V : List Nat) (v w x y : Nat)
    (V0 : 96≤v) (W0 : 32≤w) (X0 : 9≤x) (Y0 : 2≤y)
    (K0 : 366≤V.length+6)
    (P0 : 2*p+13=16*4^(V.length+7)-3)
    (M0 : 2*a+1=64*4^(V.length+5)-76250534*4^353-3)
    (L : h452Normalize33LeftPaidTo 188 a b c d (V++[v,w,x,y,0]))
    (H : MacroAt n ⟨.mBR,passWidthStack
      ([2*p+17,2*a+5,2*b+3,2*c+3,2*d+1]++(V++[v,w,x,y]).map (fun v => 2*v+1))
      [(.W,1),(.O,1)],[(.O,0)]⟩) :
    let k := V.length+6
    let D0 : Nat := 4^(k+1)
    let mark : Nat := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,2*(y-2)+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed (A++[mark,4*D0+1,48*D0+1])⟩ := by
  let X : H452Normalize33Tape := ⟨a,b,c,d,p,[17]⟩
  have K := bH452NormalizePeelToTallShortFrame a b c d p (V++[v,w,x,y]) H
  have K' : MacroAt (n+332) (h452Normalize33Frame X (V++[v,w,x,y,0]) [(.O,1)]) := by
    simpa only [X,List.append_assoc,List.cons_append,List.nil_append] using K
  obtain ⟨t,A,Pos,Len,At⟩ := bH452NormalizeRestartThroughSecondCutFromLedger X V v w x y
    V0 W0 X0 Y0 rfl K0 P0 M0 L K'
  exact ⟨t,A,by omega,Len,At⟩

#print axioms bH452NormalizeBareThroughSecondCutFromLedger
end
section
/-- Look ahead four shifts. Each currently visible half-count and
each future input word has an independent geometric threshold. -/
def h452Normalize33NeedA : Nat → Nat
  | 0 => 0
  | k+1 => 96*4^k-2
def h452Normalize33NeedB : Nat → Nat
  | 0 => 0
  | k+1 => 1+h452Normalize33NeedA k
def h452Normalize33NeedC : Nat → Nat
  | 0 => 0
  | k+1 => h452Normalize33NeedB k
def h452Normalize33NeedD : Nat → Nat
  | 0 => 0
  | k+1 => 1+h452Normalize33NeedC k
def h452Normalize33WordThreshold : List Nat → Prop
  | [] => True
  | h::W => h452Normalize33NeedD W.length≤h ∧ h452Normalize33WordThreshold W

theorem h452Normalize33LedgerOfThreshold (a b c d : Nat) (W : List Nat)
    (A : h452Normalize33NeedA W.length≤a) (B : h452Normalize33NeedB W.length≤b)
    (C : h452Normalize33NeedC W.length≤c) (D : h452Normalize33NeedD W.length≤d)
    (T : h452Normalize33WordThreshold W) :
    h452Normalize33LeftPaidTo 188 a b c d W := by
  induction W generalizing a b c d with
  | nil => trivial
  | cons e W ih =>
    obtain ⟨H,T⟩ := T
    simp only [List.length_cons,h452Normalize33NeedA] at A
    simp only [List.length_cons,h452Normalize33NeedB] at B
    simp only [List.length_cons,h452Normalize33NeedC] at C
    simp only [List.length_cons,h452Normalize33NeedD] at D
    have N : 1≤(4:Nat)^W.length := Nat.one_le_pow _ _ (by decide)
    have P := h452Normalize33ReserveClosed W.length
    exact ⟨by omega,by omega,by omega,by omega,ih _ _ _ _ (by omega) C (by omega) H T⟩

theorem h452Normalize33NeedDExplicit :
    h452Normalize33NeedD 0=0 ∧ h452Normalize33NeedD 1=1 ∧ h452Normalize33NeedD 2=1 ∧
    h452Normalize33NeedD 3=2 ∧ ∀ k, h452Normalize33NeedD (k+4)=96*4^k := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro k
  simp only [h452Normalize33NeedD,h452Normalize33NeedC,h452Normalize33NeedB,h452Normalize33NeedA]
  have N : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
  omega

#print axioms h452Normalize33LedgerOfThreshold
#print axioms h452Normalize33NeedDExplicit
end
section
/-- Convert the seven calibrated peel widths to the exact
half-count parameters of the forward regular-normalization frame. -/
theorem h452PeelHeadHalfCounts (n C : Nat)
    (N : 881249≤n) (C0 : C≤16*n) (Even : C%2=0) :
    let p := 131072*n-8
    let a := 32768*n-512*C-2
    let b := 8192*n+128*C+1391619
    let c := 116736*n+32*C-440626
    let d := 12800*n+8*C-17401
    let e := 4224*n+2*C-159
    let f := 32*n+C/2-13
    ((262144*n+1)::(65536*n+1-1024*C)::(16384*n+256*C+2783241)::
     (233472*n+64*C-881249)::(25600*n+16*C-34801)::(8448*n+4*C-317)::(64*n+C-25)::[]) =
      ((2*p+17)::(2*a+5)::(2*b+3)::(2*c+3)::(2*d+1)::(2*e+1)::(2*f+1)::[]) ∧
    2*p+13=262144*n-3 ∧ 2*a+1=65536*n-1024*C-3 := by
  dsimp only
  simp only [List.cons.injEq,and_true]
  repeat' apply And.intro
  all_goals omega
#print axioms h452PeelHeadHalfCounts
end
section
set_option exponentiation.threshold 4096
/-- The calibrated peel head automatically supplies the initial
clock and marked rail identities. Only the left ledger and terminal
bounds are still needed to execute the second-cut route. -/
theorem bH452NormalizeCalibratedPeelThroughSecondCut {n : Nat}
    (V : List Nat) (v w x y : Nat)
    (V0 : 96≤v) (W0 : 32≤w) (X0 : 9≤x) (Y0 : 2≤y)
    (K0 : 360≤V.length)
    (L :
      let N := 4^V.length
      let C := 76250534*4^348
      h452Normalize33LeftPaidTo 188 (32768*N-512*C-2)
        (8192*N+128*C+1391619) (116736*N+32*C-440626) (12800*N+8*C-17401)
        (V++[v,w,x,y,0]))
    (H :
      let N := 4^V.length
      let C := 76250534*4^348
      MacroAt n ⟨.mBR,passWidthStack
        ([262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
          233472*N+64*C-881249,25600*N+16*C-34801]++(V++[v,w,x,y]).map (fun d => 2*d+1))
        [(.W,1),(.O,1)],[(.O,0)]⟩) :
    let k := V.length+6
    let D0 : Nat := 4^(k+1)
    let mark : Nat := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,2*(y-2)+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed (A++[mark,4*D0+1,48*D0+1])⟩ := by
  let N := 4^V.length
  let C := 76250534*4^348
  let p := 131072*N-8
  let a := 32768*N-512*C-2
  let b := 8192*N+128*C+1391619
  let c := 116736*N+32*C-440626
  let d := 12800*N+8*C-17401
  have P : 881249≤N :=
    Nat.le_trans (by decide : 881249≤(4:Nat)^10)
      (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega))
  have C0 : C≤16*N := by
    have B : 76250534*4^348≤16*4^360 := by decide
    exact Nat.le_trans B (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) K0))
  have Even : C%2=0 := by
    have Q : ∀ a : Nat, 76250534*a=2*(38125267*a) := by intro a; omega
    exact Nat.mod_eq_zero_of_dvd ⟨38125267*4^348,Q (4^348)⟩
  obtain ⟨E,E0,E1⟩ := h452PeelHeadHalfCounts N C P C0 Even
  have J := congrArg (List.take 5) E
  change ((262144*N+1)::(65536*N+1-1024*C)::(16384*N+256*C+2783241)::
    (233472*N+64*C-881249)::(25600*N+16*C-34801)::[])=
    ((2*p+17)::(2*a+5)::(2*b+3)::(2*c+3)::(2*d+1)::[]) at J
  change MacroAt n ⟨.mBR,passWidthStack
    ([262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
          233472*N+64*C-881249,25600*N+16*C-34801]++(V++[v,w,x,y]).map (fun d => 2*d+1))
        [(.W,1),(.O,1)],[(.O,0)]⟩ at H
  rw [J] at H
  change 2*p+13=262144*N-3 at E0
  change 2*a+1=65536*N-1024*C-3 at E1
  have P0 : 2*p+13=16*4^(V.length+7)-3 := by
    rw [E0,Nat.pow_add,show (4:Nat)^7=16384 by decide]
    change 262144*N-3=16*(N*16384)-3
    rw [show ∀ x : Nat, 16*(x*16384)=262144*x by intro x; omega]
  have F : 1024*C=76250534*4^353 := by
    have E : (4:Nat)^353=4^348*1024 := by
      exact Nat.pow_add 4 348 5
    calc
      _ = 76250534*(4^348*1024) :=
        (by intro Z; ac_rfl : ∀ Z : Nat, 1024*(76250534*Z)=76250534*(Z*1024)) (4^348)
      _ = _ := congrArg (76250534 * ·) E.symm
  have M0 : 2*a+1=64*4^(V.length+5)-76250534*4^353-3 := by
    rw [E1,F,Nat.pow_add,show (4:Nat)^5=1024 by decide]
    change 65536*N-76250534*4^353-3=64*(N*1024)-76250534*4^353-3
    rw [show ∀ x : Nat, 64*(x*1024)=65536*x by intro x; omega]
  exact bH452NormalizeBareThroughSecondCutFromLedger a b c d p V v w x y
    V0 W0 X0 Y0 (by omega) P0 M0 L H
#print axioms bH452NormalizeCalibratedPeelThroughSecondCut
end
