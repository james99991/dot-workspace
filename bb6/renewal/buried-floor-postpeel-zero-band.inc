section
set_option exponentiation.threshold 4096
/-- Right clock slots written in the reverse order in which the
zero descent reads them. -/
def dTwoPostPeelDescGeo (k : Nat) : List Nat → Prop
  | [] => True
  | w::R => w%2=1 ∧ k*4^R.length+1≤w ∧ dTwoPostPeelDescGeo k R

theorem dTwoPostPeelReverseDeposit (k : Nat) (R : List Nat)
    (H : dTwoFloorDepositBudget k R.reverse) : dTwoPostPeelDescGeo k R := by
  induction R with
  | nil => trivial
  | cons w R ih =>
    rw [List.reverse_cons] at H
    obtain ⟨A,B⟩ := (dTwoFloorDepositAppend k R.reverse [w]).1 H
    have Z : _ ∧ _ ∧ True := B
    change w%2=1 ∧ k*4^R.reverse.length+1≤w ∧ True at Z
    rw [List.length_reverse] at Z
    exact ⟨Z.1,Z.2.1,ih A⟩

def dTwoPostPeelSlots (W : List Nat) : List Nat := W.map (fun w => (w-5)/2)

@[simp] theorem dTwoPostPeelSlots_length (W : List Nat) :
    (dTwoPostPeelSlots W).length=W.length := by simp [dTwoPostPeelSlots]

theorem dTwoPostPeelDepositsFromDepth (v w : Nat) (U : List Nat)
    (B : dTwoPostPeelDescGeo 4 (v::U)) :
    postPeelO2Deposits ((v-5)/2) (dTwoPostPeelSlots (U++[w])) := by
  induction U generalizing v with
  | nil =>
    change postPeelO2Reserve 0+1≤2*((v-5)/2)+3 ∧ True
    exact ⟨by simp [postPeelO2Reserve],trivial⟩
  | cons u U ih =>
    obtain ⟨E,V,B0⟩ := B
    change postPeelO2Reserve (dTwoPostPeelSlots (U++[w])).length +1≤2*((v-5)/2)+3 ∧
      postPeelO2Deposits ((u-5)/2) (dTwoPostPeelSlots (U++[w]))
    refine ⟨?_,ih u B0⟩
    rw [dTwoPostPeelSlots_length,List.length_append,show [w].length=1 from rfl]
    have K := postPeelO2ReserveClosed (U.length+1)
    rw [Nat.pow_succ] at K
    have P : 1≤(4:Nat)^U.length := Nat.one_le_pow _ _ (by decide)
    simp only [List.length_cons,Nat.pow_succ] at V
    omega

/-- All 351 repeat guards for the measured zero band follow from
the one positional reserve at its beginning. No individual core
is tested or assumed here. -/
theorem dTwoPostPeelBudgetFromBand (u v p q w : Nat) (U : List Nat)
    (B : dTwoPostPeelDescGeo 4 (u::v::U))
    (P0 : p%2=1) (PQ : 4*4^((u::v::U).length+1)+1≤p) (Q : q%2=1) :
    let S := dTwoPostPeelSlots (U++[w])
    postPeelO2Budget ((v-5)/2) S [u,p-10,q+40] := by
  let S := dTwoPostPeelSlots (U++[w])
  have L : S.length=U.length+1 := by simp [S]
  have F : ClockBudget (postPeelO2Reserve S.length) [u,p-10,q+40] := by
    obtain ⟨Odd,N,B⟩ := B
    have K := postPeelO2ReserveClosed S.length
    rw [L,Nat.pow_succ] at K
    have K' : postPeelO2Reserve S.length+2=8*4^U.length := by rw [L]; omega
    simp only [List.length_cons,Nat.pow_succ] at PQ N
    have V : 1≤(4:Nat)^U.length := Nat.one_le_pow _ _ (by decide)
    exact ⟨Odd,by omega,by omega,by omega,by change (q+40)%2=1; omega⟩
  exact dTwoPostPeelO2BudgetOfReserve ((v-5)/2) S [u,p-10,q+40] (by simp) F
    (dTwoPostPeelDepositsFromDepth v w U B.2.2)

theorem dTwoPostPeelRepeatClock (p : Nat) (ps R : List Nat) (H : 2≤R.length) :
    let f := postPeelO2Result p ps R
    f.1.length=R.length+ps.length ∧
    f.2+7*ps.length+9*4^R.length=9*4^(R.length+ps.length) := by
  induction ps generalizing p R with
  | nil => simp [postPeelO2Result]
  | cons q qs ih =>
    let S := (2*p+3)::clockSweep 6 R
    have L : S.length=R.length+1 := by simp [S,Nat.add_comm]
    have HS : 2≤S.length := by omega
    obtain ⟨T,F⟩ := ih q S HS
    let r := R.length-1
    have E : r+1=R.length := by dsimp [r]; omega
    have EC : shortCount r+7+coreCount r+18+7=27*4^R.length := by
      have A := shortCount_formula r
      have B := coreCount_formula r
      rw [←E,Nat.pow_succ]
      omega
    have P : 9*4^S.length=36*4^R.length := by rw [L,Nat.pow_succ]; omega
    have P1 : S.length+qs.length=R.length+(q::qs).length := by simp only [L,List.length_cons]; omega
    rw [P,P1] at F
    rw [P1] at T
    change (postPeelO2Result q qs S).1.length=R.length+(q::qs).length ∧
      shortCount r+7+coreCount r+18+(postPeelO2Result q qs S).2+
      7*(q::qs).length+9*4^R.length=9*4^(R.length+(q::qs).length)
    simp only [List.length_cons] at F ⊢
    exact ⟨T,by omega⟩

#print axioms dTwoPostPeelReverseDeposit
#print axioms dTwoPostPeelDepositsFromDepth
#print axioms dTwoPostPeelBudgetFromBand
#print axioms dTwoPostPeelRepeatClock
end
section
set_option exponentiation.threshold 4096

def dTwoPostPeelRawFold (W : List Nat) (T : List (TokL × Nat)) :=
  W.foldr (fun w L => (.O,1)::(.W,w)::L) T

def dTwoPostPeelRawFrame (W : List Nat) (T : List (TokL × Nat)) :=
  match W with | [] => T | w::R => (.O,2)::(.W,w)::dTwoPostPeelRawFold R T

theorem bH452PostPeelZeroPuts {n : Nat} (w : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (W : 2≤w) (B : ∀ c∈A, c%2=1 ∧ 5≤c)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,w)::T,oddRelayFeed (A++1::R)⟩) :
    MacroAt (n+7*A.length) ⟨.mBR,dTwoPostPeelRawFrame (A.reverse++[w]) T,oddRelayFeed (1::R)⟩ := by
  induction A generalizing n w T with
  | nil => exact H
  | cons a A ih =>
    obtain ⟨O,M⟩ := B a (by simp)
    have Ea : 2*((a-5)/2)+5=a := by omega
    have Ew : w-2+2=w := by omega
    let V : List (TokR × Nat) := match A++1::R with | [] => [] | c::cs => (.W,c)::corePack cs
    have J : oddRelayFeed (a::(A++1::R))=(.O,0)::(.Z,0)::(.O,0)::(.W,a)::(.O,1)::V := by
      cases A <;> rfl
    have P := (coreEnter (w-2) ((a-5)/2) T V (by
      rw [Ew,Ea,←J]; exact H)).1
    rw [Ea,Ew] at P
    have K := ih (n:=n+7) a ((.O,1)::(.W,w)::T) (by omega)
      (by intro c C; exact B c (by simp [C])) P
    have EK : n+7+7*A.length=n+7*(a::A).length := by simp only [List.length_cons]; omega
    rw [EK] at K
    have EF : dTwoPostPeelRawFrame ((a::A).reverse++[w]) T=
        dTwoPostPeelRawFrame (A.reverse++[a]) ((.O,1)::(.W,w)::T) := by
      rw [List.reverse_cons]
      cases S : A.reverse with
      | nil => rfl
      | cons c S =>
        simp [dTwoPostPeelRawFrame,dTwoPostPeelRawFold,List.foldr_append,List.append_assoc]
    simpa only [EF] using K

private theorem dTwoPostPeelSlotsFold (U : List Nat) (T : List (TokL × Nat))
    (O : ∀ w∈U, w%2=1 ∧ 5≤w) :
    dTwoPostPeelRawFold U T =
      (dTwoPostPeelSlots U).foldr (fun c S => (.O,1)::(.W,2*c+5)::S) T := by
  induction U with
  | nil => rfl
  | cons w U ih =>
    obtain ⟨P,Q⟩ := O w (by simp)
    have E : 2*((w-5)/2)+5=w := by omega
    change (.O,1)::(.W,w)::dTwoPostPeelRawFold U T =
     (.O,1)::(.W,2*((w-5)/2)+5)::(dTwoPostPeelSlots U).foldr (fun c S => (.O,1)::(.W,2*c+5)::S) T
    rw [E,ih (by intro a H; exact O a (by simp [H]))]

private theorem dTwoPostPeelGeoSlots (U : List Nat) (B : dTwoPostPeelDescGeo 4 U) :
    ∀ w∈U, w%2=1 ∧ 5≤w := by
  induction U with
  | nil => simp
  | cons c U ih =>
    obtain ⟨P,Q,B⟩ := B
    intro w M
    rcases List.mem_cons.mp M with rfl | M
    · have X : 1≤(4:Nat)^U.length := Nat.one_le_pow _ _ (by decide)
      exact ⟨P,by omega⟩
    · exact ih B w M

/-- At the zero band, one positional budget suffices for the entire
zero descent, the singleton reentry, and the complete homogeneous
transfer of all but one of the resulting left words. -/
theorem bH452PostPeelZeroBand {n : Nat} (u v p q w : Nat) (A U : List Nat)
    (T : List (TokL × Nat)) (Z : A.reverse=u::v::U) (WO : w%2=1) (W : 5≤w)
    (B : ClockBudget 4 (A++(4*4^A.length+1)::[p,q]))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,w)::T,oddRelayFeed (A++[1,p,q])⟩) :
    let S := dTwoPostPeelSlots (U++[w])
    let f := postPeelO2Result ((v-5)/2) S [u,p-10,q+40]
    MacroAt (n+7*A.length+708+f.2)
      ⟨.mBR,postPeelO2Left ((((v-5)/2)::S).getLast?.getD 0) [] T,oddRelayFeed f.1⟩ := by
  obtain ⟨B0,BR⟩ := (dTwoFloorBudgetPrefix 4 A ((4*4^A.length+1)::[p,q]) (by simp)).1 B
  have BZ := dTwoPostPeelReverseDeposit 4 A.reverse (by simpa only [List.reverse_reverse] using B0)
  rw [Z] at BZ
  obtain ⟨Po,Ps,Qo⟩ := BR.2.2
  change q%2=1 at Qo
  have PA : 4*4^(A.length+1)+1≤p := by
    rw [Nat.pow_succ]; omega
  have LU : A.length=(u::v::U).length := by rw [←List.length_reverse (as:=A),Z]
  have P17 : 17≤p := by
    have K : 4≤(4:Nat)^(A.length+1) :=
      Nat.pow_le_pow_right (by decide : 0<4) (by omega : 1≤A.length+1)
    omega
  have HH : ∀ c∈A, c%2=1 ∧ 5≤c := by
    intro c HC
    apply dTwoPostPeelGeoSlots (u::v::U) BZ c
    rw [←Z,List.mem_reverse]
    exact HC
  have D := bH452PostPeelZeroPuts w A [p,q] T (by omega) HH H
  rw [Z] at D
  have Q1 : 2*(q/2)+1=q := by omega
  have P1 : 2*((p-3)/2)+3=p := by omega
  have Pu : u%2=1 ∧ 5≤u := dTwoPostPeelGeoSlots _ BZ _ (by simp)
  have Pv : v%2=1 ∧ 5≤v := dTwoPostPeelGeoSlots _ BZ _ (by simp)
  let L := dTwoPostPeelRawFold (U++[w]) T
  have U1 : u-2+2=u := by omega
  have U2 : 2*((u-3)/2)+3=u := by omega
  have V2 : 2*((v-5)/2)+5=v := by omega
  have P2 : 2*((p-13)/2)+13=p := by omega
  have P10 : 2*((p-13)/2)+3=p-10 := by omega
  have R := bTallTwoWordReentry (u-2) ((p-3)/2) (q/2) ((.O,1)::(.W,v)::L) [] (by
    simpa [U1,P1,Q1,L,dTwoPostPeelRawFrame,dTwoPostPeelRawFold,oddRelayFeed,corePack] using D)
  have C := bH452PostPeelBootstrap ((p-13)/2) (q/2) ((u-3)/2) ((v-5)/2) L (by
    simpa only [P1,P2,Q1,U1,U2,V2,oddRelayFeed,corePack] using R)
  have HF : ∀ x∈U++[w], x%2=1 ∧ 5≤x := by
    intro x M
    rcases List.mem_append.mp M with M | M
    · exact dTwoPostPeelGeoSlots U BZ.2.2.2.2 x M
    · simp only [List.mem_singleton] at M; rw [M]; exact ⟨WO,W⟩
  have F := dTwoPostPeelSlotsFold _ T HF
  change L=(dTwoPostPeelSlots (U++[w])).foldr (fun c S => (.O,1)::(.W,2*c+5)::S) T at F
  have Q40 : 2*(q/2)+41=q+40 := by omega
  rw [F,U2,P10,Q40] at C
  have BB := dTwoPostPeelBudgetFromBand u v p q w U BZ Po (LU ▸ PA) Qo
  have X := bH452PostPeelO2Repeat ((v-5)/2) (dTwoPostPeelSlots (U++[w])) [u,p-10,q+40] T
    (by simp) BB C
  simpa only [show (14:Nat)+694=708 by decide,Nat.add_assoc] using X

#print axioms bH452PostPeelZeroPuts
#print axioms bH452PostPeelZeroBand
end
