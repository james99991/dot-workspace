import MixedInheritedCutAt
import H452F4ExactLeftRail
import ThinCalibratedWideLead
import ThinStartupTailAffine
import ThinBroadHealth
import MixedCalibratedDoubleStrip
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 4500000
set_option maxRecDepth 65536
private theorem h452PeelOddMapInverse (A : List Nat) (O : ∀ w∈A, w%2=1) :
    (A.map (fun v => (v-1)/2)).map (fun v => 2*v+1)=A := by
  induction A with
  | nil => rfl
  | cons h A ih =>
    have H := O h (by simp)
    have T : ∀ v∈A, v%2=1 := fun v M => O v (by simp [M])
    simp only [List.map_cons,ih T,show 2*((h-1)/2)+1=h by omega]
theorem bH452CalibratedPeelThroughStripSecondCutF4Accurate {n : Nat} {G : Prop}
    (j u a b c x x0 : Nat) (R : List Nat)
    (Ju : 3≤j) (U : 4≤u) (A0 : 35≤a) (L : 363≤R.length)
    (B : ClockBudget 32 (a::b::c::R++[x]))
    (LenR : R.length=j+363)
    (Old : ClockBudget (32*4^(j+14)+268435456) ((a::b::c::R++[x]).drop (j+14)))
    (Extra : h452UniformDeposit 32 67108864 (a::b::c::R))
    (Odd : ∀ w∈h452FirstPeelLayout u (a::b::c::R++[x]), w%2=1)
    (Head :
      let N := 4^(R.length-3)
      let C := 76250534*4^348
      (h452FirstPeelLayout u (a::b::c::R++[x])).take 5 =
        [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
         233472*N+64*C-881249,25600*N+16*C-34801])
    (Rail : (a::b::c::R)[j+361]'(by simp only [List.length_cons,LenR]; omega)=
      128*4^(j+360)+76250534*4^348-25)
    (CL : (a::b::c::R)[j+360]'(by simp only [List.length_cons,LenR]; omega)=480*4^(j+360)+76250534*4^347+2*x0+3)
    (C4 : (a::b::c::R)[j+362]'(by simp only [List.length_cons,LenR]; omega)=8704*4^(j+360)+76250534*4^349-317)
    (Broad : G → ∀ r : Nat, 4≤r → r≤347 →
      32*4^(j+13+r)+76250534*4^r+9≤((a::b::c::R).drop (j+13+r)).head?.getD 0)
    (Wide : ∀ (i : Nat) (I : i<(a::b::c::R).length), j-2≤i → i≤j+16 →
      32*4^i+8589934595≤(a::b::c::R)[i])
    (H : MacroAt n ⟨.mBR,passWidthStack (h452FirstPeelLayout u (a::b::c::R++[x]))
          [(.W,1),(.O,1)],[(.O,0)]⟩) :
    let k := R.length+3
    let D0 : Nat := 4^(k+1)
    let mark : Nat := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
      ClockBudget 4 (A++[D0+1,4*D0+1,48*D0+1]) ∧ h452UniformDeposit 4 67108864 A ∧
      dTwoFloorDepositBudget (4*4^(j+14)+268435456) (A.drop (j+14)) ∧
      A.getLast?.getD 0=4*4^(R.length+2)+76250534*4^352+2783241 ∧
      (A.drop (j+361)).head?.getD 0=16*4^(j+360)+76250534*4^348-25 ∧
      A[j+360]?.getD 0=452*4^(j+360)+76250534*4^347+2*x0+3 ∧
      A[j+362]?.getD 0=8256*4^(j+360)+76250534*4^349-317 ∧
      A[j+363]?.getD 0=24832*4^(j+360)+16*(76250534*4^348)-34801 ∧
      A[j+364]?.getD 0=230400*4^(j+360)+64*(76250534*4^348)-881249 ∧
      (G → ∀ (k : Nat) (I : j+13+k<A.length), 4≤k → k≤347 →
        4*4^(j+13+k)+76250534*4^k+9≤A[j+13+k]) ∧
      (∀ (i : Nat) (I : i<A.length), j-2≤i → i≤j+16 → 4*4^i+8589934595≤A[i]) ∧
      (∀ i : Nat, 1≤i → i+4≤j+366 → 32*4^i+1≤(a::b::c::R)[i]?.getD 0 →
        A[i]?.getD 0=(a::b::c::R)[i]?.getD 0-28*4^i) ∧
      A.head?.getD 0=(a::b::c::R).head?.getD 0-28 ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,2*(u-4)+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed (A++[mark,4*D0+1,48*D0+1])⟩ := by
  let V := (dTwoFloorDepositSweep 1024 R).reverse.drop 3
  let A := V.map (fun v => (v-1)/2)
  let v := (c-257)/2
  let w := (b-65)/2
  let z := (a-17)/2
  let y := u-2
  let W := A++[v,w,z,y,0]
  have Len : ∀ (k : Nat) (R : List Nat), (dTwoFloorDepositSweep k R).length=R.length := by
    intro k R
    induction R generalizing k with
    | nil => rfl
    | cons h R ih => simp [dTwoFloorDepositSweep,ih]
  have LA : A.length=R.length-3 := by simp [A,V,Len]
  have KG : 360≤A.length := by rw [LA]; omega
  have LR : 3≤R.length := by omega
  have P := ((dTwoFloorBudgetPrefix 32 (a::b::c::R) [x] (by simp)).1 B).1
  have O1 := dTwoFloorDepositBudgetAll 32 (a::b::c::R) P (by decide)
  have D := h452FirstPeelLayoutDropFive u x a b c R LR O1 (by omega)
  change ((h452FirstPeelLayout u (a::b::c::R++[x])).drop 5).map (fun v => (v-1)/2)=A++[v,w,z,y] at D
  have OB : ∀ w∈(h452FirstPeelLayout u (a::b::c::R++[x])).drop 5, w%2=1 :=
    fun w M => Odd w (List.mem_of_mem_drop M)
  have D' := h452PeelOddMapInverse _ OB
  rw [D] at D'
  have TA := List.take_append_drop 5 (h452FirstPeelLayout u (a::b::c::R++[x]))
  change (h452FirstPeelLayout u (a::b::c::R++[x])).take 5 = _ at Head
  rw [Head,←D'] at TA
  rw [←TA] at H
  have T := h452NormalizeTerminalLedger32 u (a::b::c::R) x (by omega) (by simp) B
  have LV : 3≤(dTwoFloorDepositSweep 1024 R).reverse.length := by simpa only [
    List.length_reverse,Len] using LR
  have F : (dTwoFloorDepositSweep 16 (a::b::c::R)).reverse.drop 3=
      V++[c-256,b-64,a-16] := by
    simp only [dTwoFloorDepositSweep,Nat.reduceMul,List.reverse_cons,List.append_assoc,
      List.cons_append,List.nil_append]
    rw [List.drop_append_of_le_length LV]
  rw [F] at T
  have TW : h452Normalize33WordThreshold W := by
    have H1 : (c-256-1)/2=v := by dsimp only [v]; omega
    have H2 : (b-64-1)/2=w := by dsimp only [w]; omega
    have H3 : (a-16-1)/2=z := by dsimp only [z]; omega
    simpa only [W,A,y,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append,H1,H2,H3] using T
  have TV := h452NormalizeTerminalLedger32252 u (a::b::c::R) x (by omega) (by simp) B
  have TU := h452StripTerminalWordThresholdDouble u (a::b::c::R) (by omega) (by simp) Extra
  rw [F] at TU
  have TUW : h452StripWordThresholdDouble W := by
    have H1 : (c-256-1)/2=v := by dsimp only [v]; omega
    have H2 : (b-64-1)/2=w := by dsimp only [w]; omega
    have H3 : (a-16-1)/2=z := by dsimp only [z]; omega
    simpa only [W,A,y,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append,H1,H2,H3] using TU
  rw [F] at TV
  have TVW : h452Normalize33WordThreshold252 W := by
    have H1 : (c-256-1)/2=v := by dsimp only [v]; omega
    have H2 : (b-64-1)/2=w := by dsimp only [w]; omega
    have H3 : (a-16-1)/2=z := by dsimp only [z]; omega
    simpa only [W,A,y,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append,H1,H2,H3] using TV
  obtain ⟨V0,W0,X0,Y0⟩ := h452PeelTerminalBottomBounds252 a b c u x R B A0 U
  have P0 : 881249≤(4:Nat)^A.length :=
    Nat.le_trans (by decide : 881249≤(4:Nat)^10)
      (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega))
  have C0 : 76250534*4^348≤16*4^A.length := by
    have E : 76250534*4^348≤16*4^360 := by decide
    exact Nat.le_trans E (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) KG))
  obtain ⟨QA,QB,QC,QD⟩ := h452NormalizeCalibratedInitialNeeds A.length (76250534*4^348) P0 C0
  have Nw : W.length=A.length+5 := by simp [W]
  have Pay := h452Normalize33LedgerOfThreshold _ _ _ _ W (by rw [Nw]; exact QA)
    (by rw [Nw]; exact QB) (by rw [Nw]; exact QC) (by rw [Nw]; exact QD) TW
  obtain ⟨QAV,QBV,QCV,QDV⟩ := h452NormalizeCalibratedInitialNeeds252 A.length (76250534*4^348) P0 C0
  have PayV := h452Normalize33LedgerOfThreshold252 _ _ _ _ W (by rw [Nw]; exact QAV)
    (by rw [Nw]; exact QBV) (by rw [Nw]; exact QCV) (by rw [Nw]; exact QDV) TVW
  let N := 4^A.length
  let C := 76250534*4^348
  let p := 131072*N-8
  let av := 32768*N-2
  let aa := 32768*N-512*C-2
  let bb := 8192*N+128*C+1391619
  let cc := 116736*N+32*C-440626
  let dd := 12800*N+8*C-17401
  obtain ⟨HE,E0,E1⟩ := h452PeelHeadHalfCounts N C P0 C0 (by dsimp only [C])
  have J := congrArg (List.take 5) HE
  change [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
    233472*N+64*C-881249,25600*N+16*C-34801]=[2*p+17,2*aa+5,2*bb+3,2*cc+3,2*dd+1] at J
  have At : MacroAt n ⟨.mBR,passWidthStack
      ([2*p+17,2*aa+5,2*bb+3,2*cc+3,2*dd+1]++(A++[v,w,z,y]).map (fun d => 2*d+1))
        [(.W,1),(.O,1)],[(.O,0)]⟩ := by
    rw [←J]
    simpa only [N,LA,C] using H
  change 2*p+13=262144*N-3 at E0
  change 2*aa+1=65536*N-1024*C-3 at E1
  have PP : 2*p+13=16*4^(A.length+7)-3 := by
    rw [E0,Nat.pow_add,show (4:Nat)^7=16384 by decide]
    change 262144*N-3=16*(N*16384)-3
    rw [show ∀ x : Nat, 16*(x*16384)=262144*x by intro x; omega]
  have FF : 1024*C=76250534*4^353 := by dsimp only [C]
  have MM : 2*aa+1=64*4^(A.length+5)-76250534*4^353-3 := by
    rw [E1,FF,Nat.pow_add,show (4:Nat)^5=1024 by decide]
    change 65536*N-76250534*4^353-3=64*(N*1024)-76250534*4^353-3
    rw [show ∀ x : Nat, 64*(x*1024)=65536*x by intro x; omega]
  have MV : 2*av+1=64*4^(A.length+5)-3 := by
    rw [Nat.pow_add,show (4:Nat)^5=1024 by decide]
    change 2*(32768*N-2)+1=64*(N*1024)-3
    have LL : 881249≤N := P0
    omega
  have UPaid : ∃ h W', W=h::W' ∧ h452Normalize33UniformPaid 67108864 (bb-1) cc (dd-1) h W' := by
    cases E : W with
    | nil => simp [E] at Nw
    | cons h W' =>
      have LL := congrArg List.length E
      simp only [Nw,List.length_cons] at LL
      rw [E] at TUW
      have CP : 33554432≤C := by decide +kernel
      have K := h452StripPaidAfterCalibrationDouble A.length C h W' (by omega) CP P0 TUW
      have EA : bb-1=8192*N+128*C+1391618 := by dsimp only [bb]; omega
      have ED : dd-1=12800*N+8*C-17402 := by dsimp only [dd]; omega
      exact ⟨h,W',rfl,by simpa only [EA,ED,cc,N] using K⟩
  have Lead : 67108864≤2*(z-9)+2 := by
    have X : 32+67108864+1≤a := Extra.2.1
    dsimp only [z]
    omega
  have S := bH452NormalizeBareThroughStripSecondCutDouble aa av bb cc dd p A v w z y
    V0 W0 X0 Y0 (by omega) PP MM MV Pay PayV Lead UPaid At
  have LK : A.length+6=R.length+3 := by rw [LA]; omega
  have EY : y-2=u-4 := by dsimp only [y]; omega
  obtain ⟨t,V,Pos,Len,B0,AM,Layout,Last,Out⟩ := S
  have E1 : A.length+5=R.length+2 := by rw [LA]; omega
  have ALast := h452CalibratedCutLastFormula A.length bb 0 (by rfl) (by dsimp only [bb]; omega)
  rw [ALast,E1] at Last
  have Am : A.length=j+360 := by rw [LA,LenR]; omega
  have WExact : W=((dTwoFloorDepositSweep 16 (a::b::c::R)).reverse.drop 3).map (fun n => (n-1)/2)++[u-2,0] := by
    rw [F]
    have H1 : (c-256-1)/2=v := by dsimp only [v]; omega
    have H2 : (b-64-1)/2=w := by dsimp only [w]; omega
    have H3 : (a-16-1)/2=z := by dsimp only [z]; omega
    simp only [W,A,y,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,H1,H2,H3]
  have Old' : ClockBudget (32*4^(j+14)+268435456) (((a::b::c::R).drop (j+14))++[x]) := by
    have Lt : j+14≤(a::b::c::R).length := by simp only [List.length_cons,LenR]; omega
    rwa [List.drop_append_of_le_length Lt] at Old
  have LastThree := h452CalibratedCutLastThreeStripDouble j (z-9) aa W (by rw [Nw,Am])
  change V=h452NormalizeCutOld (z-9) aa bb cc dd W at Layout
  have LastThree' : ∀ (i : Nat) (I : i<(h452NormalizeCutOld (z-9) aa bb cc dd W).length),
      j+14+349≤i → (h452NormalizeCutOld (z-9) aa bb cc dd W)[i]%2=1 ∧
        (4*4^(j+14)+268435456)*4^(i-(j+14))+1≤(h452NormalizeCutOld (z-9) aa bb cc dd W)[i] := by
    intro i I M
    have M0 : j+363≤i := by omega
    simpa only [N,Am,C,bb,cc,dd] using LastThree i (by simpa only [N,Am,C,bb,cc,dd] using I) M0
  have SS := h452CutOldStripSourceDouble (j+14) x (z-9) aa bb cc dd u (a::b::c::R) W
      (by simp only [List.length_cons,LenR]) (by simp only [List.length_cons,LenR,Nw,Am])
      (by omega) WExact Old' LastThree'
  have VRL : (a::b::c::R).length=j+366 := by simp only [List.length_cons,LenR]
  have EWL : (a::b::c::R).length=W.length+1 := by rw [VRL,Nw,Am]
  have I : j+361<(a::b::c::R).length := by omega
  have RO : (a::b::c::R)[j+361]'I%2=1 := by
    have H := h452BudgetAllOdd 32 (a::b::c::R++[x]) B
    apply H
    exact List.mem_append.mpr (Or.inl (List.getElem_mem I))
  obtain ⟨ReadI,Read⟩ := h452CalibratedCutRailRead j (z-9) aa bb cc dd u
    (a::b::c::R) W VRL EWL Rail RO WExact
  have ReadV : (V.drop (j+361)).head?.getD 0=16*4^(j+360)+76250534*4^348-25 := by
    rw [Layout,List.head?_drop,List.getElem?_eq_getElem ReadI,Option.getD_some]
    exact Read
  have Bwide : G → ∀ (k : Nat) (I : j+13+k<V.length), 4≤k → k≤347 →
      4*4^(j+13+k)+76250534*4^k+9≤V[j+13+k] := by
    intro Go
    have V0 := h452SecondCutOlderStartupMargins j (z-9) aa bb cc dd u (a::b::c::R) W VRL EWL ?_ WExact
    · simpa only [←Layout] using V0
    · intro k I K0 K1
      have P := h452BudgetAllOdd 32 (a::b::c::R++[x]) B _ (List.mem_append.mpr (Or.inl (List.getElem_mem I)))
      have H := Broad Go k K0 K1
      simpa only [List.head?_drop,List.getElem?_eq_getElem I,Option.getD_some] using And.intro P H
  have IL : j+360<(a::b::c::R).length := by omega
  have OL : (a::b::c::R)[j+360]'IL%2=1 := by
    exact h452BudgetAllOdd 32 (a::b::c::R++[x]) B _ (List.mem_append.mpr (Or.inl (List.getElem_mem IL)))
  have LeftP := h452CutF4LeftRail j x0 (z-9) aa bb cc dd u (a::b::c::R) W VRL EWL CL OL WExact
  have FL : V[j+360]'(by omega)=452*4^(j+360)+76250534*4^347+2*x0+3 := by simpa only [←Layout] using LeftP
  have I4 : j+362<(a::b::c::R).length := by omega
  have RO4 : (a::b::c::R)[j+362]'I4%2=1 := by
    exact h452BudgetAllOdd 32 (a::b::c::R++[x]) B _ (List.mem_append.mpr (Or.inl (List.getElem_mem I4)))
  have P4 := h452CutFixedStartupFour j (z-9) aa bb cc dd u (a::b::c::R) W VRL EWL C4 RO4 WExact
  have F4 : V[j+362]'(by omega)=8256*4^(j+360)+76250534*4^349-317 := by simpa only [←Layout] using P4
  have WLC : W.length=j+365 := by rw [Nw,Am]
  obtain ⟨P5,P6⟩ := h452CalibratedSecondCutTwoTail j (z-9) aa W WLC
  have F5 : V[j+363]'(by omega)=24832*4^(j+360)+16*(76250534*4^348)-34801 := by
    rw [List.getElem_of_eq Layout (by omega : j+363<V.length)]
    simpa only [N,Am,C,bb,cc,dd] using P5
  have F6 : V[j+364]'(by omega)=230400*4^(j+360)+64*(76250534*4^348)-881249 := by
    rw [List.getElem_of_eq Layout (by omega : j+364<V.length)]
    simpa only [N,Am,C,bb,cc,dd] using P6
  have LAwide : ∀ (i : Nat) (I : i<V.length), j-2≤i → i≤j+16 → 4*4^i+8589934595≤V[i] := by
    have H := h452CalibratedWideLeadToCut j (z-9) aa bb cc dd u (a::b::c::R) W Ju VRL EWL ?_ WExact
    · simpa only [←Layout] using H
    · intro i I M K
      exact ⟨h452BudgetAllOdd 32 (a::b::c::R++[x]) B _ (List.mem_append.mpr (Or.inl (List.getElem_mem I))),
        Wide i I M K⟩
  rw [←Layout] at SS
  refine ⟨t,V,Pos,by simpa only [LK] using Len,by simpa only [LK] using B0,AM,SS,Last,ReadV,?_,?_,?_,?_,Bwide,LAwide,?_,?_,
    by simpa only [LK,EY] using Out⟩
  · simpa only [List.getElem?_eq_getElem (by omega : j+360<V.length),Option.getD_some] using FL
  · simpa only [List.getElem?_eq_getElem (by omega : j+362<V.length),Option.getD_some] using F4
  · simpa only [List.getElem?_eq_getElem (by omega : j+363<V.length),Option.getD_some] using F5
  · simpa only [List.getElem?_eq_getElem (by omega : j+364<V.length),Option.getD_some] using F6
  · intro i I0 I1 Pay
    have IC : i<(a::b::c::R).length := by omega
    have IV : i<V.length := by omega
    simp only [List.getElem?_eq_getElem IC,Option.getD_some] at Pay
    have OddI := h452BudgetAllOdd 32 (a::b::c::R++[x]) B _ (List.mem_append.mpr (Or.inl (List.getElem_mem IC)))
    have HH := h452InheritedCutAt (z-9) aa bb cc dd u (a::b::c::R) W i EWL I0
      (by omega) WExact OddI Pay
    rw [List.getElem?_eq_getElem IC,List.getElem?_eq_getElem IV,Option.getD_some,Option.getD_some]
    simpa only [Layout] using HH
  · rw [Layout]
    change 2*(z-9)+7=a-28
    have ZA : z=(a-16-1)/2 := rfl
    have O := h452BudgetAllOdd 32 (a::b::c::R++[x]) B a (by simp)
    omega
theorem bH452StripSecondCutOfCalibratedTerminalF4Accurate {n : Nat} {G : Prop}
    (j u x0 : Nat) (cS : List Nat)
    (Ju : 3≤j) (U : 4≤u) (L : cS.length=j+367)
    (B : ClockBudget 32 cS) (Top : 35≤cS.head?.getD 0)
    (Old : ClockBudget (32*4^(j+14)+268435456) (cS.drop (j+14)))
    (Extra : h452UniformDeposit 32 67108864 (cS.take (cS.length-1)))
    (Odd : ∀ w∈h452FirstPeelLayout u cS, w%2=1)
    (Head :
      let N := 4^(j+360)
      let C := 76250534*4^348
      (h452FirstPeelLayout u cS).take 5 =
        [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
         233472*N+64*C-881249,25600*N+16*C-34801])
    (Rail : (cS.drop (j+361)).head?.getD 0=128*4^(j+360)+76250534*4^348-25)
    (CL : (cS.drop (j+360)).head?.getD 0=480*4^(j+360)+76250534*4^347+2*x0+3)
    (C4 : (cS.drop (j+362)).head?.getD 0=8704*4^(j+360)+76250534*4^349-317)
    (Broad : G → ∀ r : Nat, 4≤r → r≤347 →
      32*4^(j+13+r)+76250534*4^r+9≤(cS.drop (j+13+r)).head?.getD 0)
    (Wide : ∀ (i : Nat) (I : i<cS.length), j-2≤i → i≤j+16 → 32*4^i+8589934595≤cS[i])
    (H : MacroAt n ⟨.mBR,passWidthStack (h452FirstPeelLayout u cS)
          [(.W,1),(.O,1)],[(.O,0)]⟩) :
    let k := j+366
    let D0 : Nat := 4^(k+1)
    let mark : Nat := D0-76250534*4^353+1
    ∃ (t : Nat) (A : List Nat), n≤t ∧ A.length=k ∧
      ClockBudget 4 (A++[D0+1,4*D0+1,48*D0+1]) ∧ h452UniformDeposit 4 67108864 A ∧
      dTwoFloorDepositBudget (4*4^(j+14)+268435456) (A.drop (j+14)) ∧
      A.getLast?.getD 0=4*4^(j+365)+76250534*4^352+2783241 ∧
      (A.drop (j+361)).head?.getD 0=16*4^(j+360)+76250534*4^348-25 ∧
      A[j+360]?.getD 0=452*4^(j+360)+76250534*4^347+2*x0+3 ∧
      A[j+362]?.getD 0=8256*4^(j+360)+76250534*4^349-317 ∧
      A[j+363]?.getD 0=24832*4^(j+360)+16*(76250534*4^348)-34801 ∧
      A[j+364]?.getD 0=230400*4^(j+360)+64*(76250534*4^348)-881249 ∧
      (G → ∀ (k : Nat) (I : j+13+k<A.length), 4≤k → k≤347 →
        4*4^(j+13+k)+76250534*4^k+9≤A[j+13+k]) ∧
      (∀ (i : Nat) (I : i<A.length), j-2≤i → i≤j+16 → 4*4^i+8589934595≤A[i]) ∧
      (∀ i : Nat, 1≤i → i+4≤j+366 → 32*4^i+1≤(cS)[i]?.getD 0 →
        A[i]?.getD 0=(cS)[i]?.getD 0-28*4^i) ∧
      A.head?.getD 0=cS.head?.getD 0-28 ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,2*(u-4)+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],
        oddRelayFeed (A++[mark,4*D0+1,48*D0+1])⟩ := by
  rcases List.eq_nil_or_concat cS with E | ⟨V,x,E⟩
  · simp [E] at L
  · rw [List.concat_eq_append] at E
    have VL := congrArg List.length E
    simp only [L,List.length_append,List.length_cons,List.length_nil] at VL
    cases V with
    | nil => simp at VL
    | cons a V =>
      cases V with
      | nil => simp at VL
      | cons b V =>
        cases V with
        | nil => simp at VL
        | cons c R =>
          have RL : R.length=j+363 := by
            simp only [List.length_cons] at VL
            omega
          rw [E] at B Top Old Extra Odd Head H
          have HA : 35≤a := by simpa only [List.cons_append,List.head?_cons,Option.getD_some] using Top
          have K : R.length-3=j+360 := by omega
          have Head' :
              let N := 4^(R.length-3)
              let C := 76250534*4^348
              (h452FirstPeelLayout u (a::b::c::R++[x])).take 5 =
                [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
                  233472*N+64*C-881249,25600*N+16*C-34801] := by
            simpa only [K] using Head
          have F : h452UniformDeposit 32 67108864 (a::b::c::R) := by
            have EL : (a::b::c::R++[x]).length-1=(a::b::c::R).length := by simp
            rwa [EL,List.take_append_of_le_length (Nat.le_refl _),List.take_length] at Extra
          have RI : j+361<(a::b::c::R).length := by simp only [List.length_cons,RL]; omega
          have RD : (a::b::c::R)[j+361]'RI=128*4^(j+360)+76250534*4^348-25 := by
            rw [E,List.head?_drop,List.getElem?_append_left RI,List.getElem?_eq_getElem RI,Option.getD_some] at Rail
            exact Rail
          have Cw : G → ∀ k : Nat, 4≤k → k≤347 →
              32*4^(j+13+k)+76250534*4^k+9≤((a::b::c::R).drop (j+13+k)).head?.getD 0 := by
            intro Go k K0 K1
            have KI : j+13+k<(a::b::c::R).length := by simp only [List.length_cons,RL]; omega
            have D := Broad Go k K0 K1
            simp only [E,List.head?_drop,List.getElem?_append_left KI] at D
            simpa only [List.head?_drop] using D
          have J4 : j+362<(a::b::c::R).length := by simp only [List.length_cons,RL]; omega
          have R4 : (a::b::c::R)[j+362]'J4=8704*4^(j+360)+76250534*4^349-317 := by
            rw [E,List.head?_drop,List.getElem?_append_left J4,List.getElem?_eq_getElem J4,Option.getD_some] at C4
            exact C4
          have JL : j+360<(a::b::c::R).length := by simp only [List.length_cons,RL]; omega
          have RLeft : (a::b::c::R)[j+360]'JL=480*4^(j+360)+76250534*4^347+2*x0+3 := by
            rw [E,List.head?_drop,List.getElem?_append_left JL,List.getElem?_eq_getElem JL,Option.getD_some] at CL
            exact CL
          have W0 : ∀ (i : Nat) (I : i<(a::b::c::R).length), j-2≤i → i≤j+16 →
              32*4^i+8589934595≤(a::b::c::R)[i] := by
            intro i I K M
            have IO : i<cS.length := by omega
            have H := Wide i IO K M
            simpa only [E,List.getElem_append_left I] using H
          have O := bH452CalibratedPeelThroughStripSecondCutF4Accurate j u a b c x x0 R Ju U HA (by omega) B RL Old F Odd Head' RD RLeft R4 Cw W0 H
          obtain ⟨t,A,nt,LA,B0,B1,DS,Last,MRail,FL,F4,F5,F6,AWide,Lead,Read,HeadRead,At⟩ := O
          have K : R.length+3=j+366 := by omega
          have KL : R.length+2=j+365 := by omega
          refine ⟨t,A,nt,by simpa only [K] using LA,by simpa only [K] using B0,
            B1,DS,by simpa only [KL] using Last,MRail,FL,F4,F5,F6,AWide,Lead,?_,?_,
            by simpa only [K] using At⟩
          · intro i I0 I1 Pay
            have I : i<(a::b::c::R).length := by simp only [List.length_cons]; omega
            have Raw := Read i I0 I1
            simp only [E,List.getElem?_append_left I] at Pay ⊢
            exact Raw Pay
          · simpa only [E,List.cons_append,List.head?_cons,Option.getD_some] using HeadRead

#print axioms bH452StripSecondCutOfCalibratedTerminalF4Accurate
end BB6.H452
