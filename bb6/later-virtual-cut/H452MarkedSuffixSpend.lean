import H452NextLateFromTiedStrip
import H452NextLateTailDrift
import H452QuarterPhysical
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- Turn positional readouts into the compositional donor debit
    relation. Retention and positivity are needed at each position. -/
theorem h452SuffixSpentOfSubtraction (a k : Nat) (xs ys : List Nat)
    (Reads : ∀ d : Nat, 1≤d → d≤k → ∃ x y,
      xs.reverse[d]?=some x ∧ ys.reverse[d]?=some y ∧
        2≤y ∧ y=x-a*4^d) :
    DTwoSuffixSpent a k xs ys := by
  intro d D Z
  obtain ⟨x,y,X,Y,P,E⟩ := Reads d D Z
  refine ⟨x,y,X,Y,?_⟩
  rw [Nat.pow_succ]
  have C : a*(4^d*4)=4*(a*4^d) := by ac_rfl
  rw [C]
  omega

/-- Match the marked-return readout to an explicit incoming and
    outgoing physical width vector. The resulting relation composes
    with ordinary arcs and with shrink or growth of either front. -/
theorem h452MarkedSuffixSpentOfReadout
    (j g l u v w : Nat) (Source xs ys : List Nat)
    (J : 2≤j)
    (X : H452Normalize33Tape) (W : List Nat)
    (Shallow : H452LateShallowDonorReads g l u v w Source)
    (Deep : H452LateDeepDonorReads j Source X W)
    (X1 : xs.reverse[1]?=some (2*l+46))
    (X2 : xs.reverse[2]?=some (2*g+178))
    (X3 : xs.reverse[3]?=some (Source[0]?.getD 0+707))
    (Y1 : ys.reverse[1]?=some (2*(w-6)+2))
    (Y2 : ys.reverse[2]?=some (2*(v-24)+2))
    (Y3 : ys.reverse[3]?=some (2*(u-96)+2))
    (XD : ∀ q : Nat, 2≤q → q<j →
      xs.reverse[q+2]?=some (Source[q-1]?.getD 0+3+44*4^(q+1)))
    (YD : let R := (2*X.p+13)::X.R
      let D := (h452Normalize33Writes X.a X.b X.c X.d W).reverse
      let V := sweepOlderPrefix 252 (h452Normalize33Age 0 D)++
        clockSweep (64*4^(D.length+1)-4) R
      let M := (V.reverse.map (fun x => (x-3)/2)).drop 1
      let Out := h452LateDebitWithCredit 1 256 M
      ∀ q : Nat, 2≤q → q<j →
        ys.reverse[q+2]?=some (2*(Out[D.length+R.length-q]?.getD 0)+2)) :
    DTwoSuffixSpent 17 (j+1) xs ys := by
  apply h452SuffixSpentOfSubtraction
  intro d I K
  by_cases Sm : d≤3
  · have E : d=1 ∨ d=2 ∨ d=3 := by omega
    rcases E with rfl|rfl|rfl
    · exact ⟨_,_,X1,Y1,by omega,by simpa using Shallow.2.2⟩
    · exact ⟨_,_,X2,Y2,by omega,by simpa using Shallow.2.1⟩
    · exact ⟨_,_,X3,Y3,by omega,by simpa using Shallow.1⟩
  · let q := d-2
    have H0 : 2≤q := by dsimp [q]; omega
    have H1 : q<j := by dsimp [q]; omega
    have EQ : q+2=d := by dsimp [q]; omega
    rw [←EQ]
    exact ⟨_,_,XD q H0 H1,YD q H0 H1,by omega,Deep q H0 H1⟩

def h452MarkedYoungWidths (j g l : Nat) (Source : List Nat) : List Nat :=
  ([2,2*l+46,2*g+178]++ List.ofFn (fun i : Fin (j-1) =>
    Source[i.val]?.getD 0+3+44*4^(i.val+2))).reverse

def h452LateDonorOutColumns (X : H452Normalize33Tape) (W : List Nat) : List Nat :=
  let R := (2*X.p+13)::X.R
  let D := (h452Normalize33Writes X.a X.b X.c X.d W).reverse
  let Q := sweepOlderPrefix 252 (h452Normalize33Age 0 D)++
    clockSweep (64*4^(D.length+1)-4) R
  h452LateDebitWithCredit 1 256 ((Q.reverse.map (fun x => (x-3)/2)).drop 1)

def h452LateDonorPhysicalWidths (X : H452Normalize33Tape) (W : List Nat) (u v w h : Nat) :
    List Nat := (2*h+1)::((h452LateDonorOutColumns X W).map (fun a => 2*a+2)++
      [2*(u-96)+2,2*(v-24)+2,2*(w-6)+2,2])

private theorem lateWritesLen (a b c d : Nat) (W : List Nat) :
    (h452Normalize33Writes a b c d W).length=W.length := by
  induction W generalizing a b c d with
  | nil => rfl
  | cons h W ih => simp only [h452Normalize33Writes,List.length_cons,ih]

private theorem outColumnsLen (X : H452Normalize33Tape) (W : List Nat) :
    (h452LateDonorOutColumns X W).length=W.length+X.R.length := by
  simp only [h452LateDonorOutColumns,h452LateDebitWithCreditLength,List.length_drop,List.length_map,
    List.length_reverse,List.length_append,clockSweep_length,h452SweepOlderPrefixLength,
    h452LateAgeLength,lateWritesLen,List.length_cons]
  omega

theorem h452MarkedYoungReadoutSpend
    (j g l u v w h : Nat) (Source : List Nat) (X : H452Normalize33Tape) (W : List Nat)
    (J : 2≤j) (WL : W.length=j-2) (R : 1≤X.R.length)
    (Shallow : H452LateShallowDonorReads g l u v w Source)
    (Deep : H452LateDeepDonorReads j Source X W) :
    DTwoSuffixSpent 17 (j+1) (h452MarkedYoungWidths j g l Source)
      (h452LateDonorPhysicalWidths X W u v w h) := by
  let before := h452MarkedYoungWidths j g l Source
  let after := h452LateDonorPhysicalWidths X W u v w h
  let Out := h452LateDonorOutColumns X W
  let R0 := (2*X.p+13)::X.R
  let D := (h452Normalize33Writes X.a X.b X.c X.d W).reverse
  have B : before.reverse=[2,2*l+46,2*g+178]++ List.ofFn (fun i : Fin (j-1) =>
      Source[i.val]?.getD 0+3+44*4^(i.val+2)) := by simp only [before,h452MarkedYoungWidths,List.reverse_reverse]
  have A : after.reverse=[2,2*(w-6)+2,2*(v-24)+2,2*(u-96)+2]++
      (Out.reverse.map (fun a => 2*a+2)++[2*h+1]) := by
    simp only [after,h452LateDonorPhysicalWidths,Out,List.reverse_cons,List.reverse_append,
      ←List.map_reverse,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,List.append_assoc]
  have DL : D.length=W.length := by simp only [D,List.length_reverse,lateWritesLen]
  have RL : R0.length=X.R.length+1 := rfl
  have OL : Out.length=W.length+X.R.length := outColumnsLen X W
  apply h452MarkedSuffixSpentOfReadout j g l u v w Source before after J X W Shallow Deep
  · rw [B]; rfl
  · rw [B]; rfl
  · rw [B]
    have I : 0<j-1 := by omega
    simp only [List.cons_append,List.nil_append,List.getElem?_cons_succ,
      Nat.zero_add,show (44:Nat)*4^2=704 by decide]
    rw [List.getElem?_ofFn,dite_eq_left I]
    simp only [Nat.zero_add,show (44:Nat)*4^2=704 by decide,Option.some.injEq]
  · rw [A]; rfl
  · rw [A]; rfl
  · rw [A]; rfl
  · intro q low high
    rw [B]
    have Eq : q+2=(q-1)+3 := by omega
    have I : q-1<j-1 := by omega
    rw [Eq]
    simp only [List.cons_append,List.nil_append,List.getElem?_cons_succ,
      show (q-1)+3=(q-1+2)+1 by omega,show (q-1)+2=(q-1+1)+1 by omega]
    rw [List.getElem?_ofFn,dif_pos I,show q-1+2=q+1 by omega]
  · dsimp only
    intro q low high
    change after.reverse[q+2]?=some (2*Out[D.length+R0.length-q]?.getD 0+2)
    rw [A]
    have E : q+2=(q-2)+4 := by omega
    rw [E]
    simp only [List.cons_append,List.nil_append,List.getElem?_cons_succ,
      show q-2+4=(q-2+3)+1 by omega,show q-2+3=(q-2+2)+1 by omega,
      show q-2+2=(q-2+1)+1 by omega]
    have I : q-2<(Out.reverse.map (fun a => 2*a+2)).length := by simp only [List.length_map,List.length_reverse,OL]; omega
    have K : D.length+R0.length-q<Out.length := by omega
    rw [List.getElem?_append_left I,List.getElem?_eq_getElem I]
    rw [List.getElem?_eq_getElem K,Option.getD_some]
    simp only [List.getElem_map,List.getElem_reverse,OL,show W.length+X.R.length-1-(q-2)=D.length+R0.length-q by omega]

def h452StoredPhysicalWidths : List (TokL × Nat) → List Nat
  | [] => []
  | (.W,w)::T => (w+1)::h452StoredPhysicalWidths T
  | _::T => h452StoredPhysicalWidths T

private theorem turnPhysical (A : List Nat) (T : List (TokL × Nat)) :
    h452StoredPhysicalWidths (h452LateWideTurnStack A T)=
      A.map (fun v => 2*v+2)++h452StoredPhysicalWidths T := by
  induction A with
  | nil => rfl
  | cons h A ih =>
    simp only [h452LateWideTurnStack,List.foldr_cons,h452StoredPhysicalWidths,
      List.map_cons,List.cons_append]
    exact congrArg (List.cons (2*h+2)) ih

theorem h452LateDonorPhysicalTape (X : H452Normalize33Tape) (W : List Nat)
    (u v w h : Nat) (Tail : List (TokL × Nat))
    (Readout : H452LateDonorReadout X W u v w h Tail) :
    h452StoredPhysicalWidths ((.O,2)::(.W,2*h)::Tail)=
      h452LateDonorPhysicalWidths X W u v w h := by
  simp only [H452LateDonorReadout] at Readout
  rw [Readout.2]
  simp only [h452StoredPhysicalWidths,turnPhysical,List.map_append,List.map_cons,List.map_nil,
    List.cons_append,h452LateDonorPhysicalWidths,h452LateDonorOutColumns,List.length_reverse,lateWritesLen,List.append_assoc]
  rfl

private theorem geoPhysical (A : List Nat) :
    h452StoredPhysicalWidths (passWidthStack A passBase)=A.map (·+1)++[2] := by
  induction A with
  | nil => rfl
  | cons h A ih =>
    simp only [passWidthStack,List.foldr_cons,h452StoredPhysicalWidths,List.map_cons,List.cons_append]
    exact congrArg (List.cons (h+1)) ih

theorem h452GeoPhysicalRight (a h : Nat) (P : List Nat) (i : Nat) (I : i<P.length) :
    (h452StoredPhysicalWidths ((.O,2)::(.W,h)::passWidthStack (geoWidths a P) passBase)).reverse[i+1]?=
      some (a*4^i+2*P.reverse[i]'(by rwa [List.length_reverse])+2) := by
  simp only [h452StoredPhysicalWidths,geoPhysical,List.reverse_cons,List.reverse_append,
    List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,List.getElem?_cons_succ]
  have K : i<(((geoWidths a P).map (·+1)).reverse).length := by
    simpa only [List.length_reverse,List.length_map,h452GeoWidthPhysicalLength] using I
  have K0 : i<P.reverse.length := by rwa [List.length_reverse]
  rw [List.getElem?_append_left K,List.getElem?_eq_getElem K,List.getElem_reverse]
  simp only [List.length_map,List.getElem_map]
  have J : P.length-1-i<P.length := by omega
  have E := h452GeoWidthPhysicalAt a P (P.length-1-i) J
  rw [show P.length-1-(P.length-1-i)=i by omega] at E
  simp only [h452GeoWidthPhysicalLength,List.getElem_reverse]
  exact congrArg some E

/-- Only the youngest j+1 columns participate in this transport.
    Match their raw partition to the actual tape without assuming
    anything about the number or health of the older prefix. -/
theorem h452MarkedYoungInputMatches (j g l h : Nat) (Older R : List Nat)
    (J : 2≤j) (LR : j-1≤R.length)
    (Pos : ∀ i : Nat, i<j-1 → 1≤R.reverse[i]?.getD 0) :
    let S := R.reverse.map (fun v => 2*v-1)
    let T := (.O,2)::(.W,h)::passWidthStack (geoWidths 44 ((Older++R)++[g,l])) passBase
    ∀ d : Nat, 1≤d → d≤j+1 →
      (h452MarkedYoungWidths j g l S).reverse[d]?=(h452StoredPhysicalWidths T).reverse[d]? := by
  intro S T d P Z
  let Z0 := (Older++R)++[g,l]
  have Rev : Z0.reverse=l::g::(R.reverse++Older.reverse) := by
    simp only [Z0,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append]
  have K : d-1<Z0.length := by simp only [Z0,List.length_append,List.length_cons,List.length_nil]; omega
  have E := h452GeoPhysicalRight 44 h Z0 (d-1) K
  rw [show d-1+1=d by omega] at E
  change _=(h452StoredPhysicalWidths ((.O,2)::(.W,h)::passWidthStack (geoWidths 44 Z0) passBase)).reverse[d]?
  rw [E]
  simp only [h452MarkedYoungWidths,List.reverse_reverse]
  by_cases Sm : d≤2
  · have C : d=1 ∨ d=2 := by omega
    rcases C with rfl|rfl <;>
      simp only [List.cons_append,List.nil_append,List.getElem?_cons_succ,List.getElem?_cons_zero,
        Rev,List.getElem_cons_zero,List.getElem_cons_succ,Nat.reduceSub,Nat.pow_zero,Nat.pow_one,
        Nat.mul_one,Nat.reduceMul,Nat.add_assoc] <;> simp only [Option.some.injEq] <;> omega
  · let i := d-3
    have I : i<j-1 := by dsimp [i]; omega
    have I0 : i<R.reverse.length := by rw [List.length_reverse]; omega
    have IS : i<S.length := by simpa only [S,List.length_map] using I0
    have E0 : d=i+3 := by dsimp [i]; omega
    have E1 : d-1=i+2 := by dsimp [i]; omega
    have H := Pos i I
    rw [List.getElem?_eq_getElem I0,Option.getD_some] at H
    simp only [Rev,E1,List.getElem_cons_succ,List.getElem_append_left I0]
    rw [E0]
    simp only [List.cons_append,List.nil_append,List.getElem?_cons_succ,
      show i+3=(i+2)+1 by omega,show i+2=(i+1)+1 by omega]
    rw [List.getElem?_ofFn,dite_eq_left I,List.getElem?_eq_getElem IS,Option.getD_some]
    simp only [S,List.getElem_map,Option.some.injEq]
    rw [Nat.pow_add,show (4:Nat)^2=16 by decide]
    omega

theorem h452MarkedCompleteReturnSpent {n : Nat}
    (j g l h : Nat) (Raw Older R : List Nat)
    (J : 17≤j) (LR : j-1≤R.length)
    (Pos : ∀ i : Nat, i<j-1 → 1≤R.reverse[i]?.getD 0)
    (Ret : H452LateFundedReturn n j g l Raw (R.reverse.map (fun v => 2*v-1))) :
    ∃ (m H : Nat) (Tail : List (TokL × Nat)), n<m ∧
      MacroAt m ⟨.mEL,(.O,2)::(.W,2*H)::Tail,
        [(.W,1),(.O,1),(.W,4^(j+366)-1),(.O,1),(.W,9)]⟩ ∧
      DTwoSuffixSpent 17 (j+1)
        (h452StoredPhysicalWidths ((.O,2)::(.W,h)::passWidthStack (geoWidths 44 ((Older++R)++[g,l])) passBase))
        (h452StoredPhysicalWidths ((.O,2)::(.W,2*H)::Tail)) := by
  obtain ⟨m,H,Tail,Time,At,e,u,v,w,U,W,X,_,_,_,_,_,WL,RL,_,Readout,Deep,Shallow,_⟩ := Ret
  have P := h452MarkedYoungReadoutSpend j g l u v w H _ X W (by omega) WL (by omega) Shallow Deep
  have F := h452LateDonorPhysicalTape X W u v w H Tail Readout
  refine ⟨m,H,Tail,Time,At,?_⟩
  rw [F]
  intro d D Z
  obtain ⟨a,b,A,B,V⟩ := P d D Z
  exact ⟨a,b,(h452MarkedYoungInputMatches j g l h Older R (by omega) LR Pos d D Z).symm.trans A,B,V⟩

/-- The guarded marked machine return pays exactly 17 units on
    its youngest j+1 retained physical columns, as a relation on the
    actual input and output tapes. Its callers can directly compose
    this edge with ordinary arcs and further exceptional returns. -/
theorem bH452MarkedD2CompleteSuffixTransport {n : Nat}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 17≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 67109090≤44*4^1+2*g+2) (Floor : 70≤44*4^0+2*l+2)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (YP : 16*4^(j+360)≤y)
    (Deep : ∀ (i : Nat) (I : i<R.reverse.length), 10≤i →
      h452QuarterCredit 17 (i+4) (44*4^(i+2)+2*R.reverse[i]+2))
    (Bottom : ∀ (i : Nat) (I : i<R.reverse.length), i<11 →
      7*4^(i+4)/2+67108868≤44*4^(i+2)+2*R.reverse[i]+2)
    (Older : ∀ (i : Nat) (I : i<L.reverse.length),
      h452QuarterCredit 13 (j+17+i) (44*4^(j+15+i)+2*L.reverse[i]+2))
    (Head : 1045*(1024*4^(j+360))/8≤3*(1216*4^(j+360)+2*x-1)+775823)
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    let HH := 1216*4^(U.length+6)+2*x-2
    let Src := (.O,2)::(.W,HH)::(.Z,1)::
      passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase
    ∃ (m H : Nat) (Tail : List (TokL × Nat)), n<m ∧
      MacroAt m ⟨.mEL,(.O,2)::(.W,2*H)::Tail,
        [(.W,1),(.O,1),(.W,4^(j+366)-1),(.O,1),(.W,9)]⟩ ∧
      DTwoSuffixSpent 17 (j+1) (h452StoredPhysicalWidths Src)
        (h452StoredPhysicalWidths ((.O,2)::(.W,2*H)::Tail)) := by
  intro HH Src
  have Ret := bH452MarkedD2CompleteReturn j x y z s1 s2 s3 s4 s5 s6 h g l U L R
    J LU LL LR Split Y G Floor Mark YP Deep Bottom Older Head H
  have Pos : ∀ i : Nat, i<j-1 → 1≤R.reverse[i]?.getD 0 := by
    intro i I
    have K : i<R.reverse.length := by simp only [List.length_reverse,LR]; omega
    rw [List.getElem?_eq_getElem K,Option.getD_some]
    by_cases Q : i<11
    · have R0 := (h452NewPhysicalRawBottom i _).1 (Bottom i K Q)
      omega
    · have D := Deep i K (by omega)
      have V : h452QuarterCredit 15 (i+4) (44*4^(i+2)+2*R.reverse[i]+2) :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 15≤17)) D
      have R0 := (h452NewPhysicalRawQuarter i _).1 V
      have P := Nat.one_le_pow i (4:Nat) (by decide)
      omega
  have S := h452MarkedCompleteReturnSpent j g l HH _ (y::L++[h]) R J (by omega) Pos Ret
  have F : y::z::s1::s2::s3::s4::s5::s6::U=(((y::L++[h])++R)++[g,l]) := by
    rw [Split]
    simp only [List.cons_append,List.append_assoc,List.nil_append]
  change ∃ (m H : Nat) (Tail : List (TokL × Nat)), n<m ∧
    MacroAt m ⟨.mEL,(.O,2)::(.W,2*H)::Tail,
      [(.W,1),(.O,1),(.W,4^(j+366)-1),(.O,1),(.W,9)]⟩ ∧
    DTwoSuffixSpent 17 (j+1)
      (h452StoredPhysicalWidths ((.O,2)::(.W,HH)::(.Z,1)::
        passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase))
      (h452StoredPhysicalWidths ((.O,2)::(.W,2*H)::Tail))
  rw [F]
  exact S

#print axioms h452SuffixSpentOfSubtraction
#print axioms h452MarkedSuffixSpentOfReadout
#print axioms h452MarkedYoungReadoutSpend
#print axioms h452LateDonorPhysicalTape
#print axioms h452MarkedYoungInputMatches
#print axioms h452MarkedCompleteReturnSpent
#print axioms bH452MarkedD2CompleteSuffixTransport
end BB6.H452
