import H452NextLateStripFunding
import H452NextLateDonorBalances
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- Compose the actual raw input ancestry with the three-round
    readout. A retained deposit at right-aligned depth q+2 loses
    exactly 17 units of geometric reserve. -/
theorem h452MarkedRetainedDepthDebit (q p u d w : Nat)
    (Q : 2≤q)
    (Slot : 2*u=p-(48*4^q+1))
    (Deposit : d+1=2*u)
    (Out : w=d+1-(768*4^(q-2)-4)) :
    w=(p+3+44*4^(q+1))-17*4^(q+2) := by
  have E : 4^q=(4:Nat)^(q-2)*16 := by
    exact (congrArg (fun q : Nat => (4:Nat)^q) (show q=(q-2)+2 by omega)).trans (Nat.pow_add 4 _ _)
  have Pos : 1≤(4:Nat)^(q-2) := Nat.one_le_pow _ _ (by decide)
  rw [Nat.pow_succ (4:Nat) q,show (4:Nat)^(q+2)=4^q*16 by rw [Nat.pow_add],E]
  rw [E] at Slot
  omega

/-- Read the chronological source at the reverse deposit index.
    The two unused left anchors and the absolute final word are not
    part of the D vector. -/
theorem h452MarkedDepositPullback (j b c d e z q : Nat) (U S : List Nat)
    (J : 17≤j) (LU : U.length=j+366) (SL : S.length+4=j)
    (Layout : U.drop 365=(b::c::d::e::S)++[z-1])
    (Pos : ∀ i : Nat, i<j+1 → 1≤U[365+i]?.getD 0)
    (Lo : 2≤q) (Hi : q<j) :
    let W := (S.map (fun v => v+1))++[z,0]
    let D := (h452Normalize33Writes (b-1) c d (e+1) W).reverse
    q-2<D.length ∧ D[q-2]?.getD 0+1=2*U[365+(j-1-q)]?.getD 0 := by
  intro W D
  let V := b::c::d::e::S
  have VL : V.length=j := by simp [V]; omega
  have DL : D=((V.take (S.length+2)).map (fun v => 2*(v-1)+1)).reverse := by
    exact congrArg List.reverse (h452LateRestartWrites b c d e z S)
  have TL : (V.take (S.length+2)).length=j-2 := by simp [VL,List.length_take]; omega
  have Len : D.length=j-2 := by simp only [DL,List.length_reverse,List.length_map,TL]
  have K : q-2<D.length := by omega
  have I : j-1-q<S.length+2 := by omega
  have Va : j-1-q<V.length := by omega
  have E : (V.take (S.length+2)).length-1-(q-2)=j-1-q := by omega
  have Re : D[q-2]?.getD 0=2*(V[j-1-q]'Va-1)+1 := by
    rw [DL]
    have K0 : q-2<((V.take (S.length+2)).map (fun v => 2*(v-1)+1)).reverse.length := by simp only [List.length_reverse,List.length_map,TL]; omega
    rw [List.getElem?_eq_getElem K0,Option.getD_some]
    simp only [List.getElem_reverse,List.length_map,List.getElem_map,E,List.getElem_take]
  have Rd : V[j-1-q]'Va=U[365+(j-1-q)]?.getD 0 := by
    have H := congrArg (fun A : List Nat => A[j-1-q]?.getD 0) Layout
    simpa only [V,List.getElem?_drop,List.getElem?_append_left Va,List.getElem?_eq_getElem Va,Option.getD_some] using H.symm
  have P := Pos (j-1-q) (by omega)
  exact ⟨K,by rw [Re,Rd]; omega⟩

private theorem localWritesLength (a b c d : Nat) (W : List Nat) :
    (h452Normalize33Writes a b c d W).length=W.length := by
  induction W generalizing a b c d with
  | nil => rfl
  | cons h W ih => simp only [h452Normalize33Writes,List.length_cons,ih]

theorem h452MarkedDonorRetainedReadout
    (j b c d e z q : Nat) (U S Raw R : List Nat)
    (J : 17≤j) (LU : U.length=j+366) (SL : S.length+4=j)
    (Layout : U.drop 365=(b::c::d::e::S)++[z-1])
    (Fund : H452StripTailPaid j U)
    (Source : H452StripRawTailReads j Raw U)
    (Lo : 2≤q) (Hi : q<j)
    (N : R≠[])
    (B : ClockBudget (192*4^(j-1)-4) R)
    (Paid : let W := (S.map (fun v => v+1))++[z,0]
      let D := (h452Normalize33Writes (b-1) c d (e+1) W).reverse
      ∀ (i : Nat) (I : i<D.length), D[i]%2=1 ∧ 192*4^(i+1)-3≤D[i]) :
    let W := (S.map (fun v => v+1))++[z,0]
    let D := (h452Normalize33Writes (b-1) c d (e+1) W).reverse
    let V := sweepOlderPrefix 252 (h452Normalize33Age 0 D)++
      clockSweep (64*4^(D.length+1)-4) R
    let M := (V.reverse.map (fun x => (x-3)/2)).drop 1
    let Out := h452LateDebitWithCredit 1 256 M
    2*(Out[D.length+R.length-q]?.getD 0)+2 =
      (Raw[q-1]?.getD 0+3+44*4^(q+1))-17*4^(q+2) := by
  intro W D V M Out
  have WL : W.length=j-2 := by simp only [W,List.length_append,List.length_map,List.length_cons,List.length_nil]; omega
  have DL : D.length=j-2 := by simp only [D,List.length_reverse,localWritesLength,WL]
  have B0 : ClockBudget (192*4^(D.length+1)-4) R := by rwa [DL,show j-2+1=j-1 by omega]
  have P (x : Nat) (I : x<D.length) : D[x]%2=1 ∧ 192*4^(x+1)-3≤D[x] := by
    apply Paid x I
  obtain ⟨K,DR⟩ := h452MarkedDepositPullback j b c d e z q U S J LU SL Layout Fund.1 (by omega) Hi
  have D2 : q-2+1<D.length+R.length := by
    have G : R.length≠0 := by intro V; exact N (List.length_eq_zero_iff.mp V)
    omega
  have C := h452LateDonorColumnPhysical D R N B0 P (q-2) D2
  change 2*Out[D.length+R.length-2-(q-2)]?.getD 0+2=
    (if q-2<D.length then D[q-2]?.getD 0+1-(768*4^(q-2)-4)
       else R[q-2-D.length]?.getD 0+1-(192*4^(D.length+1)-4)*4^(q-2-D.length)) at C
  rw [ite_eq_left K,show D.length+R.length-2-(q-2)=D.length+R.length-q by omega] at C
  have _Tests := (h452StripRawTailSharp j Raw U Source q (by omega) Hi).1 (by
    have A := Fund.2.1 (j-1-q) (by omega)
    rw [show j-2-(j-1-q)=q-1 by omega] at A
    exact A)
  exact h452MarkedRetainedDepthDebit q _ _ _ _ (by omega) (Source q (by omega) Hi) DR C

def H452LateDeepDonorReads (j : Nat) (Source : List Nat)
    (X : H452Normalize33Tape) (W : List Nat) : Prop :=
  let R := (2*X.p+13)::X.R
  let D := (h452Normalize33Writes X.a X.b X.c X.d W).reverse
  let V := sweepOlderPrefix 252 (h452Normalize33Age 0 D)++
    clockSweep (64*4^(D.length+1)-4) R
  let M := (V.reverse.map (fun x => (x-3)/2)).drop 1
  let Out := h452LateDebitWithCredit 1 256 M
  ∀ q : Nat, 2≤q → q<j →
    2*(Out[D.length+R.length-q]?.getD 0)+2 =
      (Source[q-1]?.getD 0+3+44*4^(q+1))-17*4^(q+2)

def H452LateShallowDonorReads (g l u v w : Nat) (Source : List Nat) : Prop :=
  2*(u-96)+2=(Source[0]?.getD 0+707)-1088 ∧
  2*(v-24)+2=(2*g+178)-272 ∧
  2*(w-6)+2=(2*l+46)-68

/-- The final three nonzero-depth anchors pay the same 17-unit
    right-aligned debit. The depth-zero W2 is kept by the tape shape. -/
theorem h452MarkedDonorShallowAnchors
    (j g l t u v w : Nat) (U F Source : List Nat)
    (J : 17≤j) (LU : U.length=j+366)
    (Layout : U.drop 369=F++[t,u,v,w])
    (Fund : H452StripTailPaid j U)
    (RawTail : H452StripRawTailReads j Source U)
    (RawLeft : H452StripRawTailPays j g l Source U) :
    H452LateShallowDonorReads g l (u+1) (v+1) (w+1) Source := by
  have FL : F.length=j-7 := by
    have H := congrArg List.length Layout
    simp only [List.length_drop,LU,List.length_append,List.length_cons,List.length_nil] at H
    omega
  have Read (i : Nat) :
      U[369+(F.length+i)]?.getD 0=([t,u,v,w] : List Nat)[i]?.getD 0 := by
    have E := congrArg (fun A : List Nat => A[F.length+i]?.getD 0) Layout
    simpa only [List.getElem?_drop,List.getElem?_append_right (by omega : F.length≤F.length+i),
      Nat.add_sub_cancel_left] using E
  obtain ⟨_,U0,V0,W0⟩ := Fund.2.2 F t u v w Layout
  have Raw := RawTail 1 (by decide) (by omega)
  have EU := Read 1
  have EV := Read 2
  have EW := Read 3
  simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] at EU EV EW
  rw [←show 369+(F.length+1)=365+(j-1-1) by omega,EU] at Raw
  have A := RawLeft.1.1
  have B := RawLeft.1.2
  rw [←show 369+(F.length+2)=j+364 by omega,EV] at A
  rw [←show 369+(F.length+3)=j+365 by omega,EW] at B
  simp only [Nat.reduceSub,Nat.pow_one,Nat.reduceMul,Nat.reduceAdd] at Raw
  unfold H452LateShallowDonorReads
  exact ⟨by omega,by omega,by omega⟩

#print axioms h452MarkedRetainedDepthDebit
#print axioms h452MarkedDepositPullback
#print axioms h452MarkedDonorRetainedReadout
#print axioms h452MarkedDonorShallowAnchors
end BB6.H452
