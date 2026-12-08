section
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
private theorem h452MixedClockSweepZero (R : List Nat) : clockSweep 0 R=R := by
  induction R with
  | nil => rfl
  | cons a R ih => cases R <;> simp [clockSweep,ih]

/-- From the second marked tall cut through the fixed mixed band.
The witnessed prefix is refined to the exact left token frame,
so no auxiliary lower bounds on the thirteen new deposits or
on the old suffix are assumed. -/
theorem bH452PostPeelCutThroughMixedBandControl {n : Nat}
    (j a : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (L : A.length=j+366) (q₀ : Nat) (ER : R=[4*4^(j+367)+1,q₀])
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
      oddRelayFeed (A++(4^(j+367)-dTwoPostPeelDef-1)::R)⟩) :
    ∃ (t a0 l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3 : Nat)
        (U : List (TokL × Nat)) (S : List Nat) (last : Nat),
      n≤t ∧ S.length=351 ∧ H452LeftLedger 4 a T (List.replicate j 3) a0 U ∧
      MacroAt t (h452PostBandMixedResult l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3
        ((.Z,0)::(.W,a0)::U) (S++[1220008542*4^352-1,last])) := by
  have LR : R.length=2 := by rw [ER]; rfl
  let w := 4^(j+367)-dTwoPostPeelDef-1
  have K : dTwoPostPeelDef+2≤(4:Nat)^(j+367) := Nat.le_trans
    (by decide +kernel : dTwoPostPeelDef+2≤4^367)
    (Nat.pow_le_pow_right (by decide : 0<4) (by omega))
  have J : dTwoPostPeelDef%2=0 := by decide +kernel
  have P : (4:Nat)^(j+367)%2=0 := by
    rw [Nat.pow_add,Nat.mul_mod,show (4:Nat)^367%2=0 by decide +kernel]
    simp
  have OW : w%2=1 := by dsimp only [w]; omega
  have N : R≠[] := by intro Z; simp [Z] at LR
  have DG : agedTallDigits A.length w=(List.replicate j 3++dTwoPostPeelFloor,1) := by
    rw [L]
    exact dTwoPostPeelDigits j
  obtain ⟨t,c,y,Z,Q,W,Nt,LZ,LQ,Oy,D0,D1,Cpar,D2,BZ,WZ,SZtail,DZ,Ledger,HZ⟩ :=
    bH452MarkedPrefixReserveDetailExact (j+14) a w 4 A R T (by omega) N OW
      (by decide) (by decide) V H
  have DS := h452PostBandDigitsSplit j
  have SF : (List.replicate j 3++h452PostBandFixedDigits).foldl (fun j k => 4*(j-k)) 4=305002136 := by
    rw [←DS.1]
    exact DS.2.2
  rw [DG] at Ledger BZ DZ
  simp only [DS.1,DS.2.1,SF] at Ledger BZ DZ
  obtain ⟨a0,U,L0,L1⟩ := Ledger.split
  rw [h452LeadingThreeSlope] at L1
  obtain ⟨l3,l7,l11,l13,l15,l19,l21,l23,l27,l29,l31,l35,l37,l41,LF⟩ :=
    dTwoPostPeelFixedLedgerShape L1
  have SZ : Z.length=352 := by omega
  have SQ : Q.length=2 := LQ.trans LR
  have Zy : y=1 := by rw [←SZ] at DZ; exact dTwoPostPeelOnlyZeroDigits Z.length y DZ
  have PQ : Q=[1220008544*4^352+1,q₀+16*(4^(j+367)-76250534*4^353)] := by
    rw [SZtail,Zy,ER]
    exact h452NormalizeBootstrapMiddleOfDeficit j q₀
  have W5 : 5≤c+2 := by
    have H := congrArg (fun (l : List (TokL × Nat)) => l[3]?.map Prod.snd) LF
    simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,
      List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.some.injEq] at H
    omega
  have Cpar' : c%2=1 := by
    rw [DG] at Cpar
    simp only [DS.1,List.foldl_append] at Cpar
    exact Cpar
  have ZN := List.length_reverse (as:=Z)
  cases E : Z.reverse with
  | nil => simp [E,SZ] at ZN
  | cons u S =>
    cases E' : S with
    | nil => simp [E,E',SZ] at ZN
    | cons v S =>
      rw [E'] at E
      cases Q with
      | nil => simp at SQ
      | cons p Q =>
        cases Q with
        | nil => simp at SQ
        | cons q Q =>
          have QQ : Q=[] := by simpa using SQ
          subst Q
          rw [Zy] at HZ
          change ClockBudget (305002134+2) (Z++((305002134+2)*4^Z.length+1)::[p,q]) at BZ
          obtain ⟨BC,BF⟩ := bH452PostPeelZeroBandWithSpare 305002134 u v p q (c+2) Z S W E
            (by omega) W5 (by decide) BZ HZ
          let ps := dTwoPostPeelSlots (S++[c+2])
          let f := postPeelO2Result ((v-5)/2) ps [u,p-10,q+40]
          have KL : ps.length=351 := by
            simp only [ps,dTwoPostPeelSlots_length,List.length_append,List.length_cons,List.length_nil]
            rw [E,List.length_cons,List.length_cons,SZ] at ZN
            omega
          have FL : f.1.length=354 := by
            have B := (dTwoPostPeelRepeatClock ((v-5)/2) ps [u,p-10,q+40] (by simp)).1
            simp only [List.length_cons,List.length_nil,KL] at B
            exact B
          change MacroAt (t+7*Z.length+708+f.2)
            ⟨.mBR,postPeelO2Left ((((v-5)/2)::ps).getLast?.getD 0) [] W,oddRelayFeed f.1⟩ at BF
          have ZLast : (((v-5)/2)::ps).getLast?.getD 0=(c-3)/2 :=
            h452PostBandZeroLast ((v-5)/2) c S
          rw [ZLast,LF] at BF
          have Pv : p=1220008544*4^352+1 := by exact (List.cons.inj PQ).1
          obtain ⟨V,LV,EV⟩ := h452PostPeelRepeatOldTail ((v-5)/2) ps [u,p-10,q+40] (by simp)
          have EC : postPeelO2Reserve ps.length+2=2*4^351 := by
            rw [KL]
            exact postPeelO2ReserveClosed 351
          let k := postPeelO2Reserve ps.length
          have EP : (p-10)-4*k=1220008542*4^352-1 := by
            have F : 4^352=4*4^351 := by decide +kernel
            change k+2=2*4^351 at EC
            rw [Pv,F]
            have H : 1≤(4:Nat)^351 := Nat.one_le_pow _ _ (by decide)
            omega
          change f.1=V++clockSweep k [u,p-10,q+40] at EV
          let P := V++[u-k]
          have PL : P.length=352 := by simp [P,LV,KL]
          let q' := q+40+16*k
          have EE : f.1=P++[1220008542*4^352-1,q'] := by
            rw [EV,←EP]
            simp only [P,q',List.append_assoc,clockSweep,List.singleton_append]
            rw [show 4*(4*k)=16*k by omega]
          cases ZP : P with
          | nil => simp [ZP] at PL
          | cons r R =>
            rw [ZP] at EE PL
            have RLen : R.length=351 := by simp only [List.length_cons] at PL; omega
            let Rd := R++[1220008542*4^352-1,q']
            have RN : Rd≠[] := by simp [Rd]
            change ClockBudget 305002134 f.1 at BC
            rw [EE] at BC BF
            have B0 : ClockBudget 305002134 (r::Rd) := BC
            obtain ⟨O,Y,BR⟩ := h452PostBandHeadBudget r Rd RN B0
            let r3 := (r-305002135)/2
            have RH : 2*r3+305002135=r := by dsimp [r3]; omega
            have MX := bH452PostBandMixed l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3
              ((.Z,0)::(.W,a0)::U) Rd BR (by
                simpa only [h452PostBandMixedLeft,oddRelayFeed,h452MixedClockSweepZero,RH,List.cons_append] using BF)
            exact ⟨_,a0,l3,l7,l11,l13,l15,l19,l21,l23,l27,l29,l31,l35,l37,l41,r3,U,R,q',
              by omega,RLen,L0,MX⟩

#print axioms bH452PostPeelCutThroughMixedBandControl
end
