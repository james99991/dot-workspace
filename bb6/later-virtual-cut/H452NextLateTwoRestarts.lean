import H452NextLateThirdFunding
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- The two remaining recovery rounds, keyed by source widths at the
first reversal. This is still a guarded theorem, not blank reachability. -/
theorem bH452LateFirstReversalThroughDonor {n : Nat}
    (a b c d e z t u v : Nat) (F : List Nat)
    (A0 : 7≤a) (B0 : 1≤b) (Z : 4≤z) (T0 : 128≤t) (U0 : 63≤u) (V0 : 16≤v)
    (Root : 512*4^(F.length+5)+2≤2*a+4)
    (Pos : ∀ x∈b::c::d::e::(F++[t,u,v]), 1≤x)
    (Paid : ∀ i : Nat, i<F.length+5 →
      512*4^(F.length+4-i)+2≤2*((b::c::d::e::(F++[t,u,v]))[i]?.getD 0)+4)
    (At : MacroAt n
      ⟨.mAR,(.O,0)::(.Z,0)::NormalizeTurn.h452PostBandTurnStack
        (a::b::c::d::e::(F++[t,u,v])) [(.W,2*z+1),(.Z,1),(.W,1),(.O,1)],[]⟩) :
    let k := F.length+5
    let B := (b::c::d::e::(F++[t,u,v])).take k
    ∃ (m h : Nat) (L : List (TokL × Nat)), n<m ∧
      h=a+1-256*4^k ∧
      L=(.Z,1)::h452LateWideTurnStack (h452LateDebitWithCredit 1 256 B++[u-63,v-15])
        [(.W,2*(z-4)+1),(.Z,1),(.W,1),(.O,1)] ∧
      MacroAt m ⟨.mEL,(.O,2)::(.W,2*h)::L,
        [(.W,1),(.O,1),(.W,1024*4^(F.length+6)-1),(.O,1),(.W,9)]⟩ := by
  intro k B
  have EK : k=F.length+5 := rfl
  let S := F++[t,u,v]
  let W0 := F.map (fun v => v+1)++[t+1,u+1,v+1,z,0]
  let X0 : H452Normalize33Tape := ⟨b-1,c,d,e+1,a-7,[17]⟩
  let D := (h452Normalize33Writes (b-1) c d (e+1) W0).reverse
  let AA := sweepOlderPrefix 252 (h452Normalize33Age 0 D)
  let P := AA.reverse.map (fun x => (x-3)/2)
  let f := (2*a+3-256*4^k-3)/2
  let g := (1024*4^k+1-3)/2
  have P2 (i : Nat) (I : i<k) :
      258*4^(F.length+4-i)-4≤2*(((b::c::d::e::S)[i]?.getD 0)-1) := by
    have H := Paid i I
    have K : 1≤(4:Nat)^(F.length+4-i) := Nat.one_le_pow _ _ (by decide)
    change 512*4^(F.length+4-i)+2≤2*((b::c::d::e::S)[i]?.getD 0)+4 at H
    omega
  obtain ⟨m,c2,d2,e2,T,Read,Past,Len,Right,H⟩ :=
    bH452LatePaidSecondRound a b c d e z t u v F A0 B0 (by omega) T0 (by omega) (by omega)
      Root Pos P2 At
  let X : H452Normalize33Tape := ⟨f-1,c2,d2,e2+1,g-7,[17]⟩
  have HeadEq : ((v+1-9)::((2*(u+1-32)+1)::AA).map (fun x => (x-3)/2)).reverse =
      P++[u-32,v-8] := by
    simp only [P,List.map_cons,List.reverse_cons,List.map_reverse]
    have K : (2*(u+1-32)+1-3)/2=u-32 := by omega
    rw [K,show v+1-9=v-8 by omega,List.append_assoc]
    rfl
  change _=c2::d2::e2::T at Read
  change (((v+1-9)::((2*(u+1-32)+1)::AA).map (fun x => (x-3)/2)).reverse)
    =c2::d2::e2::T at Read
  rw [HeadEq] at Read
  have LD : D.length=k := by
    have E := h452LateRestartWrites b c d e z S
    have K : S.map (fun v => v+1)++[z,0]=W0 := by
      simp only [W0,S,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
        List.cons_append,List.nil_append]
    rw [K] at E
    simp only [D,E,List.length_reverse,List.length_map,List.length_take]
    simp [S,k]
  have LP : P.length=k := by simp only [P,AA,List.length_map,List.length_reverse,
    h452SweepOlderPrefixLength,h452LateAgeLength,LD]
  have Tpay (i : Nat) (I : i<k) :
      256*4^(k-1-i)-4≤2*(P[i]?.getD 0-1) ∧ 1≤P[i]?.getD 0 := by
    have L : S.length+2=k := by simp [S,k]
    have Q : S.length+1-i=F.length+4-i := by simp [S]
    have Fg := h452LateThirdInheritedFunds b c d e z S i (by omega) (by
      rw [Q]
      exact Paid i I)
    have E : S.map (fun v => v+1)++[z,0]=W0 := by
      simp only [W0,S,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
        List.cons_append,List.nil_append]
    simp only [E,show S.length+1-i=k-1-i by omega] at Fg
    exact Fg
  have BF : 256*4^k-4≤2*(f-1) ∧ 1≤f := by
    have E := (h452LateSecondBankRight k a A0 Root).2.2.1
    have K : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
    dsimp only [f]
    exact ⟨by omega,by omega⟩
  have Kpos : ∀ x∈P, 1≤x := by
    intro x M
    obtain ⟨i,I,Ix⟩ := List.getElem_of_mem M
    have J := (Tpay i (by omega)).2
    simpa only [List.getElem?_eq_getElem I,Option.getD_some,Ix] using J
  have Pos3 : ∀ x∈f::c2::d2::e2::T, 1≤x := by
    rw [←show f::(P++[u-32,v-8])=f::c2::d2::e2::T by rw [Read]]
    intro x I
    simp only [List.mem_cons,List.mem_append,List.mem_nil_iff,or_false] at I
    rcases I with rfl | I | rfl | rfl
    · exact BF.2
    · exact Kpos x I
    · omega
    · omega
  have TL : T.length+2=k+1 := by
    have E := congrArg List.length Read
    simp only [List.length_append,List.length_cons,List.length_nil,LP] at E
    omega
  have Pay3 (i : Nat) (I : i<T.length+2) :
      256*4^(T.length+1-i)-4≤2*(((f::c2::d2::e2::T)[i]?.getD 0)-1) := by
    have EE : f::c2::d2::e2::T=f::(P++[u-32,v-8]) := by rw [Read]
    rw [EE]
    cases i with
    | zero =>
      simpa only [List.getElem?_cons_zero,Option.getD_some,Nat.sub_zero,
        show T.length+1=k by omega] using BF.1
    | succ i =>
      have J : i<P.length := by omega
      simp only [List.getElem?_cons_succ,List.getElem?_append_left J,
        show T.length+1-(i+1)=k-1-i by omega]
      exact (Tpay i (by omega)).1
  obtain ⟨Guard,Widths⟩ := h452LateRestartFunds f c2 d2 e2 (z-2) 256 T (by decide) (by omega) Pos3 Pay3
  rcases List.eq_nil_or_concat P with Pnil | ⟨P0,last,PE⟩
  · simp [Pnil,k] at LP
  rw [List.concat_eq_append] at PE
  have Last : 127≤last := by
    have L := congrArg List.length PE
    simp only [List.length_append,List.length_cons,List.length_nil,LP] at L
    have H := (Tpay P0.length (by omega)).1
    rw [PE,List.getElem?_append_right (by omega),Nat.sub_self,List.getElem?_cons_zero,Option.getD_some,
      show k-1-P0.length=0 by omega,Nat.pow_zero] at H
    omega
  have Tform : ∃ U, T=U++[last,u-32,v-8] := by
    rw [PE,List.append_assoc] at Read
    have L := congrArg List.length PE
    simp only [List.length_append,List.length_cons,List.length_nil,LP] at L
    rcases P0 with _ | ⟨p0,P0⟩
    · simp [k] at L
    rcases P0 with _ | ⟨p1,P0⟩
    · simp [k] at L
    rcases P0 with _ | ⟨p2,P0⟩
    · simp [k] at L
    exact ⟨P0,(List.cons.inj (List.cons.inj (List.cons.inj Read).2).2).2.symm⟩
  obtain ⟨U,EU⟩ := Tform
  let Q := U.map (fun v=>v+1)
  have LW : (T.map (fun v=>v+1))++[z-2,0]=Q++[last+1,u-32+1,v-8+1,z-2,0] := by
    simp only [EU,Q,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append]
  change MacroAt m (h452Normalize33Frame X _ [(.O,1)]) at H
  rw [LW] at H Len
  have J : (2*X.p+13)::X.R=[256*4^(Q++[last+1,u-32+1,v-8+1,z-2,0]).length-3,17] := by
    rw [Len]
    exact Right
  change h452Normalize33LeftPaid X.a X.b X.c X.d _ at Guard
  rw [LW] at Guard
  obtain ⟨dt,h,L,CShape,_,Done⟩ := bH452LateThirdFrameToDonor X Q (last+1) (u-32+1) (v-8+1) (z-2)
    (by omega) (by omega) (by omega) (by omega) J Guard (by simpa only [LW,X] using Widths) H
  have BLen : B.length=k := by
    change ((b::c::d::e::(F++[t,u,v])).take k).length=k
    simp [EK]
  have E2 := h452LateSecondDepositsExact b c d e z S (by
    intro i I
    have H := Paid i (by simp [S] at I; omega)
    simpa only [S,List.length_append,List.length_cons,List.length_nil,
      show F.length+(0+1+1+1)+1=F.length+4 by omega] using H)
  have P2Exact : P=h452LateDebitByAge 128 B := by
    have SW : S.map (fun v => v+1)++[z,0]=W0 := by
      simp only [W0,S,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
        List.cons_append,List.nil_append]
    simpa only [SW,P,AA,D,show S.length+2=k by simp [S,EK]] using E2
  have Cut : (f::c2::d2::e2::T).take (T.length+2)=f::P := by
    rw [←Read,TL]
    change f::((P++[u-32,v-8]).take k)=_
    rw [←LP,List.take_left]
  have E3 := h452LateThirdDepositsExact f c2 d2 e2 (z-2) T Pay3
  rw [LW,Cut] at E3
  let A3 := sweepOlderPrefix 252 (h452Normalize33Age 0 (h452Normalize33Writes X.a X.b X.c X.d
    (Q++[last+1,u-32+1,v-8+1,z-2,0])).reverse)
  change ((v-8+1-8)::((2*(u-32+1-32)+1)::A3).map (fun x => (x-1)/2)).reverse=h::L at CShape
  simp only [List.map_cons,List.reverse_cons,List.map_reverse] at CShape
  rw [List.append_assoc,List.singleton_append,show (2*(u-32+1-32)+1-1)/2=u-63 by omega,
    show v-8+1-8=v-15 by omega] at CShape
  have E4 : A3.reverse.map (fun x => (x-1)/2) =
      h452LateDebitWithCredit 1 128 (f::P) := E3
  rw [←List.map_reverse,E4,P2Exact] at CShape
  have F0 : f=a-128*4^B.length := by rw [BLen]; dsimp only [f]; omega
  rw [F0,h452LateDoubleDebit] at CShape
  · simp only [List.cons_append] at CShape
    have Hh := (List.cons.inj CShape).1
    have HL := (List.cons.inj CShape).2
    rw [BLen] at Hh
    rw [←Hh,←HL] at Done
    let Y := h452Normalize33Result X (Q++[last+1,u-32+1,v-8+1,z-2,0])
    let N0 := m+dt+(coreCount Y.R.length+shortCount (Y.R.length+1)+31)+
      (1080*4^(Y.R.length+1)+14)+7*(Y.R.length+3)+183
    refine ⟨N0,a+1-256*4^k,_,by dsimp only [N0]; omega,rfl,rfl,?_⟩
    rwa [Len,←EK,show z-2-2=z-4 by omega] at Done
  · have P1 : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
    rw [BLen]
    omega
  · intro i I
    have K : i<F.length+5 := by omega
    have E := Paid i K
    change 512*4^(F.length+4-i)+2≤2*((b::c::d::e::S)[i]?.getD 0)+4 at E
    have E1 : B[i]?.getD 0=(b::c::d::e::S)[i]?.getD 0 := by
      change ((b::c::d::e::S).take k)[i]?.getD 0=_
      simp only [List.getElem?_take,show i<k by omega,ite_true]
    rw [BLen,E1,EK,show F.length+5-1-i=F.length+4-i by omega]
    have P1 : 1≤(4:Nat)^(F.length+4-i) := Nat.one_le_pow _ _ (by decide)
    omega

#print axioms bH452LateFirstReversalThroughDonor
end BB6.H452
