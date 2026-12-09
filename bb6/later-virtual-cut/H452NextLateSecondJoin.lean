import H452NextLateRestartDeposits
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Starting at the first literal reversal, fund the second whole
sweep from chronological source widths and reach the exact third
right packet across the next restart. No third-left budget is claimed. -/
theorem bH452LatePaidSecondRound {n : Nat}
    (a b c d e z t u v : Nat) (F : List Nat)
    (A0 : 7≤a) (B0 : 1≤b) (Z : 2≤z) (T0 : 128≤t) (U0 : 32≤u) (V0 : 8≤v)
    (Root : 512*4^(F.length+5)+2≤2*a+4)
    (Pos : ∀ x∈b::c::d::e::(F++[t,u,v]), 1≤x)
    (Paid : ∀ i : Nat, i<F.length+5 →
      258*4^(F.length+4-i)-4≤2*(((b::c::d::e::(F++[t,u,v]))[i]?.getD 0)-1))
    (At : MacroAt n
      ⟨.mAR,(.O,0)::(.Z,0)::NormalizeTurn.h452PostBandTurnStack
        (a::b::c::d::e::(F++[t,u,v])) [(.W,2*z+1),(.Z,1),(.W,1),(.O,1)],[]⟩) :
    let k := F.length+5
    let W0 := F.map (fun v => v+1)++[t+1,u+1,v+1,z,0]
    let D := (h452Normalize33Writes (b-1) c d (e+1) W0).reverse
    let AA := sweepOlderPrefix 252 (h452Normalize33Age 0 D)
    let C := (((v+1-9)::((2*(u+1-32)+1)::AA).map (fun x => (x-3)/2)).reverse)
    let f := (2*a+3-256*4^k-3)/2
    let g := (1024*4^k+1-3)/2
    ∃ (m c2 d2 e2 : Nat) (tail : List Nat), C=c2::d2::e2::tail ∧ n<m ∧
      let X : H452Normalize33Tape := ⟨f-1,c2,d2,e2+1,g-7,[17]⟩
      let W := (tail.map (fun v => v+1))++[z-2,0]
      W.length=k+1 ∧ (2*X.p+13)::X.R=[256*4^(k+1)-3,17] ∧
      MacroAt m (h452Normalize33Frame X W [(.O,1)]) := by
  let k := F.length+5
  let X : H452Normalize33Tape := ⟨b-1,c,d,e+1,a-7,[17]⟩
  let W := (F.map (fun v => v+1))++[t+1,u+1,v+1,z,0]
  have KW : W.length=k := by simp [W,k]
  have S : ((F++[t,u,v]).map (fun v => v+1))++[z,0]=W := by
    simp only [W,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
  have In := bH452LateReversalThroughRestartFrame a b c d e z (F++[t,u,v]) A0 B0 At
  change MacroAt (n+331) (h452Normalize33Frame X _ [(.O,1)]) at In
  rw [S] at In
  obtain ⟨P,Ready⟩ := h452LateRestartFunds b c d e z 258 (F++[t,u,v])
    (by decide) (by omega) Pos (by
      intro i I
      simp only [List.length_append,List.length_cons,List.length_nil] at I ⊢
      simpa only [show F.length+(0+1+1+1)+1=F.length+4 by omega] using Paid i I)
  change h452Normalize33LeftPaid (b-1) c d (e+1) _ at P
  rw [S] at P
  let D := (h452Normalize33Writes X.a X.b X.c X.d W).reverse
  have Pready (i : Nat) (I : i<D.length) : D[i]%2=1 ∧ 258*4^i-3≤D[i] := by
    simpa only [S,D,X] using Ready i (by simpa only [S,D,X] using I)
  have Bank := h452LateSecondBankRight k a A0 Root
  have E : (2*X.p+13)::X.R=[2*(a-7)+13,17] := rfl
  have BG : ClockBudget (258*4^W.length-4) ((2*X.p+13)::X.R) := by
    rw [E,KW]
    exact Bank.1
  obtain ⟨dt,Time,H⟩ := bH452LateFirstReversalExact X (F.map (fun v=>v+1))
    (t+1) (u+1) (v+1) z (by omega) (by omega) (by omega) Z (by simp [X])
    P BG Pready In
  let Y := h452Normalize33Result X W
  let AA := sweepOlderPrefix 252 (h452Normalize33Age 0 D)
  let C := (((v+1-9)::((2*(u+1-32)+1)::AA).map (fun x => (x-3)/2)).reverse)
  let f := (2*a+3-256*4^k-3)/2
  let g := (1024*4^k+1-3)/2
  have EL : AA.length=k := by
    have LD : D.length=W.length := by
      have Wl (a b c d : Nat) (Z : List Nat) : (h452Normalize33Writes a b c d Z).length=Z.length := by
        induction Z generalizing a b c d with
        | nil => rfl
        | cons h Z ih => simp only [h452Normalize33Writes,List.length_cons,ih]
      simp only [D,List.length_reverse,Wl]
    rw [h452SweepOlderPrefixLength,h452LateAgeLength,LD,KW]
  have HC : C.length=k+2 := by simp only [C,List.length_reverse,List.length_cons,List.length_map,EL]
  have Hf : 1≤f := by
    have H := Bank.2.2.1
    have F : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
    dsimp only [f]
    omega
  have Eq : clockSweep (64*4^(W.length+1)-4) ((2*X.p+13)::X.R)=
      [2*a+3-256*4^k,1024*4^k+1] := by
    rw [E,KW,Nat.pow_succ,show 64*(4^k*4)=256*4^k by omega]
    exact Bank.2.1
  let n' := n+331+dt+(coreCount Y.R.length+shortCount (Y.R.length+1)+31)+
      (1080*4^(Y.R.length+1)+14)+7*(Y.R.length+3)
  have H0 : MacroAt n'
       ⟨.mAR,(.O,0)::(.Z,0)::NormalizeTurn.h452PostBandTurnStack (g::f::C)
          [(.W,2*(z-2)+1),(.Z,1),(.W,1),(.O,1)],[]⟩ := by
    change MacroAt n' ⟨.mAR,(.O,0)::(.Z,0)::NormalizeTurn.h452PostBandTurnStack
       (((v+1-9)::((2*(u+1-32)+1)::(AA++clockSweep (64*4^(W.length+1)-4)
          ((2*X.p+13)::X.R))).map (fun x => (x-3)/2)).reverse)
          [(.W,2*(z-2)+1),(.Z,1),(.W,1),(.O,1)],[]⟩ at H
    rw [Eq] at H
    simpa only [C,f,g,List.map_cons,List.map_append,List.map_nil,List.reverse_cons,
      List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append] using H
  rcases EC : C with _ | ⟨c2,C⟩
  · simp [EC] at HC
  rcases ED : C with _ | ⟨d2,C⟩
  · simp [EC,ED] at HC
  rcases EE : C with _ | ⟨e2,C⟩
  · simp [EC,ED,EE,k] at HC
  rw [EC,ED,EE] at H0 HC
  refine ⟨n'+331,c2,d2,e2,C,?_,
    by dsimp [n']; omega,by simp only [List.length_append,List.length_map,List.length_cons,List.length_nil] at HC ⊢; omega,?_,
    bH452LateReversalThroughRestartFrame g f c2 d2 e2 (z-2) C Bank.2.2.2.1 Hf H0⟩
  · exact EC.trans (congrArg (fun t => c2::t) (ED.trans (congrArg (fun t => d2::t) EE)))
  change [2*(g-7)+13,17]=[256*4^(k+1)-3,17]
  rw [Bank.2.2.2.2]

#print axioms bH452LatePaidSecondRound
end BB6.H452
