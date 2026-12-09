import H452NextLateFirstFunding
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- All three measured repair rounds in one machine-level proof.
Only the supplied first-frame bounds are used. This does not claim
that the authentic gap supplies this frame or these bounds. -/
theorem bH452LateFundedFrameThroughAllRounds {n : Nat}
    (X : H452Normalize33Tape) (L : List Nat) (t u v w : Nat)
    (T : 129≤t) (U : 96≤u) (V : 25≤v) (W : 6≤w)
    (N : X.R≠[]) (P : h452Normalize33LeftPaid X.a X.b X.c X.d (L++[t,u,v,w,0]))
    (B : ClockBudget (192*4^((L++[t,u,v,w,0]).length+1)-4) ((2*X.p+13)::X.R))
    (Pays : let D := (h452Normalize33Writes X.a X.b X.c X.d (L++[t,u,v,w,0])).reverse
      ∀ (i : Nat) (I : i<D.length), D[i]%2=1 ∧ 192*4^(i+1)-3≤D[i])
    (Terminal : let r := X.R.length+1
      4^r+16*4^(r+((L++[t,u,v,w,0]).length+1))+2≤X.R.getLast?.getD 0+1)
    (H : MacroAt n (h452Normalize33Frame X (L++[t,u,v,w,0]) [(.O,1)])) :
    ∃ (m h : Nat) (Tail : List (TokL × Nat)), n<m ∧
      MacroAt m ⟨.mEL,(.O,2)::(.W,2*h)::Tail,
        [(.W,1),(.O,1),(.W,1024*4^((L++[t,u,v,w,0]).length+X.R.length+1)-1),(.O,1),(.W,9)]⟩ := by
  let S := L++[t,u,v,w,0]
  let R := (2*X.p+13)::X.R
  let Y := h452Normalize33Result X S
  let D := (h452Normalize33Writes X.a X.b X.c X.d S).reverse
  let A := sweepOlderPrefix 252 (h452Normalize33Age 0 D)
  let Q := A++clockSweep (64*4^(S.length+1)-4) R
  let F0 := Q.reverse.map (fun x => (x-3)/2)
  have Dlen : D.length=S.length := by
    have H (a b c d : Nat) (S : List Nat) : (h452Normalize33Writes a b c d S).length=S.length := by
      induction S generalizing a b c d with
      | nil => rfl
      | cons h S ih => simp only [h452Normalize33Writes,List.length_cons,ih]
    simp only [D,List.length_reverse,H]
  have Qlen : Q.length=S.length+X.R.length+1 := by
    simp only [Q,A,List.length_append,clockSweep_length,h452SweepOlderPrefixLength,h452LateAgeLength,
      Dlen,R,List.length_cons,Nat.add_assoc]
  have RPos := List.length_pos_iff.mpr N
  have SL : 5≤S.length := by simp [S]
  have Large : 7≤Q.length := by omega
  have Bank : ClockBudget (192*4^(D.length+1)-4) R := by rwa [Dlen]
  have NR : R≠[] := by simp [R]
  have PP (i : Nat) (I : i<D.length) : D[i]%2=1 ∧ 192*4^(i+1)-3≤D[i] := Pays i I
  have Bounds := h452LateFirstSurvivors D R NR Bank PP
  have Bounds' : ∀ i (I : i+1<Q.length), Q[i]'(by omega)%2=1 ∧ 512*4^i+1≤Q[i]'(by omega) := by
    simpa only [Dlen,Q,A] using Bounds
  have Term : 4^R.length+16*4^(R.length+(D.length+1))+2≤R.getLast?.getD 0+1 := by
    simpa only [R,List.length_cons,Dlen,List.getLast?_cons_of_ne_nil N] using Terminal
  have Tip := h452LateFirstTerminalBudget D R NR Bank Term
  have Tip' : Q.getLast?.getD 0%2=1 ∧ 32*4^(Q.length+1)+2≤Q.getLast?.getD 0+1 := by
    simpa only [Dlen,Q,A] using Tip
  obtain ⟨a,b,c,d,e,t2,F,E,LQ,Ha,Hb,Ht,Locked,Pos,Paid⟩ :=
    h452LateFirstReversalCoordinates Q Large Bounds' Tip'
  change F0=a::b::c::d::e::(F++[t2]) at E
  have BS : ClockBudget (258*4^S.length-4) R := by
    have Bound : 258*4^S.length-4≤192*4^(S.length+1)-4 := by rw [Nat.pow_succ]; omega
    exact clockBudgetMono Bound _ B
  have PS : ∀ i (I : i<D.length), D[i]%2=1 ∧ 258*4^i-3≤D[i] := by
    intro i I
    have H := PP i I
    rw [Nat.pow_succ] at H
    exact ⟨H.1,by omega⟩
  obtain ⟨dt,_,At⟩ := bH452LateFirstReversalExact X L t u v w T
    (by omega) (by omega) (by omega) N P BS PS H
  let n' := n+dt+(coreCount Y.R.length+shortCount (Y.R.length+1)+31)+
      (1080*4^(Y.R.length+1)+14)+7*(Y.R.length+3)
  have C : ((v-9)::((2*(u-32)+1)::Q).map (fun x => (x-3)/2)).reverse =
      F0++[u-33,v-9] := by
    simp only [F0,List.map_cons,List.map_reverse,List.reverse_cons]
    rw [show (2*(u-32)+1-3)/2=u-33 by omega,List.append_assoc]
    rfl
  change MacroAt n'
    ⟨.mAR,(.O,0)::(.Z,0)::NormalizeTurn.h452PostBandTurnStack
        (((v-9)::((2*(u-32)+1)::Q).map (fun x => (x-3)/2)).reverse)
        [(.W,2*(w-2)+1),(.Z,1),(.W,1),(.O,1)],[]⟩ at At
  rw [C,E,List.cons_append,List.cons_append,List.cons_append,List.cons_append,List.cons_append,
    List.append_assoc,List.singleton_append] at At
  have Eq : b::c::d::e::(F++[t2,u-33,v-9]) =
      (b::c::d::e::(F++[t2]))++[u-33,v-9] := by
    simp only [List.cons_append,List.append_assoc,List.nil_append]
  obtain ⟨m,h,Tail,Past,Last⟩ := bH452LateFirstReversalThroughDonor a b c d e
    (w-2) t2 (u-33) (v-9) F Ha Hb (by omega) Ht (by omega) (by omega) Locked
    (by
      intro x I
      rw [Eq,List.mem_append] at I
      rcases I with I | J
      · exact Pos x I
      · simp only [List.mem_cons,List.mem_nil_iff,or_false] at J
        rcases J with rfl|rfl <;> omega)
    (by
      intro i I
      rw [Eq,List.getElem?_append_left (by simp; omega)]
      exact Paid i I)
    At
  refine ⟨m,h,Tail,by dsimp only [n'] at Past; omega,?_⟩
  rwa [←LQ,Qlen] at Last

#print axioms bH452LateFundedFrameThroughAllRounds
end BB6.H452
