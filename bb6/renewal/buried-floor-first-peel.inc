section
/-- Insertion budget written in the reversed rail order, without
the final independent left-head parameter. -/
def dTwoReversePeelBox (a : Nat) : List Nat → Prop
  | [] => True
  | p::ps => peelNeed (a+ps.length)≤2*p ∧ dTwoReversePeelBox a ps

theorem dTwoReversePeelBoxAppend (a p : Nat) (xs : List Nat) :
    dTwoReversePeelBox a (xs++[p]) ↔
      dTwoReversePeelBox (a+1) xs ∧ peelNeed a≤2*p := by
  induction xs with
  | nil => simp [dTwoReversePeelBox]
  | cons h xs ih =>
    simp only [List.cons_append,dTwoReversePeelBox,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    rw [ih,show a+(xs.length+1)=a+1+xs.length by omega]
    exact ⟨fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,c⟩,fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩⟩

/-- Sufficient right reserve for the full first normal peel after
the reversed rails are redistributed onto the left stack. -/
theorem dTwoReversePeelBoxOfDeposits (a : Nat) (R : List Nat)
    (H : dTwoFloorDepositBudget (16*4^a) R) :
    dTwoReversePeelBox a (R.reverse.map (fun v => (v-3)/2)) := by
  induction R generalizing a with
  | nil => trivial
  | cons c R ih =>
    obtain ⟨O,C,H⟩ := H
    rw [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,dTwoReversePeelBoxAppend]
    refine ⟨ih (a+1) ?_,?_⟩
    · simpa only [Nat.pow_succ,show ∀ x : Nat, 16*(x*4)=4*(16*x) by omega] using H
    · unfold peelNeed
      have P : 1≤4^a := Nat.pow_pos (by decide)
      omega

theorem dTwoPeelInsertOfReverseBox (p q u : Nat) (xs : List Nat)
    (U : 1≤u) (H : dTwoReversePeelBox 0 (p::q::xs)) :
    peelInsertBudget p q (xs++[u]) := by
  induction xs generalizing p q with
  | nil =>
    obtain ⟨P,Q,_⟩ := H
    exact ⟨P,Q,U⟩
  | cons h xs ih =>
    obtain ⟨P,H⟩ := H
    refine ⟨?_,ih q h H⟩
    change peelNeed ((xs++[u]).length+1)≤2*p
    rw [List.length_append]
    simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.add_assoc] using P

theorem dTwoPassPeelLeft (W : List Nat) (T : List (TokL × Nat))
    (H : ∀ w∈W, w%2=1 ∧ 3≤w) :
    (.Z,1)::passWidthStack W T=peelLeft ((.Z,1)::T) (W.map (fun w => (w-3)/2)) := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    have P := H w (by simp)
    have E : 2*((w-3)/2)+3=w := by omega
    change (.Z,1)::(.W,w)::(.Z,1)::passWidthStack W T =
      (.Z,1)::(.W,2*((w-3)/2)+3)::peelLeft ((.Z,1)::T) (W.map (fun w => (w-3)/2))
    rw [E,ih (by intro w h; exact H w (by simp [h]))]

#print axioms dTwoReversePeelBoxAppend
#print axioms dTwoReversePeelBoxOfDeposits
#print axioms dTwoPeelInsertOfReverseBox
#print axioms dTwoPassPeelLeft
end
section
theorem dTwoFloorDepositBudgetAll (k : Nat) (W : List Nat)
    (H : dTwoFloorDepositBudget k W) (K : 2≤k) :
    ∀ w∈W, w%2=1 ∧ 3≤w := by
  induction W generalizing k with
  | nil => simp
  | cons q W ih =>
    obtain ⟨O,C,H⟩ := H
    intro w M
    rcases List.mem_cons.mp M with rfl | M
    · exact ⟨O,by omega⟩
    · exact ih (4*k) H (by omega) w M

/-- The first peel output expressed directly in the old terminal
packet, retaining the entire ordered tape and not only its length. -/
def h452FirstPeelLayout (u : Nat) (R : List Nat) : List Nat :=
  match R.reverse with
  | x::y::z::T =>
    let xs := (T.map (fun v => (v-3)/2))++[u-1]
    (256*4^xs.length+1)::((x-2)-(64*4^xs.length-2))::
      sealedDebit (((y-3)/2)::((z-3)/2)::xs)
  | _ => []

theorem h452FirstPeelLayoutOfReverse (u x y z : Nat) (R T : List Nat)
    (Rev : R.reverse=(2*x+3)::(2*y+3)::(2*z+1)::T) :
    let xs := (T.map (fun v => (v-3)/2))++[u-1]
    h452FirstPeelLayout u R =
      (256*4^xs.length+1)::((2*x+1)-(64*4^xs.length-2))::sealedDebit (y::(z-1)::xs) := by
  unfold h452FirstPeelLayout
  rw [Rev]
  simp only [show 2*x+3-2=2*x+1 by omega,show (2*y+3-3)/2=y by omega,
    show (2*z+1-3)/2=z-1 by omega]

#print axioms h452FirstPeelLayoutOfReverse

section
/-- The sealed debit never truncates an inherited odd word to
zero when the actual first-peel insert budget is satisfied. -/
theorem h452SealedDebitOdd (p q : Nat) (xs : List Nat)
    (I : peelInsertBudget p q xs) :
    ∀ w∈sealedDebit (p::q::xs), w%2=1 := by
  induction xs generalizing p q with
  | nil =>
    obtain ⟨P,Q⟩ := I
    intro w M
    simp only [sealedDebit,List.length_nil,Nat.pow_zero,List.mem_cons,List.mem_nil_iff,or_false] at M
    rcases M with rfl | rfl <;> omega
  | cons s xs ih =>
    obtain ⟨P,Q⟩ := I
    change peelNeed (xs.length+1)≤2*p at P
    have H : 1≤(4:Nat)^(xs.length+1) := Nat.one_le_pow _ _ (by decide)
    intro w M
    change w∈(2*p+3-16*4^(xs.length+1))::sealedDebit (q::s::xs) at M
    rcases List.mem_cons.mp M with rfl | M
    · unfold peelNeed at P
      omega
    · exact ih q s Q w M

/-- Convert an odd stored width vector into the half-counts used
by the next normalization stage without changing its tape. -/
theorem h452OddWidthsAreDoublings (W : List Nat) (O : ∀ w∈W, w%2=1) :
    ∃ (V : List Nat), V.length=W.length ∧ W=V.map (fun v => 2*v+1) := by
  induction W with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons w W ih =>
    obtain ⟨V,L,E⟩ := ih (by intro h M; exact O h (by simp [M]))
    have A : w%2=1 := O w (by simp)
    exact ⟨((w-1)/2)::V,by simp [L],by simp [←E,show 2*((w-1)/2)+1=w by omega]⟩

#print axioms h452SealedDebitOdd
#print axioms h452OddWidthsAreDoublings
end

/-- Sufficient generic handoff from the terminal to the complete
first ordinary peel. Reserve 16 is on the terminal right vector;
the large terminal rail and last independent left head are distinct
conditions, not consequences of that interior reserve. -/
theorem bH452TerminalThroughFirstPeel {n : Nat} (u c x y z : Nat)
    (R T : List Nat) (B : ClockBudget 16 (c::R))
    (Rev : (c::R).reverse=(2*x+3)::(2*y+3)::(2*z+1)::T)
    (BX : peelNeed (T.length+2)≤2*x) (U : 2≤u)
    (H : MacroAt n ⟨.mBR,[(.O,1),(.W,2*u+1),(.Z,0),(.W,0),(.Z,0),(.O,0)],
                 (.W,c+1)::corePack R⟩) :
    let xs := (T.map (fun w => (w-3)/2))++[u-1]
    MacroAt (n+(7*(c::R).length+226)+(4608*4^xs.length+6*xs.length-110))
      ⟨.mBR,passWidthStack (h452FirstPeelLayout u (c::R)) [(.W,1),(.O,1)],[(.O,0)]⟩ ∧
    (∀ w∈h452FirstPeelLayout u (c::R), w%2=1) := by
  let W := (2*y+3)::(2*z+1)::T
  let xs := (T.map (fun w => (w-3)/2))++[u-1]
  have F : c::R=W.reverse++[2*x+3] := by
    have I := congrArg List.reverse Rev
    simpa [List.reverse_cons,W,List.append_assoc] using I
  have B' : dTwoFloorDepositBudget 16 W.reverse := by
    rw [F] at B
    exact ((dTwoFloorBudgetPrefix _ _ _ (by simp)).1 B).1
  have A : ∀ w∈W, w%2=1 ∧ 3≤w := by
    intro w M
    exact dTwoFloorDepositBudgetAll 16 W.reverse B' (by decide)
      w (by simpa using M)
  have Z : 1≤z := by have H := (A (2*z+1) (by simp [W])).2; omega
  have Box := dTwoReversePeelBoxOfDeposits 0 W.reverse (by simpa using B')
  rw [List.reverse_reverse] at Box
  change dTwoReversePeelBox 0 (((2*y+3)::(2*z+1)::T).map (fun v => (v-3)/2)) at Box
  simp only [List.map_cons,show (2*y+3-3)/2=y by omega,show (2*z+1-3)/2=z-1 by omega] at Box
  have I : peelInsertBudget y (z-1) xs := dTwoPeelInsertOfReverseBox y (z-1) (u-1) _ (by omega) Box
  have LX : xs.length=T.length+1 := by simp [xs]
  have Budget : ClockBudget (peelNeed (xs.length+1)) [2*x+1,9] :=
    ⟨by omega,by
      rw [show xs.length+1=T.length+2 by omega]
      exact Nat.succ_le_succ BX,
      (show 9%2=1 by decide)⟩
  have Walk := (bAgedTerminalRedistributeRestart u c x y z R T
    (clockBudgetMono (by decide : 0≤16) _ B) Rev H).2
  have E := dTwoPassPeelLeft (T++[2*u+1]) [(.W,1),(.O,1)] (by
    intro w M
    simp only [List.mem_append,List.mem_singleton] at M
    rcases M with M | rfl
    · exact A w (by simp [W,M])
    · omega)
  rw [E,List.map_append,List.map_cons,List.map_nil,show (2*u+1-3)/2=u-1 by omega] at Walk
  have Walk' : MacroAt (n+(7*(c::R).length+226))
      (peelFrame y (z-1) (peelLeft [(.Z,1),(.W,1),(.O,1)] xs) [2*x+1,9]) := by
    simpa only [peelFrame,corePack,xs,show 2*(z-1)+2=2*z by omega] using Walk
  have Layout := h452FirstPeelLayoutOfReverse u x y z (c::R) T Rev
  have P : 1≤(4:Nat)^xs.length := Nat.one_le_pow _ _ (by decide)
  have GX : 64*4^xs.length-2≤2*x := by
    have X : T.length+2=xs.length+1 := by omega
    rw [X,peelNeed,Nat.pow_succ] at BX
    omega
  constructor
  · rw [Layout]
    exact bAgedRestartPeelSettles y (z-1) (2*x+1) xs I Budget Walk'
  · intro w M
    rw [Layout] at M
    simp only [List.mem_cons] at M
    rcases M with rfl | rfl | M
    · omega
    · change ((2*x+1)-(64*4^xs.length-2))%2=1
      omega
    · exact h452SealedDebitOdd y (z-1) xs I w M

#print axioms dTwoFloorDepositBudgetAll
#print axioms bH452TerminalThroughFirstPeel
end
section
/-- The terminal rail is credited, not debited, by a sweep. -/
theorem dTwoFloorSweepLast (k : Nat) (R : List Nat) :
    (clockSweep k R).getLast? = R.getLast?.map (fun c => c+k*4^(R.length-1)) := by
  induction R generalizing k with
  | nil => rfl
  | cons c R ih =>
    cases R with
    | nil => simp [clockSweep]
    | cons h U =>
      have N : clockSweep (4*k) (h::U)≠[] := by
        intro Z
        have E := clockSweep_length (4*k) (h::U)
        rw [Z] at E
        simp at E
      have F := ih (4*k)
      rw [clockSweep]
      rw [List.getLast?_cons_of_ne_nil N,F]
      simp only [List.getLast?_cons_cons,List.length_cons,Nat.add_sub_cancel]
      rw [Nat.pow_succ]
      simp only [show ∀ x : Nat, k*(x*4)=(4*k)*x by intro x; ac_rfl]

/-- A proof of the old terminal rail's size still applies at the
redistributed pivot, even though its inherited suffix was swept. -/
theorem dTwoFloorPivotFromSuffix (s R T : List Nat) (k d x y z : Nat)
    (N : R≠[]) (S : s.drop k=clockSweep d R)
    (Rev : s.reverse=(2*x+3)::(2*y+3)::(2*z+1)::T)
    (L : 16*4^(T.length+2)+1≤R.getLast?.getD 0) :
    peelNeed (T.length+2)≤2*x := by
  have P : 0<4^(T.length+2) := Nat.pow_pos (by decide)
  have LW : (s.drop k).length≠0 := by
    rw [S,clockSweep_length]
    exact fun H => N (List.length_eq_zero_iff.mp H)
  have K : ¬s.length≤k := by intro V; simp [List.length_drop,V,Nat.sub_eq_zero_of_le] at LW
  have E := congrArg List.head? Rev
  simp only [List.head?_reverse,List.head?_cons] at E
  have F := dTwoFloorSweepLast d R
  rw [←S,List.getLast?_drop,if_neg K,E] at F
  cases J : R.getLast? with
  | none => simp [J] at F
  | some r =>
    simp [J] at F L
    unfold peelNeed
    omega

#print axioms dTwoFloorSweepLast
#print axioms dTwoFloorPivotFromSuffix
end
section
theorem dTwoFloorBudgetDrop (k i : Nat) (A : List Nat)
    (N : A.drop i≠[]) (H : ClockBudget k A) : ClockBudget k (A.drop i) := by
  induction i generalizing A with
  | zero => exact H
  | succ i ih =>
    cases A with
    | nil => exact (N (by simp)).elim
    | cons h A =>
      cases A with
      | nil => exact (N (by simp)).elim
      | cons c A =>
        exact ih (c::A) N (clockBudgetMono (by omega : k≤4*k) _ H.2.2)

#print axioms dTwoFloorBudgetDrop
end
section
theorem dTwoFloorShortRetainsAnchor (p : Nat) (ps R : List Nat) :
    some (agedShortChainResult p ps R).1=(p::ps).getLast? := by
  induction ps generalizing p R with
  | nil => rfl
  | cons q qs ih =>
    simpa only [agedShortChainResult,List.getLast?_cons_cons] using ih q (agedShortChainOne p R)

#print axioms dTwoFloorShortRetainsAnchor
end
