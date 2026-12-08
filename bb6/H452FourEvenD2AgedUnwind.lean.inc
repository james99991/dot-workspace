/-- Once a tall core has discharged, each left Z1/W1/Z1/word
motif shifts one word onto the right in eleven relays, without
touching the old right payload. Widths here are stored widths. -/
theorem bAgedUnwindPair {n : Nat} (a c d : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,a)::(.Z,0)::(.W,0)::(.Z,0)::(.W,c)::L,
      (.W,d+1)::R⟩) :
    MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,c+1)::L,(.W,a+1)::(.O,1)::(.W,d)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,a)::(.Z,0)::(.W,0)::(.Z,0)::(.W,c)::L,
    (.O,2)::(.W,d)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,a)::(.Z,0)::(.W,0)::(.Z,0)::(.W,c)::L,
    (.W,0)::(.O,1)::(.W,d)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,c)::L,
    (.W,a+1)::(.O,1)::(.W,d)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,0)::(.Z,0)::(.W,c)::L,
    (.O,0)::(.W,a+1)::(.O,1)::(.W,d)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.Z,0)::(.W,c)::L,
    (.O,0)::(.W,a+1)::(.O,1)::(.W,d)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.Z,0)::(.W,c)::L,
    (.Z,0)::(.W,a+1)::(.O,1)::(.W,d)::R⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,0)::(.W,c)::L,
    (.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,a+1)::(.O,1)::(.W,d)::R⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,c)::L,
    (.O,0)::(.Z,0)::(.W,a+1)::(.O,1)::(.W,d)::R⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,c)::L,
    (.Z,1)::(.W,a+1)::(.O,1)::(.W,d)::R⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,1)::(.W,c)::L,
    (.O,0)::(.Z,1)::(.W,a+1)::(.O,1)::(.W,d)::R⟩ := .next h9 (by core_step)
  exact .next h10 (by core_step)

#print axioms bAgedUnwindPair

def agedUnwindLeft (ws : List Nat) (L : List (TokL × Nat)) : List (TokL × Nat) :=
  ws.foldr (fun c S => (.Z,0)::(.W,0)::(.Z,0)::(.W,c)::S) L

/-- At each further motif, the previous right head loses one unit
and becomes part of the untouched suffix. -/
def agedUnwindFold : Nat → Nat → List Nat → List Nat
  | a,d,[] => [a,d+1]
  | a,d,c::cs => (agedUnwindFold (c+1) a cs) ++ [d]

/-- An arbitrary consecutive run of narrow motifs leaves the same
mode with exact reversed deposits. Any suffix beyond those motifs
is left totally untouched. -/
theorem bAgedUnwindPairs {n : Nat} (a d : Nat) (ws : List Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,a)::agedUnwindLeft ws L,(.W,d+1)::R⟩) :
    ∃ b p S, agedUnwindFold a d ws=b::p::S ∧
      MacroAt (n+11*ws.length) ⟨.mBR,(.O,1)::(.W,b)::L,(.W,p)::corePack S++R⟩ := by
  induction ws generalizing a d n R with
  | nil => exact ⟨a,d+1,[],rfl,by simpa [agedUnwindLeft,corePack] using h⟩
  | cons c cs ih =>
    have H := bAgedUnwindPair a c d (agedUnwindLeft cs L) R h
    obtain ⟨b,p,S,E,K⟩ := ih (a:=c+1) (d:=a) (R:=(.O,1)::(.W,d)::R) H
    rw [show n+11+11*cs.length=n+11*(c::cs).length by simp [Nat.mul_add]; omega] at K
    have pack : ∀ (T : List Nat), corePack (T++[d])=corePack T++[(.O,1),(.W,d)] := by
      intro T
      induction T with
      | nil => rfl
      | cons x T ihT => simp [corePack,ihT]
    refine ⟨b,p,S++[d],?_,?_⟩
    · simp [agedUnwindFold,E]
    · simpa only [pack,List.append_assoc,List.cons_append,List.nil_append] using K

#print axioms bAgedUnwindPairs

/-- The O2 separator following a run of narrow motifs turns an
odd literal left width into the next B core input. Unlike the
eleven-relay branch, this consumes no left word. -/
theorem bAgedUnwindToTall {n : Nat} (a c d : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a)::(.O,1)::(.W,c)::L,
      (.W,d+1)::(.O,1)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a)::(.Z,0)::(.W,c)::L,
      (.O,0)::(.Z,0)::(.O,0)::(.W,d)::(.O,1)::R⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a)::(.O,1)::(.W,c)::L,
      (.O,2)::(.W,d)::(.O,1)::R⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*a)::(.O,1)::(.W,c)::L,
      (.W,0)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,c)::L,
      (.W,2*a+1)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,c)::L,
      (.W,2*a+1)::(.O,1)::(.W,d)::(.O,1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*a+1)::(.Z,0)::(.W,c)::L,
      (.O,1)::(.W,d)::(.O,1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*a+1)::(.Z,0)::(.W,c)::L,
      (.Z,0)::(.O,0)::(.W,d)::(.O,1)::R⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a)::(.Z,0)::(.W,c)::L,
      (.O,0)::(.Z,0)::(.O,0)::(.W,d)::(.O,1)::R⟩ := .next h6 (by core_step)
  exact h7

#print axioms bAgedUnwindToTall

/-- The measured first unwind has two narrow motifs followed by
O2. The exact four-piece feed is independent of the suffix, so
the budget for the next core reduces to one arithmetic test. -/
theorem bAgedTwoPairsToTall {n : Nat} (a c d v x : Nat)
    (L : List (TokL × Nat)) (R : List Nat)
    (H : MacroAt n ⟨.mBR,(.O,1)::(.W,a)::agedUnwindLeft [c,2*v+1] ((.O,1)::(.W,x)::L),
      (.W,d+1)::corePack R⟩) :
    MacroAt (n+29) ⟨.mBR,(.O,2)::(.W,2*v+2)::(.Z,0)::(.W,x)::L,
      oddRelayFeed ((c+1)::a::d::R)⟩ := by
  obtain ⟨b,p,S,E,J⟩ := bAgedUnwindPairs a d [c,2*v+1] ((.O,1)::(.W,x)::L) (corePack R) H
  have E' : (2*v+2)::(c+2)::a::d::[]=b::p::S := by
    simpa [agedUnwindFold,Nat.add_assoc] using E
  obtain ⟨rfl,rfl,rfl⟩ := by simpa using E'
  have K := bAgedUnwindToTall (v+1) x (c+1) L ((.W,a)::(.O,1)::(.W,d)::corePack R) (by
    simpa [corePack,Nat.mul_add,Nat.add_assoc] using J)
  simpa [oddRelayFeed,corePack,Nat.mul_add,Nat.add_assoc] using K

#print axioms bAgedTwoPairsToTall

/-- After those two motifs and the separator, a paid core finishes
at the exact arithmetic sweep of the freshly assembled feed. -/
theorem bAgedTwoPairsThroughTall {n : Nat} (a c d v x : Nat)
    (L : List (TokL × Nat)) (R : List Nat)
    (B : ClockBudget 4 ((c+1)::a::d::R))
    (H : MacroAt n ⟨.mBR,(.O,1)::(.W,a)::agedUnwindLeft [c,2*v+1] ((.O,1)::(.W,x)::L),
      (.W,d+1)::corePack R⟩) :
    ∃ e S, clockSweep 4 ((c+1)::a::d::R)=e::S ∧
      MacroAt (n+29+coreCount (R.length+2)) ⟨.mBR,(.O,1)::(.W,2*v+1)::(.Z,0)::(.W,x)::L,
        (.W,e+1)::corePack S⟩ := by
  have K := bAgedTwoPairsToTall a c d v x L R H
  obtain ⟨e,S,E,P⟩ := corePlanOfBudget (c+1) (a::d::R) B
  exact ⟨e,S,E,(P.runWithNoEThree (2*v) _ ((.Z,0)::(.W,x)::L) K).1⟩

#print axioms bAgedTwoPairsThroughTall

/-- The first paid rejoin core and the two-motif turn determine
the second full-core feed, preserving every remaining coordinate. -/
def agedSecondEntryData (f : Nat × List Nat × List (TokL × Nat)) :
    Nat × List Nat × List (TokL × Nat) :=
  match f with
  | (a,R,(.Z,0)::(.W,0)::(.Z,0)::(.W,c)::(.Z,0)::(.W,0)::(.Z,0)::(.W,v)::(.O,1)::(.W,x)::L) =>
    (v-1,(c+1)::(a+1)::clockSweep 4 R,(.Z,0)::(.W,x)::L)
  | _ => f

/-- The suffix forced by the W2 branch discharges the first
rejoined core and reaches the next entry 29 relays later.
The second feed is explicit; paying it is a separate guard. -/
theorem bAgedRejoinedThroughUnwind {n : Nat} (a p : Nat) (R : List Nat)
    (V : List (TokL × Nat)) (B : ClockBudget 4 ((2*p+1)::R))
    (U : AgedUnwindPrefix ((.Z,0)::V))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::V,
      oddRelayFeed ((2*p+1)::R)⟩) :
    ∃ c v x L d S, clockSweep 4 ((2*p+1)::R)=d::S ∧
      agedSecondEntryData (2*a+2, (2*p+1)::R, (.Z,0)::V)=
        (2*v,(c+1)::(2*a+3)::d::S,(.Z,0)::(.W,x)::L) ∧
      MacroAt (n+coreCount R.length+29)
        ⟨.mBR,(.O,2)::(.W,2*v+2)::(.Z,0)::(.W,x)::L,
          oddRelayFeed ((c+1)::(2*a+3)::d::S)⟩ := by
  obtain ⟨d,S,DS,K⟩ := bAgedRejoinedTallRuns a p R V B H
  obtain ⟨c,v,x,L,UP⟩ := U
  have K' : MacroAt (n+coreCount R.length)
      ⟨.mBR,(.O,1)::(.W,2*a+3)::agedUnwindLeft [c,2*v+1] ((.O,1)::(.W,x)::L),
        (.W,d+1)::corePack S⟩ := by
    change MacroAt _ ⟨.mBR,(.O,1)::(.W,2*a+3)::_,_⟩ at K
    simpa only [agedUnwindLeft,List.foldr_cons,List.foldr_nil,←UP] using K
  refine ⟨c,v,x,L,d,S,DS,?_,bAgedTwoPairsToTall (2*a+3) c d v x L S K'⟩
  rw [UP]
  simp [agedSecondEntryData,DS]

#print axioms bAgedRejoinedThroughUnwind

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
/-- The concrete prepared D2 packet reaches the second post-bypass
tall-core entry. This proves an additional counted interval, but
still takes the prepared checkpoint as a reachability hypothesis. -/
theorem aged323PreparedThroughUnwind {n : Nat}
    (H : MacroAt n aged323Prepared) :
    ∃ c v x L a d S, S.length=283 ∧
      agedSecondEntryData aged323RejoinData=(2*v,(c+1)::(2*a+3)::d::S,(.Z,0)::(.W,x)::L) ∧
      MacroAt (n+aged323BypassTime+coreCount 283+29)
        ⟨.mBR,(.O,2)::(.W,2*v+2)::(.Z,0)::(.W,x)::L,
          oddRelayFeed ((c+1)::(2*a+3)::d::S)⟩ := by
  obtain ⟨a,p,q,S,V,LS,B,U,ER,K⟩ := aged323PreparedThroughBypass H
  have shift (x y z : Nat) : n+x+y+z=n+(x+y+z) := by omega
  rw [shift] at K
  change MacroAt (n+aged323BypassTime) _ at K
  let R := clockSweep 8 ((2*q+1)::S)
  have LR : R.length=283 := by simp [R,LS]
  obtain ⟨c,v,x,L,d,S',E,ED,J⟩ := bAgedRejoinedThroughUnwind a p R V B U K
  have LL := clockSweep_length 4 ((2*p+1)::R)
  rw [E,List.length_cons,List.length_cons] at LL
  have LL' : S'.length=283 := by omega
  rw [LR] at J
  refine ⟨c,v,x,L,a,d,S',LL',?_,J⟩
  rw [ER]
  exact ED

#print axioms aged323PreparedThroughUnwind

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem aged323SecondTallBudget :
    ClockBudget 4 (agedSecondEntryData aged323RejoinData).2.1 := by
  apply checkClockBudgetAgedSound
  rfl

#print axioms aged323SecondTallBudget

/-- The second post-bypass tall core pays on the exact prepared
323-word packet. No new reachability hypothesis is introduced. -/
theorem aged323PreparedThroughSecondTall {n : Nat}
    (H : MacroAt n aged323Prepared) :
    ∃ c v x L a d S e Q,
      clockSweep 4 ((c+1)::(2*a+3)::d::S)=e::Q ∧
      MacroAt (n+aged323BypassTime+coreCount 283+29+coreCount 285)
        ⟨.mBR,(.O,1)::(.W,2*v+1)::(.Z,0)::(.W,x)::L,(.W,e+1)::corePack Q⟩ := by
  obtain ⟨c,v,x,L,a,d,S,LS,E,K⟩ := aged323PreparedThroughUnwind H
  have B := aged323SecondTallBudget
  rw [E] at B
  obtain ⟨e,Q,EQ,P⟩ := corePlanOfBudget (c+1) ((2*a+3)::d::S) B
  have J := (P.runWithNoEThree (2*v) _ ((.Z,0)::(.W,x)::L) K).1
  have LQ : ((2*a+3)::d::S).length=285 := by simp [LS]
  rw [LQ] at J
  exact ⟨c,v,x,L,a,d,S,e,Q,EQ,J⟩

#print axioms aged323PreparedThroughSecondTall
