import H452DeepOrigin111

namespace BB6.H452.ShortOriginTransport
open BB6.H452.Backward BB6.H452.DeepGate.Origin.L111

private theorem pathCell {T : Int → Bool} (h : patternHolds cShort ⟨.C,T⟩)
    (i : Int) (v : Bool) (atCell : (i,v) ∈ cShort.cells) : T i=v :=
  h.2 _ atCell

theorem shortRunBoth {T : Int → Bool} (h : patternHolds cShort ⟨.C,T⟩) :
    ∃ U, walk 6 ⟨.C,T⟩ = some ⟨.C,U⟩ ∧
        (∀ i ≥ 5, U i = T (i-2)) ∧ (∀ i ≤ 0, U i = T (i-2)) := by
  let t1 := moved 1 true T
  let t2 := moved 1 true t1
  let t3 := moved (-1) true t2
  let t4 := moved (-1) true t3
  let t5 := moved (-1) false t4
  let t6 := moved (-1) true t5
  have H0 := pathCell h 0 false (by decide)
  have H1 := pathCell h 1 false (by decide)
  have H2 := pathCell h 2 false (by decide)
  have HL := pathCell h (-1) false (by decide)
  have z1 : step ⟨.C,T⟩ = some ⟨.A,t1⟩ := by simp [step,instruction,H0,t1]
  have z2 : step ⟨.A,t1⟩ = some ⟨.B,t2⟩ := by
    have r : t1 0=false := by simp [t1,moved,H1]
    simp [step,instruction,r,t2]
  have z3 : step ⟨.B,t2⟩ = some ⟨.C,t3⟩ := by
    have r : t2 0=false := by simp [t2,t1,moved,H2]
    simp [step,instruction,r,t3]
  have z4 : step ⟨.C,t3⟩ = some ⟨.D,t4⟩ := by
    have r : t3 0=true := by simp [t3,t2,t1,moved]
    simp [step,instruction,r,t4]
  have z5 : step ⟨.D,t4⟩ = some ⟨.E,t5⟩ := by
    have r : t4 0=true := by simp [t4,t3,t2,t1,moved]
    simp [step,instruction,r,t5]
  have z6 : step ⟨.E,t5⟩ = some ⟨.C,t6⟩ := by
    have r : t5 0=false := by simp [t5,t4,t3,t2,t1,moved,HL]
    simp [step,instruction,r,t6]
  refine ⟨t6,?_,?_,?_⟩
  · rw [walk,z1]
    change walk 5 ⟨.A,t1⟩ = _
    rw [walk,z2]
    change walk 4 ⟨.B,t2⟩ = _
    rw [walk,z3]
    change walk 3 ⟨.C,t3⟩ = _
    rw [walk,z4]
    change walk 2 ⟨.D,t4⟩ = _
    rw [walk,z5]
    change walk 1 ⟨.E,t5⟩ = _
    rw [walk,z6]
    rfl
  · intro i hi
    have a1 : i + (-1) ≠ 0 := by omega
    have a2 : i + (-1) + (-1) ≠ 0 := by omega
    have a3 : i + (-1) + (-1) + (-1) ≠ 0 := by omega
    have a4 : i + (-1) + (-1) + (-1) + (-1) ≠ 0 := by omega
    have a5 : i + (-1) + (-1) + (-1) + (-1) + 1 ≠ 0 := by omega
    have a6 : i + (-1) + (-1) + (-1) + (-1) + 1 + 1 ≠ 0 := by omega
    have eq : i + (-1) + (-1) + (-1) + (-1) + 1 + 1 = i - 2 := by omega
    simp only [t6,t5,t4,t3,t2,t1,moved,a1,a2,a3,a4,a5,a6,ite_false]
    rw [eq]
  · intro i hi
    have a1 : i + (-1) ≠ 0 := by omega
    have a2 : i + (-1) + (-1) ≠ 0 := by omega
    have a3 : i + (-1) + (-1) + (-1) ≠ 0 := by omega
    have a4 : i + (-1) + (-1) + (-1) + (-1) ≠ 0 := by omega
    have a5 : i + (-1) + (-1) + (-1) + (-1) + 1 ≠ 0 := by omega
    have a6 : i + (-1) + (-1) + (-1) + (-1) + 1 + 1 ≠ 0 := by omega
    have eq : i + (-1) + (-1) + (-1) + (-1) + 1 + 1 = i - 2 := by omega
    simp only [t6,t5,t4,t3,t2,t1,moved,a1,a2,a3,a4,a5,a6,ite_false]
    rw [eq]

theorem shortRun {T : Int → Bool} (h : patternHolds cShort ⟨.C,T⟩) :
    ∃ U, walk 6 ⟨.C,T⟩ = some ⟨.C,U⟩ ∧ ∀ i ≥ 5, U i = T (i-2) := by
  obtain ⟨U,w,right,_⟩ := shortRunBoth h
  exact ⟨U,w,right⟩

theorem shortCannotCarryOneFromBlankRight {T : Int → Bool} {s : Cfg}
    (h : patternHolds cShort ⟨.C,T⟩) (w : walk 6 ⟨.C,T⟩=some s)
    (zero : ∀ i > 0, T i=false) : s.tape 7=false := by
  obtain ⟨U,hu,away⟩ := shortRun h
  have E : s = ⟨.C,U⟩ := Option.some.inj (w.symm.trans hu)
  subst s
  exact (away 7 (by decide)).trans (zero 5 (by decide))

def LeftSeven (T : Int → Bool) : Prop :=
  T 0=true ∧ T (-1)=true ∧ T (-2)=true ∧ T (-3)=false ∧
  T (-4)=true ∧ T (-5)=true ∧ T (-6)=false

theorem longRunBoth {T : Int → Bool} (h : LeftSeven T) :
    ∃ U, walk 7 ⟨.C,T⟩ = some ⟨.C,U⟩ ∧
        (∀ i ≥ 1, U (i+7) = T i) ∧ (∀ i ≤ 0, U i = T (i-7)) := by
  let t1 := moved (-1) true T
  let t2 := moved (-1) false t1
  let t3 := moved (-1) false t2
  let t4 := moved (-1) true t3
  let t5 := moved (-1) true t4
  let t6 := moved (-1) false t5
  let t7 := moved (-1) true t6
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  have z1 : step ⟨.C,T⟩ = some ⟨.D,t1⟩ := by
    have r : T 0=true := by simp [moved,h0]
    simp [step,instruction,r,t1]
  have z2 : step ⟨.D,t1⟩ = some ⟨.E,t2⟩ := by
    have r : t1 0=true := by simp [t1,moved,h1]
    simp [step,instruction,r,t2]
  have z3 : step ⟨.E,t2⟩ = some ⟨.B,t3⟩ := by
    have r : t2 0=true := by simp [t2,t1,moved,h2]
    simp [step,instruction,r,t3]
  have z4 : step ⟨.B,t3⟩ = some ⟨.C,t4⟩ := by
    have r : t3 0=false := by simp [t3,t2,t1,moved,h3]
    simp [step,instruction,r,t4]
  have z5 : step ⟨.C,t4⟩ = some ⟨.D,t5⟩ := by
    have r : t4 0=true := by simp [t4,t3,t2,t1,moved,h4]
    simp [step,instruction,r,t5]
  have z6 : step ⟨.D,t5⟩ = some ⟨.E,t6⟩ := by
    have r : t5 0=true := by simp [t5,t4,t3,t2,t1,moved,h5]
    simp [step,instruction,r,t6]
  have z7 : step ⟨.E,t6⟩ = some ⟨.C,t7⟩ := by
    have r : t6 0=false := by simp [t6,t5,t4,t3,t2,t1,moved,h6]
    simp [step,instruction,r,t7]
  refine ⟨t7,?_,?_,?_⟩
  · rw [walk,z1]
    change walk 6 ⟨.D,t1⟩ = _
    rw [walk,z2]
    change walk 5 ⟨.E,t2⟩ = _
    rw [walk,z3]
    change walk 4 ⟨.B,t3⟩ = _
    rw [walk,z4]
    change walk 3 ⟨.C,t4⟩ = _
    rw [walk,z5]
    change walk 2 ⟨.D,t5⟩ = _
    rw [walk,z6]
    change walk 1 ⟨.E,t6⟩ = _
    rw [walk,z7]
    rfl
  · intro i hi
    have a1 : i + 7 + (-1) ≠ 0 := by omega
    have a2 : i + 7 + (-1) + (-1) ≠ 0 := by omega
    have a3 : i + 7 + (-1) + (-1) + (-1) ≠ 0 := by omega
    have a4 : i + 7 + (-1) + (-1) + (-1) + (-1) ≠ 0 := by omega
    have a5 : i + 7 + (-1) + (-1) + (-1) + (-1) + (-1) ≠ 0 := by omega
    have a6 : i + 7 + (-1) + (-1) + (-1) + (-1) + (-1) + (-1) ≠ 0 := by omega
    have a7 : i + 7 + (-1) + (-1) + (-1) + (-1) + (-1) + (-1) + (-1) ≠ 0 := by omega
    have EQ : i + 7 + (-1) + (-1) + (-1) + (-1) + (-1) + (-1) + (-1) = i := by omega
    simp only [t7,t6,t5,t4,t3,t2,t1,moved,a1,a2,a3,a4,a5,a6,a7,ite_false]
    rw [EQ]

  · intro i hi
    have a1 : i + (-1) ≠ 0 := by omega
    have a2 : i + (-1) + (-1) ≠ 0 := by omega
    have a3 : i + (-1) + (-1) + (-1) ≠ 0 := by omega
    have a4 : i + (-1) + (-1) + (-1) + (-1) ≠ 0 := by omega
    have a5 : i + (-1) + (-1) + (-1) + (-1) + (-1) ≠ 0 := by omega
    have a6 : i + (-1) + (-1) + (-1) + (-1) + (-1) + (-1) ≠ 0 := by omega
    have a7 : i + (-1) + (-1) + (-1) + (-1) + (-1) + (-1) + (-1) ≠ 0 := by omega
    have EQ : i + (-1) + (-1) + (-1) + (-1) + (-1) + (-1) + (-1) = i-7 := by omega
    simp only [t7,t6,t5,t4,t3,t2,t1,moved,a1,a2,a3,a4,a5,a6,a7,ite_false]
    rw [EQ]

theorem longRun {T : Int → Bool} (h : LeftSeven T) :
    ∃ U, walk 7 ⟨.C,T⟩ = some ⟨.C,U⟩ ∧ ∀ i ≥ 1, U (i+7) = T i := by
  obtain ⟨U,w,right,_⟩ := longRunBoth h
  exact ⟨U,w,right⟩

/-- The left read into the repeated origin arm consists of three ones. -/
def CHead (s : Cfg) : Prop :=
  s.mode = .C ∧ s.tape 0=true ∧ s.tape (-1)=true ∧ s.tape (-2)=true

/-- A single right block, read out from the head, starts at offset j+1. -/
def Tile (T : Int → Bool) (j : Int) : Prop :=
  T (j+1)=true ∧ T (j+2)=false ∧ T (j+3)=true ∧ T (j+4)=true ∧
  T (j+5)=false ∧ T (j+6)=false ∧ T (j+7)=true

def Tiles (T : Int → Bool) (n : Nat) : Prop :=
  ∀ j : Nat, j<n → Tile T (7*(j : Int))

def CHeadSeven (s : Cfg) : Prop := CHead s ∧ LeftSeven s.tape

theorem peelOneBoth {s : Cfg} (hr : Reach s) (head : CHead s) (tile : Tile s.tape 0) :
    ∃ u, Reach u ∧
      ((patternHolds cShort u ∧ u.tape 5=true ∧ (∀ i ≤ 0, u.tape (i-2)=s.tape i) ∧ (∀ i ≥ 5, u.tape i=s.tape (i+2)) ∧ walk 6 u=some s) ∨
       (CHeadSeven u ∧ (∀ i ≥ 1, u.tape i = s.tape (i+7)) ∧ (∀ i ≤ 0, u.tape (i-7)=s.tape i) ∧ walk 7 u=some s)) := by
  obtain ⟨mode,h0,h1,h2⟩ := head
  obtain ⟨r1,r2,r3,r4,r5,r6,r7⟩ := tile
  simp only [Int.zero_add] at r1 r2 r3 r4 r5 r6 r7
  have P : patternHolds p0 s := by
    refine ⟨mode,?_⟩
    intro pt H
    simp only [p0,List.mem_cons,List.mem_nil_iff,or_false] at H
    rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨u,hu,⟨hs,ws⟩|⟨hl,wl⟩⟩ := exactCOriginFork hr P
  · rcases u with ⟨q,T⟩
    have Q : q=.C := hs.1
    subst q
    obtain ⟨U,run,away,left⟩ := shortRunBoth hs
    have es : s = ⟨.C,U⟩ := Option.some.inj (ws.symm.trans run)
    refine ⟨_,hu,Or.inl ⟨hs,?_,?_,?_,ws⟩⟩
    · have e := away 7 (by decide)
      rw [es] at r7
      exact e.symm.trans r7
    · intro i hi
      rw [es]
      exact (left i hi).symm
    · intro i hi
      rw [es]
      have e := (away (i+2) (by omega)).symm
      simpa only [show i+2-2=i by omega] using e
  · rcases u with ⟨q,T⟩
    have Q : q=.C := hl.1
    subst q
    have H : LeftSeven T := ⟨hl.2 (0,true) (by decide),hl.2 (-1,true) (by decide),
      hl.2 (-2,true) (by decide),hl.2 (-3,false) (by decide),hl.2 (-4,true) (by decide),
      hl.2 (-5,true) (by decide),hl.2 (-6,false) (by decide)⟩
    obtain ⟨U,run,away,left⟩ := longRunBoth H
    have es : s = ⟨.C,U⟩ := Option.some.inj (wl.symm.trans run)
    refine ⟨_,hu,Or.inr ⟨⟨⟨rfl,?_,?_,?_⟩,H⟩,?_,?_,wl⟩⟩
    · exact hl.2 (0,true) (by decide)
    · exact hl.2 (-1,true) (by decide)
    · exact hl.2 (-2,true) (by decide)
    · intro i hi
      rw [es]
      exact (away i hi).symm
    · intro i hi
      rw [es]
      exact (left i hi).symm

theorem peelOneSeven {s : Cfg} (hr : Reach s) (head : CHead s) (tile : Tile s.tape 0) :
    ∃ u, Reach u ∧
      ((patternHolds cShort u ∧ u.tape 5=true ∧ (∀ i ≤ 0, u.tape (i-2)=s.tape i) ∧ walk 6 u=some s) ∨
       (CHeadSeven u ∧ (∀ i ≥ 1, u.tape i = s.tape (i+7)) ∧ walk 7 u=some s)) := by
  obtain ⟨u,hu,⟨p,h,l,_,w⟩|⟨head,r,_,w⟩⟩ := peelOneBoth hr head tile
  · exact ⟨u,hu,Or.inl ⟨p,h,l,w⟩⟩
  · exact ⟨u,hu,Or.inr ⟨head,r,w⟩⟩

theorem peelOne {s : Cfg} (hr : Reach s) (head : CHead s) (tile : Tile s.tape 0) :
    ∃ u, Reach u ∧
      ((patternHolds cShort u ∧ u.tape 5=true ∧ walk 6 u=some s) ∨
       (CHead u ∧ (∀ i ≥ 1, u.tape i = s.tape (i+7)) ∧ walk 7 u=some s)) := by
  obtain ⟨u,hu,⟨p,h,_,w⟩|⟨head,shift,w⟩⟩ := peelOneSeven hr head tile
  · exact ⟨u,hu,Or.inl ⟨p,h,w⟩⟩
  · exact ⟨u,hu,Or.inr ⟨head.1,shift,w⟩⟩

theorem tilesAfterOne {s u : Cfg} {n : Nat} (tiles : Tiles s.tape (n+1))
    (shift : ∀ i ≥ 1, u.tape i=s.tape (i+7)) : Tiles u.tape n := by
  intro j hj
  have P := tiles (j+1) (by omega)
  unfold Tile at *
  have xy (k : Int) : 7*(j : Int)+k+7 = 7*((j+1 : Nat) : Int)+k := by omega
  have calc' (k : Int) (hk : k≥1) :
      u.tape (7*(j : Int)+k) = s.tape (7*((j+1 : Nat) : Int)+k) := by
    rw [shift _ (by omega),xy]
  exact ⟨(calc' 1 (by decide)).trans P.1,
    (calc' 2 (by decide)).trans P.2.1, (calc' 3 (by decide)).trans P.2.2.1,
    (calc' 4 (by decide)).trans P.2.2.2.1, (calc' 5 (by decide)).trans P.2.2.2.2.1,
    (calc' 6 (by decide)).trans P.2.2.2.2.2.1, (calc' 7 (by decide)).trans P.2.2.2.2.2.2⟩

/-- No right-length bound: every repeated block either peels a long origin,
or has a genuine short origin with a 1 behind the four indicated zeros. -/
theorem peelRepeated (n : Nat) {s : Cfg} (hr : Reach s) (head : CHead s)
    (tiles : Tiles s.tape n) :
    (∃ u, Reach u ∧ patternHolds cShort u ∧ u.tape 5=true) ∨
    (∃ u, Reach u ∧ CHead u ∧ ∀ i ≥ 1, u.tape i = s.tape (i+7*(n : Int))) := by
  induction n generalizing s with
  | zero =>
    exact Or.inr ⟨s,hr,head,by intro i hi; simp⟩
  | succ n ih =>
    have tile : Tile s.tape 0 := by simpa using tiles 0 (by omega)
    obtain ⟨u,hu,⟨p,h,_⟩|⟨uhead,shift,_⟩⟩ := peelOne hr head tile
    · exact Or.inl ⟨u,hu,p,h⟩
    · have R := tilesAfterOne tiles shift
      rcases ih hu uhead R with obstruction | ⟨v,hv,vhead,E⟩
      · exact Or.inl obstruction
      · refine Or.inr ⟨v,hv,vhead,?_⟩
        intro i hi
        rw [E i hi,shift _ (by omega)]
        congr 1 <;> omega

theorem peelRepeatedSeven (n : Nat) {s : Cfg} (hr : Reach s) (head : CHeadSeven s)
    (tiles : Tiles s.tape n) :
    (∃ u, Reach u ∧ patternHolds cShort u ∧ u.tape 5=true ∧ u.tape (-5)=false ∧ u.tape (-6)=true ∧ u.tape (-7)=true ∧ u.tape (-8)=false) ∨
    (∃ u, Reach u ∧ CHeadSeven u ∧ ∀ i ≥ 1, u.tape i = s.tape (i+7*(n : Int))) := by
  induction n generalizing s with
  | zero =>
    exact Or.inr ⟨s,hr,head,by intro i hi; simp⟩
  | succ n ih =>
    have tile : Tile s.tape 0 := by simpa using tiles 0 (by omega)
    obtain ⟨u,hu,⟨p,h,e,_⟩|⟨uhead,shift,_⟩⟩ := peelOneSeven hr head.1 tile
    · exact Or.inl ⟨u,hu,p,h,(e (-3) (by decide)).trans head.2.2.2.2.1,
        (e (-4) (by decide)).trans head.2.2.2.2.2.1,
        (e (-5) (by decide)).trans head.2.2.2.2.2.2.1,
        (e (-6) (by decide)).trans head.2.2.2.2.2.2.2⟩
    · have R := tilesAfterOne tiles shift
      rcases ih hu uhead R with obstruction | ⟨v,hv,vhead,E⟩
      · exact Or.inl obstruction
      · refine Or.inr ⟨v,hv,vhead,?_⟩
        intro i hi
        rw [E i hi,shift _ (by omega)]
        congr 1 <;> omega

#print axioms peelRepeated
#print axioms longRun
#print axioms shortCannotCarryOneFromBlankRight
end BB6.H452.ShortOriginTransport
