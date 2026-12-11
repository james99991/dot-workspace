import F368RightLanguage

set_option maxHeartbeats 1500000
namespace BB6.F368.FusedBoundary
open BB6.F368.TwoSweep
open BB6.F368.ThinGate
open BB6.F368.RightLanguage
open BB6.F368.WideGate (finitePre finiteRightSweep finiteSuffix)

/-- The four ways to end a fused wide-to-wide episode. The old tails
remain symbolic. This classifier is about the episode ends, not all
primitive A configurations. -/
inductive ExitShape : Zip → Prop
  | fQP (b : Bool) (L R : Side) : ExitShape (a b L (P (Q (P R))))
  | fQQ (b : Bool) (L R : Side) : ExitShape (a b L (P (Q (Q R))))
  | bP (L R : Side) : ExitShape (a false L (pre [true,false,true,false,true] R))
  | bQP (L R : Side) : ExitShape (a true (push false L)
      (pre [true,false,true,true,true,false,true] R))

def TailOK (R : Side) : Prop := Base R ∨ Stack R

def Frame : Mode → Side → Prop
  | .p, R | .qp, R => TailOK R
  | .qq, R => Stack R

private theorem appendP {R : Side} (h : TailOK R) : Stack (P R) :=
  h.elim bootStack (pushStack true)

private theorem modeStack {m : Mode} {R : Side} (h : Frame m R) :
    Stack (m.right R) := by
  cases m with
  | p => exact appendP h
  | qp => exact pushStack false (appendP h)
  | qq => exact pushStack false (pushStack false h)

private theorem shiftFrame {m : Mode} {R : Side} (h : Frame m R) :
    Frame m.addQ (m.qTail R) := by
  cases m with
  | p => exact h
  | qp => exact appendP h
  | qq => exact pushStack false h

private theorem asLoop {s : S} (h : Good s) : Loop s :=
  h.elim Or.inl (fun x => Or.inr (Or.inr x))

private theorem tailLanguage (w : List Bool) (g : Good (run .s0 w))
    {R : Side} (h : TailOK R) : Lang (pre w R) := by
  rcases h with h | ⟨S,bs,h,rfl⟩
  · exact goodConcat w g h
  · exact finishPack w (asLoop g) bs h

private theorem stackLanguage (w : List Bool) (g : Loop (run .s0 w))
    {R : Side} (h : Stack R) : Lang (pre w R) := by
  obtain ⟨S,bs,h,rfl⟩ := h
  exact finishPack w g bs h

private theorem connectorStackSuffix (w : List Bool) (g : Loop (run .s3 w))
    {R : Side} (h : Stack R) :
    ∃ v, pre w R=pre v zeroSide ∧ Good (run .s3 v) := by
  obtain ⟨T,bs,h,rfl⟩ := h
  have K : Good (run .s3 (w++words bs++p)) := by
    change Good (List.foldl step .s3 (w++words bs++p))
    rw [List.foldl_append,List.foldl_append]
    exact loopFinish _ (loopWords _ g bs)
  rcases h with rfl | ⟨u,rfl,hu⟩
  · exact ⟨w++words bs++p,by simp only [preAppend],K⟩
  · refine ⟨w++words bs++p++false::u,?_,?_⟩
    · simp only [preAppend]
    · change Good (List.foldl step .s3 ((w++words bs++p)++false::u))
      rw [List.foldl_append]
      rcases K with K|K <;> rw [show List.foldl step .s3 (w++words bs++p)=_ from K] <;> exact hu

private theorem connectorBase (w : List Bool) (g : Good (run .s3 w))
    {R : Side} (h : TailOK R) : Base (push false (pre w R)) := by
  apply Or.inr
  rcases h with (rfl | ⟨u,rfl,hu⟩) | hs
  · exact ⟨w,rfl,g⟩
  · refine ⟨w++false::u,by
      change push false (pre w (pre (false::u) zeroSide))=push false (pre (w++false::u) zeroSide)
      rw [preAppend],?_⟩
    change Good (List.foldl step .s3 (w++false::u))
    rw [List.foldl_append]
    rcases g with g|g <;> rw [show List.foldl step .s3 w=_ from g] <;> exact hu
  · obtain ⟨v,e,hv⟩ := connectorStackSuffix w (asLoop g) hs
    exact ⟨v,congrArg (push false) e,hv⟩

private theorem connectorStack (w : List Bool) (g : Loop (run .s3 w))
    {R : Side} (h : Stack R) : Base (push false (pre w R)) := by
  obtain ⟨v,e,hv⟩ := connectorStackSuffix w g h
  exact Or.inr ⟨v,congrArg (push false) e,hv⟩

theorem thinExitFrame {m : Mode} {L R : Side} (h : ThinLeave m L)
    (fr : Frame m R) :
    ∃ n c, 0<n ∧ zrun n (d0 L (m.right R))=some c ∧ ExitShape c ∧ Lang c.r := by
  induction h generalizing R with
  | fQP b L =>
    exact ⟨3,_,by decide,fOnQ b L (P R),.fQP b L R,
      tailLanguage [true,false,true,false,true,true,true,false,true] (Or.inr rfl) fr⟩
  | fQQ b L =>
    exact ⟨3,_,by decide,fOnQ b L (Q R),.fQQ b L R,
      stackLanguage [true,false,true,false,true,true,false,true,true] (Or.inr (Or.inl rfl)) fr⟩
  | bP L =>
    exact ⟨10,_,by decide,bOnP L R,.bP L R,
      tailLanguage [true,false,true,false,true] (Or.inl rfl) fr⟩
  | bQP L =>
    exact ⟨3,_,by decide,bOnQP L R,.bQP L R,
      tailLanguage [true,false,true,true,true,false,true] (Or.inr rfl) fr⟩
  | @packetP m L h ih =>
    obtain ⟨n,c,hn,hh,e,l⟩ := ih (R:=m.right R) (Or.inr (modeStack fr))
    exact ⟨3+n,c,by omega,by rw [zrunAdd,left010,Option.bind_some]; exact hh,e,l⟩
  | @packetQ m L b h ih =>
    obtain ⟨n,c,hn,hh,e,l⟩ := ih (R:=m.qTail R) (shiftFrame fr)
    refine ⟨(if b then 5 else 7)+n,c,by omega,?_,e,l⟩
    rw [zrunAdd,left10,Option.bind_some]
    change zrun n (d0 L (Q (m.right R)))=_
    rw [qShift]
    exact hh
  | @thinF b L h ih =>
    obtain ⟨n,c,hn,hh,e,l⟩ := ih (R:=push false (push true R))
      (Or.inl (connectorBase [true] (Or.inl rfl) fr))
    refine ⟨3+(9+n),c,by omega,?_,e,l⟩
    rw [zrunAdd,Mode.right,fOnP,Option.bind_some,zrunAdd,enter,Option.bind_some]
    exact hh
  | @thinB L h ih =>
    obtain ⟨n,c,hn,hh,e,l⟩ := ih (R:=push false (pre [true,true] R))
      (Or.inl (connectorStack [true,true] (Or.inr (Or.inl rfl)) fr))
    refine ⟨3+(9+n),c,by omega,?_,e,l⟩
    rw [zrunAdd,Mode.right,bOnQQ,Option.bind_some,zrunAdd,enter,Option.bind_some]
    exact hh

theorem exitPrefix {c : Zip} (h : ExitShape c) : Prefix101 c.r := by
  cases h <;> exact ⟨_,rfl⟩

theorem exitTag {c : Zip} (h : ExitShape c) :
    c.q=.a ∧ (c.r 3=false ∨ (c.bit=true ∧ c.l 0=false ∧ c.r 4=true)) := by
  cases h
  case bQP => exact ⟨rfl,Or.inr ⟨rfl,rfl,rfl⟩⟩
  all_goals exact ⟨rfl,Or.inl rfl⟩

theorem zeroHeadFourthZero {c : Zip} (h : ExitShape c) (hb : c.bit=false) :
    c.r 3=false := by
  rcases (exitTag h).2 with e|⟨e,_,_⟩
  · exact e
  · rw [hb] at e
    contradiction

/-- At every finite, certified right-language A entrance, one full
fused episode either really queries D1, or really returns with one
of the four tags and the right language intact. Both sides remain
finite. No maximum depth or hypothesis on the old left is used. -/
theorem fusedEpisodeFrame (x : Bool) (L R : Side)
    (fl : FiniteSide L) (fr : FiniteSide R) (pr : Prefix101 R) (hr : Lang R) :
    (∃ n J K, 0<n ∧ zrun n (a x L R)=some (d1 J K)) ∨
    (∃ n c, 0<n ∧ zrun n (a x L R)=some c ∧ ExitShape c ∧
      Lang c.r ∧ FiniteSide c.l ∧ FiniteSide c.r) := by
  obtain ⟨j,fj⟩ := fr
  obtain ⟨n,LL,RR,hs⟩ := finiteRightSweep j x L R fj
  obtain ⟨T,e⟩ := firstDepositOne hs hr pr
  have B : R 0=true := by obtain ⟨S,rfl⟩ := pr; rfl
  obtain ⟨lf,_,_⟩ := rightSweepProperties hs fl (Or.inr B)
  have tf : FiniteSide T := by
    have j := finiteSuffix lf
    rw [e] at j
    exact j
  have reach : zrun (n+3) (a x L R)=some (d0 T (P RR)) := by
    rw [zrunAdd,rightSweepSound hs,Option.bind_some,e]
    exact left010 _ _
  obtain ⟨w,rfl⟩ := finitePre tf
  rcases zerosResolve (w.foldl readBit (.start .p)) with yes|no
  · have good : Accepts (.start .p) (pre w zeroSide) := acceptPref (bs:=w) ⟨9,yes⟩
    obtain ⟨k,J,K,hh⟩ := thinHitSound ((scannerExact _ _).mp good) RR
    exact Or.inl ⟨n+3+k,J,K,by omega,by rw [zrunAdd,reach,Option.bind_some]; exact hh⟩
  · have hh : feed (w.length+9) (.start .p) (pre w zeroSide)=.exit :=
      (feedPrefix w (.start .p) zeroSide 9).trans no
    obtain ⟨k,c,hk,j,l,u⟩ := thinExitFrame (exitImpliesLeave _ _ _ hh) (R:=RR)
      (Or.inl (rightBase hs hr))
    have Z : zrun (n+3+k) (a x L R)=some c := by rw [zrunAdd,reach,Option.bind_some]; exact j
    exact Or.inr ⟨n+3+k,c,by omega,Z,l,u,finiteRuns fl ⟨_,fj⟩ Z⟩

/-- The selected blank-rooted episode boundaries, using the newly
certified output alphabet. This relation does not include unrelated
primitive A configurations. -/
inductive BoundaryReach : Zip → Prop
  | seed : BoundaryReach (a false zeroSide (P zeroSide))
  | next {c d : Zip} {n : Nat} :
      BoundaryReach c → 0<n → zrun n c=some d → ExitShape d → BoundaryReach d

theorem boundaryTags {c : Zip} (h : BoundaryReach c) :
    c.q=.a ∧ (c.r 3=false ∨ (c.bit=true ∧ c.l 0=false ∧ c.r 4=true)) := by
  cases h with
  | seed => exact ⟨rfl,Or.inl rfl⟩
  | next _ _ _ e => exact exitTag e

private theorem prefixOfDefined {n m : Nat} {c d : Zip} (h : zrun m c=some d)
    (le : n≤m) : ∃ t, zrun n c=some t := by
  rw [show m=n+(m-n) by omega,zrunAdd] at h
  cases e : zrun n c with
  | none => simp [e] at h
  | some t => exact ⟨t,rfl⟩

/-- Certificate interface for an eventual A6-style family proof:
only a seed and an exact positive return inside the family are
required. It does not assert that a closed family is known. -/
theorem familyDefined (F : Zip → Prop)
    (next : ∀ c, F c → ∃ k d, 0<k ∧ zrun k c=some d ∧ F d)
    {c : Zip} (h : F c) (n : Nat) : ∃ d, zrun n c=some d := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    obtain ⟨k,d,hk,run,hf⟩ := next c h
    by_cases q : n≤k
    · exact prefixOfDefined run q
    · obtain ⟨t,e⟩ := ih (n-k) (by omega) hf
      exact ⟨t,by rw [show n=k+(n-k) by omega,zrunAdd,run,Option.bind_some]; exact e⟩

theorem blankDefinedOfFamily (F : Zip → Prop) (h : F (a false zeroSide (P zeroSide)))
    (next : ∀ c, F c → ∃ k d, 0<k ∧ zrun k c=some d ∧ F d)
    (n : Nat) :
    ∃ d, BB6.F368.RawFour.run n BB6.F368.RawFour.blank=some d := by
  obtain ⟨d,Z⟩ : ∃ d, zrun n (readRaw BB6.F368.RawFour.blank)=some d := by
    by_cases q : n≤7
    · exact prefixOfDefined blankRightDfa.1 q
    · obtain ⟨t,T⟩ := familyDefined F next h (n-7)
      exact ⟨t,by rw [show n=7+(n-7) by omega,zrunAdd,blankRightDfa.1,Option.bind_some]; exact T⟩
  rw [zrunRefines] at Z
  cases e : BB6.F368.RawFour.run n BB6.F368.RawFour.blank with
  | none => simp [e] at Z
  | some c => exact ⟨c,rfl⟩

#print axioms thinExitFrame
#print axioms fusedEpisodeFrame
#print axioms zeroHeadFourthZero
#print axioms blankDefinedOfFamily
end BB6.F368.FusedBoundary
