import F368RightLanguage

namespace BB6.F368.LeftProvenance
open BB6.F368.TwoSweep
open BB6.F368.ThinGate (P Q Mode Scan readBit feed feedPrefix feedExit ThinLeave Leaves thin fOnQ bOnP bOnQP fOnP bOnQQ qShift enter)

/-- The left scan can delete old near-head cells and, on one normalized
exit, insert one zero. It never writes a one into the inherited suffix. -/
def Survivor (L U : Side) : Prop :=
  ∃ bits T, L=pre bits T ∧ (U=T ∨ U=push false T)

theorem survivorPre (bs : List Bool) {L U : Side} (h : Survivor L U) :
    Survivor (pre bs L) U := by
  obtain ⟨bits,T,rfl,e⟩ := h
  exact ⟨bs++bits,T,(preAppend bs bits T).symm,e⟩

theorem normalizedSurvivor {L R n c} (h : LeftSweep L R n c)
    (entry : L 0=false ∨ Ready R) (ha : c.q=.a) :
    ∃ k x L' R', zrun k c=some (a x L' (P R')) ∧ Survivor L L' := by
  induction h with
  | hit => cases ha
  | returnF b L R => exact ⟨0,b,L,R,rfl,[false,false,b],L,rfl,Or.inl rfl⟩
  | returnB L R =>
    rcases entry with hl|hr
    · contradiction
    · rcases hr with ⟨T,rfl⟩|⟨T,rfl⟩
      · exact ⟨7,false,L,pre [false,true] T,bConnector _ _,[true,true],L,rfl,Or.inl rfl⟩
      · exact ⟨0,true,push false L,push true T,rfl,[true,true],L,rfl,Or.inr rfl⟩
  | consume010 _ ih =>
    obtain ⟨k,x,L',R',z,h⟩ := ih (Or.inr (Or.inl ⟨_,rfl⟩)) ha
    exact ⟨k,x,L',R',z,survivorPre [false,true,false] h⟩
  | consume10 b _ ih =>
    obtain ⟨k,x,L',R',z,h⟩ := ih (Or.inr (Or.inr ⟨_,rfl⟩)) ha
    exact ⟨k,x,L',R',z,survivorPre [true,false,b] h⟩

def LongSurvivor (L U : Side) : Prop :=
  ∃ bits T, 2≤bits.length ∧ L=pre bits T ∧ (U=T ∨ U=push false T)

theorem longSurvivorPre (bs : List Bool) {L U : Side} (h : LongSurvivor L U) :
    LongSurvivor (pre bs L) U := by
  obtain ⟨bits,T,d,rfl,e⟩ := h
  exact ⟨bs++bits,T,by simp; omega,(preAppend bs bits T).symm,e⟩

theorem dropKnown {bs ws : List Bool} {L T : Side}
    (d : bs.length≤ws.length) (e : pre bs L=pre ws T) :
    L=pre (ws.drop bs.length) T := by
  induction bs generalizing ws with
  | nil => exact e
  | cons b bs ih =>
    cases ws with
    | nil => simp at d
    | cons w ws =>
      apply ih (by simp at d ⊢; omega)
      exact congrArg pop e

theorem spliceVirtual {bs cut : List Bool} {L U : Side}
    (s : LongSurvivor (pre bs L) U) (t : bs.length≤2)
    (u : 2≤cut.length) :
    LongSurvivor (pre cut L) U := by
  obtain ⟨w,T,d,e,g⟩ := s
  have E := dropKnown (Nat.le_trans t d) e
  refine ⟨cut++w.drop bs.length,T,?_,?_,g⟩
  · simp; omega
  · rw [preAppend,←E]

def ExitCut (s : Scan) (L U : Side) : Prop :=
  ∃ w T, 2≤w.length ∧ L=pre w T ∧ (U=T ∨ U=push false T) ∧
    feed w.length s L=.exit

theorem exitCutPre (s : Scan) (bs : List Bool) {L U : Side}
    (h : ExitCut (bs.foldl readBit s) L U) : ExitCut s (pre bs L) U := by
  obtain ⟨w,T,d,e,g,f⟩ := h
  refine ⟨bs++w,T,by simp; omega,?_,g,?_⟩
  · rw [e,preAppend]
  · rw [List.length_append,feedPrefix]
    exact f

theorem exitCutVirtual {s t : Scan} {bs cut : List Bool} {L U : Side}
    (h : ExitCut t (pre bs L) U) (bb : bs.length≤2)
    (cc : 2≤cut.length) (eq : cut.foldl readBit s=bs.foldl readBit t) :
    ExitCut s (pre cut L) U := by
  obtain ⟨w,T,d,e,g,f⟩ := h
  have B := Nat.le_trans bb d
  have E := dropKnown B e
  have H := feedPrefix bs t L (w.length-bs.length)
  rw [Nat.add_sub_of_le B] at H
  refine ⟨cut++w.drop bs.length,T,by simp; omega,?_,g,?_⟩
  · rw [preAppend,←E]
  · rw [List.length_append,List.length_drop,feedPrefix,eq,←H]
    exact f

/-- Every escaping thin episode deletes a prefix of its *original*
left stream, with at most a single inserted zero. F/P and B/QQ
introduce virtual bits, but those are exhausted before the exit. -/
theorem thinExitSurvivor {m L} (h : ThinLeave m L) (R : Side) :
    ∃ n c, zrun n (d0 L (m.right R))=some c ∧ Leaves c ∧ ExitCut (.start m) L c.l := by
  induction h generalizing R with
  | fQP b L => exact ⟨3,_,fOnQ b L (P R),⟨rfl,Or.inl rfl⟩,[false,false,b],L,by simp,rfl,Or.inl rfl,rfl⟩
  | fQQ b L => exact ⟨3,_,fOnQ b L (Q R),⟨rfl,Or.inl rfl⟩,[false,false,b],L,by simp,rfl,Or.inl rfl,rfl⟩
  | bP L => exact ⟨10,_,bOnP L R,⟨rfl,Or.inl rfl⟩,[true,true],L,by simp,rfl,Or.inl rfl,rfl⟩
  | bQP L => exact ⟨3,_,bOnQP L R,⟨rfl,Or.inr rfl⟩,[true,true],L,by simp,rfl,Or.inr rfl,rfl⟩
  | @packetP m L h ih =>
    obtain ⟨n,c,hh,e,s⟩ := ih (m.right R)
    exact ⟨3+n,c,by rw [zrunAdd,left010,Option.bind_some]; exact hh,e,
      exitCutPre (.start m) [false,true,false] s⟩
  | @packetQ m L b h ih =>
    obtain ⟨n,c,hh,e,s⟩ := ih (m.qTail R)
    have C : ExitCut (.start m) (pre [true,false,b] L) c.l := by
      cases b <;> exact exitCutPre (.start m) [true,false,_] s
    refine ⟨(if b then 5 else 7)+n,c,?_,e,C⟩
    rw [zrunAdd,left10,Option.bind_some]
    change zrun n (d0 L (Q (m.right R)))=_
    rw [qShift]
    exact hh
  | @thinF b L h ih =>
    obtain ⟨n,c,hh,e,s⟩ := ih (push false (push true R))
    refine ⟨3+(9+n),c,?_,e,exitCutVirtual (bs:=[!b]) (cut:=[false,false,b]) s (by simp) (by simp) (by cases b <;> rfl)⟩
    rw [zrunAdd,Mode.right,fOnP,Option.bind_some,zrunAdd,enter,Option.bind_some]
    exact hh
  | @thinB L h ih =>
    obtain ⟨n,c,hh,e,s⟩ := ih (push false (pre [true,true] R))
    refine ⟨3+(9+n),c,?_,e,exitCutVirtual (bs:=[false,false]) (cut:=[true,true]) s (by simp) (by simp) rfl⟩
    rw [zrunAdd,Mode.right,bOnQQ,Option.bind_some,zrunAdd,enter,Option.bind_some]
    exact hh

#print axioms thinExitSurvivor
/-- At the certified right shape, a fused wide-to-wide episode
either stops or has a single prefix cut relative to the deposited
left tape. It cannot hide arbitrary changes made by thin restarts. -/
theorem fusedExitSurvivor {x L R n LL RR} (h : RightSweep x L R n LL RR)
    (fl : FiniteSide L) (pr : Prefix101 R) (hr : BB6.F368.RightLanguage.Lang R) :
    (BB6.F368.ThinGate.Accepts (.start .qp) LL ∧ ∃ k J K, zrun k (a x L R)=some (d1 J K)) ∨
    (∃ k c, zrun k (a x L R)=some c ∧ Leaves c ∧ ExitCut (.start .qp) LL c.l) := by
  open BB6.F368.ThinGate in
    obtain ⟨T,e⟩ := BB6.F368.RightLanguage.firstDepositOne h hr pr
    have B : R 0=true := by obtain ⟨S,rfl⟩ := pr; rfl
    obtain ⟨lf,_,_⟩ := rightSweepProperties h fl (Or.inr B)
    have tf : FiniteSide T := by
      have j := BB6.F368.WideGate.finiteSuffix lf
      rw [e] at j
      exact j
    have reach : zrun (n+3) (a x L R)=some (d0 T (P RR)) := by
      rw [zrunAdd,rightSweepSound h,Option.bind_some,e]
      exact left010 _ _
    obtain ⟨w,rfl⟩ := BB6.F368.WideGate.finitePre tf
    rcases zerosResolve (w.foldl readBit (.start .p)) with yes|no
    · have good : Accepts (.start .p) (pre w zeroSide) := acceptPref (bs:=w) ⟨9,yes⟩
      obtain ⟨k,J,K,hh⟩ := thinHitSound ((scannerExact _ _).mp good) RR
      exact Or.inl ⟨e.symm ▸ acceptPref (bs:=[false,true,false]) good,
        n+3+k,J,K,by rw [zrunAdd,reach,Option.bind_some]; exact hh⟩
    · have hh : feed (w.length+9) (.start .p) (pre w zeroSide)=.exit :=
        (feedPrefix w (.start .p) zeroSide 9).trans no
      obtain ⟨k,c,j,l,u⟩ := thinExitSurvivor (exitImpliesLeave _ _ _ hh) RR
      exact Or.inr ⟨n+3+k,c,by rw [zrunAdd,reach,Option.bind_some]; exact j,l,
        e.symm ▸ exitCutPre (.start .qp) [false,true,false] u⟩

#print axioms fusedExitSurvivor
def Has11 (s : Side) : Prop := ∃ i, s i=true ∧ s (i+1)=true

theorem preIndex (w : List Bool) (L : Side) (i : Nat) :
    pre w L (w.length+i)=L i := by
  exact BB6.F368.RightLanguage.preIndex w L i

theorem inherit11 {L U : Side} (h : Survivor L U) (t : Has11 U) :
    Has11 L := by
  obtain ⟨w,T,rfl,e⟩ := h
  obtain ⟨i,h0,h1⟩ := t
  rcases e with rfl|rfl
  · exact ⟨w.length+i,by rw [preIndex]; exact h0,by
      rw [show w.length+i+1=w.length+(i+1) by omega,preIndex]
      exact h1⟩
  · cases i with
    | zero => contradiction
    | succ i =>
      exact ⟨w.length+i,by rw [preIndex]; exact h0,by
        rw [show w.length+i+1=w.length+(i+1) by omega,preIndex]
        exact h1⟩

theorem pairBirth (b : Bool) (L : Side) (h : Has11 (pre [false,b] L)) :
    Has11 L ∨ (b=true ∧ L 0=true) := by
  obtain ⟨i,h0,h1⟩ := h
  cases i with
  | zero => contradiction
  | succ i =>
    cases i with
    | zero => exact Or.inr ⟨h0,h1⟩
    | succ i => exact Or.inl ⟨i,h0,h1⟩

/-- Only the join between deposited pairs and the old left can
create a new 11. Its exact source guard is head 0 and old-left head 1. -/
theorem birthDeposit (x : Bool) (vs : List Bool) (L : Side)
    (h : Has11 (pre (deposition x vs) L)) :
    Has11 L ∨ (x=false ∧ L 0=true) := by
  induction vs generalizing x L with
  | nil => exact Or.inl h
  | cons v vs ih =>
    rw [deposition,preAppend] at h
    rcases ih v (pre [false,!x] L) h with h|⟨_,h⟩
    · rcases pairBirth (!x) L h with h|⟨hx,hL⟩
      · exact Or.inl h
      · cases x with
        | false => exact Or.inr ⟨rfl,hL⟩
        | true => contradiction
    · contradiction

def AdjAt (s : Side) (i : Nat) : Prop := s i=true ∧ s (i+1)=true

theorem pairOrigin (b : Bool) (L : Side) (i : Nat)
    (h : AdjAt (pre [false,b] L) i) :
    (∃ j, i=2+j ∧ AdjAt L j) ∨ (i=1 ∧ b=true ∧ L 0=true) := by
  cases i with
  | zero => have E := h.1; contradiction
  | succ i =>
    cases i with
    | zero => exact Or.inr ⟨rfl,h⟩
    | succ i => exact Or.inl ⟨i,by omega,h⟩

/-- In head-outward coordinates an adjacent 11 is either already
present on the old side, shifted by the entire deposit, or is exactly
at the join (its second cell is the old left head). -/
theorem depositOrigin (x : Bool) (vs : List Bool) (L : Side) (i : Nat)
    (h : AdjAt (pre (deposition x vs) L) i) :
    (∃ j, i=(deposition x vs).length+j ∧ AdjAt L j) ∨
    (i+1=(deposition x vs).length ∧ x=false ∧ L 0=true) := by
  induction vs generalizing x L i with
  | nil => exact Or.inl ⟨i,by simp [deposition],h⟩
  | cons v vs ih =>
    rw [deposition,preAppend] at h
    rcases ih v (pre [false,!x] L) i h with ⟨j,hj,H⟩|⟨_,_,H⟩
    · rcases pairOrigin (!x) L j H with ⟨m,hm,hm'⟩|⟨e,J,K⟩
      · exact Or.inl ⟨m,by simp only [deposition,List.length_append]; simp; omega,hm'⟩
      · refine Or.inr ⟨by simp only [deposition,List.length_append]; simp; omega,?_,K⟩
        cases x <;> first | rfl | contradiction
    · contradiction

/-- A newly created adjacency cannot remain after the left sweep has
consumed the whole deposited bank. The optional prefix zero on B/Q
cannot create one either. -/
theorem surviveBirthBeforeBankEnd (x : Bool) (vs : List Bool) (L T U : Side) (w : List Bool)
    (h : pre (deposition x vs) L = pre w T) (hu : U=T ∨ U=push false T)
    (old : ¬ Has11 L) (new : Has11 U) :
    w.length < (deposition x vs).length := by
  obtain ⟨i,h0,h1⟩ : Has11 T := by
    rcases hu with rfl|rfl
    · exact new
    · obtain ⟨i,h0,h1⟩ := new
      cases i with
      | zero => contradiction
      | succ i => exact ⟨i,h0,h1⟩
  have H : AdjAt (pre (deposition x vs) L) (w.length+i) := by
    rw [h]
    exact ⟨by rw [preIndex]; exact h0,by
      rw [show w.length+i+1=w.length+(i+1) by omega,preIndex]; exact h1⟩
  rcases depositOrigin x vs L (w.length+i) H with ⟨j,_,hj⟩|⟨G,_,_⟩
  · exact False.elim (old ⟨j,hj⟩)
  · omega

theorem createdAtJoin (vs : List Bool) (L : Side) (nonempty : vs≠[])
    (head1 : L 0=true) :
    AdjAt (pre (deposition false vs) L) ((deposition false vs).length-1) := by
  cases vs with
  | nil => contradiction
  | cons v vs =>
    rw [deposition,preAppend]
    have H : ((deposition v vs ++ [false,!false]).length-1) =
        (deposition v vs).length+1 := by simp
    rw [H]
    exact ⟨by rw [preIndex]; rfl,by
      rw [show (deposition v vs).length+1+1=(deposition v vs).length+2 by omega,preIndex]
      exact head1⟩

theorem adjacencyRetained {L T U : Side} {w : List Bool} (e : L=pre w T)
    (out : U=T ∨ U=push false T) {i : Nat} (q : w.length≤i)
    (h : AdjAt L i) : Has11 U := by
  have E : w.length+(i-w.length)=i := by omega
  have A' : AdjAt T (i-w.length) := by
    obtain ⟨a,b⟩ := h
    rw [e,← E,preIndex] at a
    have H : i+1=w.length+((i-w.length)+1) := by omega
    rw [e,H,preIndex] at b
    exact ⟨a,b⟩
  rcases out with rfl|rfl
  · exact ⟨_,A'⟩
  · exact ⟨(i-w.length)+1,A'⟩

/-- At a genuinely new seam, erasing that adjacency is equivalent
to consuming the entire bank. A B/Q leading zero does not change it. -/
theorem erasureIffBankGone (vs : List Bool) (L T U : Side) (w : List Bool)
    (nonempty : vs≠[]) (head1 : L 0=true) (old : ¬ Has11 L)
    (h : pre (deposition false vs) L=pre w T) (hu : U=T ∨ U=push false T) :
    ¬ Has11 U ↔ (deposition false vs).length≤w.length := by
  constructor
  · intro no
    by_cases J : (deposition false vs).length≤w.length
    · exact J
    · have M : w.length≤(deposition false vs).length-1 := by omega
      exact False.elim (no (adjacencyRetained h hu M (createdAtJoin vs L nonempty head1)))
  · intro H j
    have B := surviveBirthBeforeBankEnd false vs L T U w h hu old j
    omega

#print axioms erasureIffBankGone
#print axioms depositOrigin
#print axioms surviveBirthBeforeBankEnd
/-- If a full return produces any adjacent left 11 where there was
none before, the input must have a leading old-left seam at head 0.
The normalization connector is included. This is a birth constraint,
not a proof that authentic seams cannot survive to a later return. -/
theorem outerBirth {x L R n LL RR m c}
    (hR : RightSweep x L R n LL RR) (hL : LeftSweep LL RR m c)
    (ha : c.q=.a) (fl : FiniteSide L) (pr : Prefix101 R) :
    ∃ k y L' R', zrun (n+m+k) (a x L R)=some (a y L' (P R')) ∧
      (Has11 L' → Has11 L ∨ (x=false ∧ L 0=true)) := by
  have B : R 0=true := by obtain ⟨T,rfl⟩ := pr; rfl
  obtain ⟨_,hz,_⟩ := rightSweepProperties hR fl (Or.inr B)
  obtain ⟨k,y,L',R',hn,hs⟩ := normalizedSurvivor hL (Or.inl hz) ha
  obtain ⟨vs,T,_,hv,_⟩ := rightSweepBankSpec hR
  refine ⟨k,y,L',R',?_,?_⟩
  · rw [zrunAdd,zrunAdd,rightSweepSound hR,Option.bind_some,leftSweepSound hL,Option.bind_some]
    exact hn
  · intro j
    have H := inherit11 hs j
    rw [hv] at H
    exact birthDeposit x vs L H

/-- The seam-birth criterion survives fusion of an arbitrarily long
thin episode. If there are no old adjacencies, retaining a new 11
certifies both its source guard and a cut strictly inside the bank. -/
theorem fusedBirth {x L R n LL RR} (h : RightSweep x L R n LL RR)
    (fl : FiniteSide L) (pr : Prefix101 R) (hr : BB6.F368.RightLanguage.Lang R) :
    (∃ k J K, zrun k (a x L R)=some (d1 J K)) ∨
    (∃ k c, zrun k (a x L R)=some c ∧ Leaves c ∧
       (¬ Has11 L → Has11 c.l →
         x=false ∧ L 0=true ∧ ∃ vs w T,
           LL=pre (deposition x vs) L ∧ LL=pre w T ∧
           (c.l=T ∨ c.l=push false T) ∧ w.length<(deposition x vs).length)) := by
  rcases fusedExitSurvivor h fl pr hr with stop|⟨k,c,z,e,s⟩
  · exact Or.inl stop.2
  · apply Or.inr
    refine ⟨k,c,z,e,?_⟩
    obtain ⟨vs,W,_,eqBank,_⟩ := rightSweepBankSpec h
    obtain ⟨w,T,_,eqCut,S,_⟩ := s
    intro N H
    rcases birthDeposit x vs L (eqBank ▸ inherit11 ⟨w,T,eqCut,S⟩ H) with prior|⟨hx,hL⟩
    · exact False.elim (N prior)
    · exact ⟨hx,hL,vs,w,T,eqBank,eqCut,S,
        surviveBirthBeforeBankEnd x vs L T c.l w (eqBank.symm.trans eqCut) S N H⟩

#print axioms fusedBirth
theorem exitMonotone (n m : Nat) (s : Scan) (L : Side) (lt : n≤m)
    (h : feed n s L=.exit) : feed m s L=.exit := by
  induction n generalizing m s L with
  | zero =>
    change s=.exit at h
    subst s
    exact feedExit _ _
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact ih m (readBit s (L 0)) (pop L) (by omega) h

theorem depositFold (x : Bool) (vs : List Bool) (s : Scan) :
    (deposition x vs).foldl readBit s =
      (BB6.F368.WideGate.pairDigits x vs).foldl BB6.F368.ThinGate.pairStep s := by
  induction vs generalizing x s with
  | nil => rfl
  | cons v vs ih =>
    simp only [deposition,BB6.F368.WideGate.pairDigits,List.foldl_append,ih]
    rfl

theorem bankNoAdj (bs : List Bool) :
    (BB6.F368.ThinGate.pairPre bs zeroSide) 0=false ∧
      ¬ Has11 (BB6.F368.ThinGate.pairPre bs zeroSide) := by
  induction bs with
  | nil => exact ⟨rfl,by rintro ⟨_,h,_⟩; contradiction⟩
  | cons b bs ih =>
    refine ⟨rfl,?_⟩
    intro H
    rcases pairBirth b _ H with h|⟨_,h⟩
    · exact ih.2 h
    · exact Bool.noConfusion (h.symm.trans ih.1)

theorem leadingBankNoAdj (bs : List Bool) :
    ¬ Has11 (push true (BB6.F368.ThinGate.pairPre bs zeroSide)) := by
  rintro ⟨i,a,b⟩
  cases i with
  | zero => exact Bool.noConfusion (b.symm.trans (bankNoAdj bs).1)
  | succ i => exact (bankNoAdj bs).2 ⟨i,a,b⟩

/-- At a leading seam above a pair bank, two excluded DFA outcomes
give a sufficient certified right-only guard. Pending 01 would halt;
exit would allow dropping out before the bank is exhausted. For
all remaining outcomes the exact fused episode exits and has no 11. -/
theorem guardedSeamErased (bs vs : List Bool) (R : Side) (n : Nat) (LL RR : Side)
    (h : RightSweep false (push true (BB6.F368.ThinGate.pairPre bs zeroSide)) R n LL RR)
    (bank : LL=pre (deposition false vs) (push true (BB6.F368.ThinGate.pairPre bs zeroSide)))
    (fr : Prefix101 R) (hr : BB6.F368.RightLanguage.Lang R)
    (noHit : (BB6.F368.WideGate.pairDigits false vs).foldl BB6.F368.ThinGate.pairStep (.start .qp) ≠ .zo)
    (noEarly : (BB6.F368.WideGate.pairDigits false vs).foldl BB6.F368.ThinGate.pairStep (.start .qp) ≠ .exit) :
    ∃ k c, zrun k (a false (push true (BB6.F368.ThinGate.pairPre bs zeroSide)) R)=some c ∧
      Leaves c ∧ ¬ Has11 c.l := by
  open BB6.F368.ThinGate BB6.F368.WideGate in
    have H : ¬ Accepts (.start .qp) LL := by
      rw [bank,depositsPairDigits,acceptPairPre,leadingSeam bs (pairSafeFold (pairDigits false vs) (.start .qp) trivial)]
      exact noHit
    rcases fusedExitSurvivor h (leadingPairFinite bs) fr hr with ⟨yes,_⟩|⟨k,c,z,e,s⟩
    · exact False.elim (H yes)
    · refine ⟨k,c,z,e,?_⟩
      intro A
      obtain ⟨w,T,_,cut,ending,ex⟩ := s
      have K := surviveBirthBeforeBankEnd false vs _ T c.l w
        (bank.symm.trans cut) ending (leadingBankNoAdj bs) A
      have F := exitMonotone w.length (deposition false vs).length (.start .qp) LL (by omega) ex
      rw [bank,show (deposition false vs).length=(deposition false vs).length+0 by omega,feedPrefix] at F
      change (deposition false vs).foldl readBit (.start .qp)=.exit at F
      exact noEarly ((depositFold _ _ _).symm.trans F)

#print axioms guardedSeamErased
#print axioms normalizedSurvivor
#print axioms outerBirth
end BB6.F368.LeftProvenance
