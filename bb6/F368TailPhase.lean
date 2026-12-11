import F368LeftProvenance

namespace BB6.F368.TailPhase
open BB6.F368.TwoSweep
open BB6.F368.ThinGate (Scan Mode pairStep PairSafe pairSafeFold pairPre P Q thin)
open BB6.F368.RightLanguage (p q blockBits blockData firstPAdaptor noPAdaptor)
open BB6.F368.WideGate (pairDigits constructedSeamSafe sweepConstruct)

def aw (n : Nat) : List Bool := List.flatten (List.replicate n [false,true])
def hDigits (ts : List Bool) : List Bool := (blockData ts).reverse.map (! ·)
def hTag (ts : List Bool) : Scan := (hDigits ts).foldl pairStep (.start .qp)

def safe (s : Scan) : Prop := s=.start .qp ∨ s=.zo ∨ s=.zero .p
def good (s : Scan) : Prop := s≠.zo ∧ s≠.exit
def group (s : Scan) : Scan := [true,false,true].foldl pairStep s
def finish (s : Scan) : Scan := [true,true].foldl pairStep s

def shift (n : Nat) (s : Scan) : Scan :=
  match n with
  | 0 => s
  | n+1 => group (shift n s)

def one (n : Nat) (s : Scan) : Scan :=
  match n with
  | 0 => s
  | n+1 => pairStep (one n s) true

theorem hTagAllowed (ts : List Bool) : PairSafe (hTag ts) :=
  pairSafeFold _ _ trivial

theorem shiftAllowed (n : Nat) {s : Scan} (h : PairSafe s) : PairSafe (shift n s) := by
  induction n with
  | zero => exact h
  | succ n ih => exact pairSafeFold [true,false,true] _ ih

theorem oneAllowed (n : Nat) {s : Scan} (h : PairSafe s) : PairSafe (one n s) := by
  induction n with
  | zero => exact h
  | succ n ih => exact BB6.F368.ThinGate.pairSafeTwo ih true

theorem groupSafe {s : Scan} (h : PairSafe s) : safe (group s) ↔ safe s := by
  cases s <;> (try (rename_i m; cases m)) <;>
    simp_all [safe,PairSafe,group,pairStep,BB6.F368.ThinGate.readBit,
      Mode.addQ,List.foldl]

theorem finishSafe {s : Scan} (h : PairSafe s) : good (finish s) ↔ safe s := by
  cases s <;> (try (rename_i m; cases m)) <;>
    simp_all [safe,good,PairSafe,finish,pairStep,BB6.F368.ThinGate.readBit,
      Mode.addQ,List.foldl]

/-- Every extra emitted QP block preserves the same erasure cut. -/
theorem erasureRow (n : Nat) {s : Scan} (h : PairSafe s) :
    good (finish (shift n s)) ↔ safe s := by
  induction n with
  | zero => exact finishSafe h
  | succ n ih =>
    exact (finishSafe (shiftAllowed (n+1) h)).trans
      ((groupSafe (shiftAllowed n h)).trans
        ((finishSafe (shiftAllowed n h)).symm.trans ih))

theorem hAppend (u v : List Bool) : hDigits (u++v)=hDigits v++hDigits u := by
  unfold hDigits blockData
  rw [List.flatMap_append,List.reverse_append,List.map_append]

theorem groupList (n : Nat) (s : Scan) : (hDigits (aw n)).foldl pairStep s=shift n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (hDigits ([false,true]++aw n)).foldl pairStep s=_
    rw [hAppend,List.foldl_append,ih]
    rfl

theorem pairDigitsLast (x : Bool) (vs : List Bool) (b : Bool) :
    pairDigits x (vs++[b]) = vs.reverse.map (! ·)++[!x] := by
  induction vs generalizing x with
  | nil => rfl
  | cons a vs ih =>
    simp [pairDigits,ih,List.reverse_cons,List.append_assoc]

theorem blockBank (b : Bool) (ts : List Bool) :
    pairDigits false (false::(blockData ts++[b]))=hDigits ts++[true,true] := by
  simp [pairDigits,pairDigitsLast,hDigits,List.append_assoc]

theorem groupBank (b : Bool) (n : Nat) (ts : List Bool) :
    (pairDigits false (false::(blockData (aw n++ts)++[b]))).foldl pairStep (.start .qp)
      = finish (shift n (hTag ts)) := by
  rw [blockBank,hAppend,List.foldl_append,List.foldl_append,groupList]
  rfl

theorem tokenSepErase (n : Nat) (ts bs : List Bool) (R : Side) (h : safe (hTag ts))
    (valid : BB6.F368.RightLanguage.Lang (P (pre (blockBits (aw n++ts)) (P R)))) :
    ∃ k c, zrun k (a false (push true (pairPre bs zeroSide))
      (P (pre (blockBits (aw n++ts)) (P R))))=some c ∧
       BB6.F368.ThinGate.Leaves c ∧ ¬ BB6.F368.LeftProvenance.Has11 c.l := by
  rw [firstPAdaptor] at valid ⊢
  let vs := false::(blockData (aw n++ts)++[true])
  let L := push true (pairPre bs zeroSide)
  let T := push true R
  obtain ⟨k,ks⟩ := sweepConstruct false vs L T
  have E := (erasureRow n (hTagAllowed ts)).mpr h
  have z : Prefix101 (pre (rightWords vs) (push false T)) := by
    unfold vs
    cases C : blockData (aw n++ts) with
    | nil => exact ⟨push true (push false T),rfl⟩
    | cons b cs => exact ⟨push b (pre (rightWords (cs++[true])) (push false T)),rfl⟩
  apply BB6.F368.LeftProvenance.guardedSeamErased bs vs _ k _ _ ks
    (BB6.F368.WideGate.depositsPairDigits _ _ _).symm z valid
  · rw [show vs=false::(blockData (aw n++ts)++[true]) by rfl,groupBank]
    exact E.1
  · rw [show vs=false::(blockData (aw n++ts)++[true]) by rfl,groupBank]
    exact E.2

theorem tokenEofErase (n : Nat) (ts bs : List Bool) (h : safe (hTag ts))
    (valid : BB6.F368.RightLanguage.Lang (P (pre (blockBits (aw n++ts)) zeroSide))) :
    ∃ k c, zrun k (a false (push true (pairPre bs zeroSide))
      (P (pre (blockBits (aw n++ts)) zeroSide)))=some c ∧
       BB6.F368.ThinGate.Leaves c ∧ ¬ BB6.F368.LeftProvenance.Has11 c.l := by
  rw [noPAdaptor] at valid ⊢
  let vs := false::(blockData (aw n++ts)++[false])
  let L := push true (pairPre bs zeroSide)
  have Z : push false zeroSide=zeroSide := by funext i; cases i <;> rfl
  obtain ⟨k,ks⟩ := sweepConstruct false vs L zeroSide
  rw [Z] at ks
  have E := (erasureRow n (hTagAllowed ts)).mpr h
  have z : Prefix101 (pre (rightWords vs) zeroSide) := by
    unfold vs
    cases C : blockData (aw n++ts) with
    | nil => exact ⟨zeroSide,by change pre [true,false,true] (push false zeroSide)=_; rw [Z]⟩
    | cons b cs => exact ⟨push b (pre (rightWords (cs++[false])) zeroSide),rfl⟩
  apply BB6.F368.LeftProvenance.guardedSeamErased bs vs _ k _ _ ks
    (BB6.F368.WideGate.depositsPairDigits _ _ _).symm z valid
  · rw [show vs=false::(blockData (aw n++ts)++[false]) by rfl,groupBank]
    exact E.1
  · rw [show vs=false::(blockData (aw n++ts)++[false]) by rfl,groupBank]
    exact E.2

def qpPower : Nat → Side → Side
  | 0,T => T
  | n+1,T => Q (P (qpPower n T))

theorem awBits (n : Nat) (ts : List Bool) (T : Side) :
    pre (blockBits (aw n++ts)) T = qpPower n (pre (blockBits ts) T) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Q (P (pre (blockBits (aw n++ts)) T))=_
    rw [ih]
    rfl

theorem alwaysBreakP (n : Nat) (bs : List Bool) (R : Side)
    (h : BB6.F368.RightLanguage.Lang (P (qpPower n (P R)))) :
    ∃ k c, zrun k (a false (push true (pairPre bs zeroSide)) (P (qpPower n (P R))))=some c ∧
      BB6.F368.ThinGate.Leaves c ∧ ¬ BB6.F368.LeftProvenance.Has11 c.l := by
  have H := awBits n [] (P R)
  change pre (blockBits (aw n++[])) (P R)=qpPower n (P R) at H
  rw [←H] at h ⊢
  exact tokenSepErase n [] bs R (Or.inl rfl) h

theorem alwaysBreakQQ (n : Nat) (bs : List Bool) (R : Side)
    (h : BB6.F368.RightLanguage.Lang (P (qpPower n (Q (Q R))))) :
    ∃ k c, zrun k (a false (push true (pairPre bs zeroSide)) (P (qpPower n (Q (Q R)))))=some c ∧
      BB6.F368.ThinGate.Leaves c ∧ ¬ BB6.F368.LeftProvenance.Has11 c.l := by
  have H := awBits n [false] (P (push true R))
  change pre (blockBits (aw n++[false])) (P (push true R))=qpPower n (Q (Q R)) at H
  rw [←H] at h ⊢
  exact tokenSepErase n [false] bs _ (Or.inr (Or.inl rfl)) h

theorem alwaysEof (n : Nat) (bs : List Bool)
    (h : BB6.F368.RightLanguage.Lang (P (qpPower n zeroSide))) :
    ∃ k c, zrun k (a false (push true (pairPre bs zeroSide)) (P (qpPower n zeroSide)))=some c ∧
      BB6.F368.ThinGate.Leaves c ∧ ¬ BB6.F368.LeftProvenance.Has11 c.l := by
  have H := awBits n [] zeroSide
  change pre (blockBits (aw n++[])) zeroSide=qpPower n zeroSide at H
  rw [←H] at h ⊢
  exact tokenEofErase n [] bs (Or.inl rfl) h

theorem oneCompose (n m : Nat) (s : Scan) : one (n+m) s=one m (one n s) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,one,one,ih]

theorem prependA (n : Nat) (ts : List Bool) :
    hTag (List.replicate n false++ts)=one n (hTag ts) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change hTag ([false]++(List.replicate n false++ts))=_
    unfold hTag at *
    rw [hAppend,List.foldl_append,ih]
    rfl

theorem alternatingAdd (n r : Nat) (L : Side) :
    alternating (n+r) L=alternating n (alternating r L) := by
  induction n with
  | zero => simp [alternating]
  | succ n ih => rw [Nat.succ_add,alternating,alternating,ih]

theorem AsBits (n : Nat) (ts : List Bool) (R : Side) :
    pre (blockBits (List.replicate n false++ts)) R=alternating n (pre (blockBits ts) R) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pre [false,true] (pre (blockBits (List.replicate n false++ts)) R)=_
    exact congrArg (pre [false,true]) ih

/-- Each removed leading left 01 is prepended to the inherited right
suffix. Applying one for the *remaining* leading left pairs therefore
conserves the compensated tag through the whole literal batch. -/
theorem compensatedBatch (n r : Nat) (ts : List Bool) (L R T : Side)
    (S : pre (blockBits ts) R=push false T) :
    zrun (12*n) (a true (alternating (n+r) L) (thin T)) =
       some (a true (alternating r L)
         (pre [true,false,true,true] (pre (blockBits (List.replicate n false++ts)) R))) ∧
    one (n+r) (hTag ts)=one r (hTag (List.replicate n false++ts)) := by
  constructor
  · rw [alternatingAdd,AsBits,S]
    exact alternatingReturns n (alternating r L) T
  · rw [prependA,oneCompose]

theorem thinPairPop (b : Bool) (L R : Side) :
    zrun 12 (a true (pre [false,b] L) (thin R)) =
       some (a b L (pre [true,false,true,true,false,true,false] R)) := by
  cases b <;> rfl

theorem qpShift (n : Nat) (R : Side) : qpPower n (Q (P R))=qpPower (n+1) R := by
  induction n with
  | zero => rfl
  | succ n ih => rw [qpPower,qpPower,ih]

theorem dropsQP (gs : List Bool) (R : Side) : drops gs R=qpPower gs.length R := by
  induction gs generalizing R with
  | nil => rfl
  | cons b gs ih =>
    change drops gs (Q (P R))=qpPower (gs.length+1) R
    rw [ih,qpShift]

def groupTime (b : Bool) (gs : List Bool) : Nat :=
  9 + ((if b then 5 else 7)+dropClock gs)

theorem thinZeroGroup (b : Bool) (gs : List Bool) (L R : Side) :
    zrun (groupTime b gs) (a false (pre [false,b] (bank gs L)) (thin R)) =
       some (d0 L (qpPower (gs.length+1) (push false R))) := by
  unfold groupTime
  rw [zrunAdd,BB6.F368.ThinGate.enter,Option.bind_some,zrunAdd]
  change ((zrun (if b then 5 else 7)
    (d0 (pre [true,false,b] (bank gs L)) (P (push false R)))).bind _)=_
  rw [left10,Option.bind_some,manyThreePairs,dropsQP]
  change some (d0 L (qpPower gs.length (Q (P (push false R))))) = _
  rw [qpShift]

/-- On this F/Q exit, the entire contribution from the thin episode
is a leading P and a positive number of QP pairs. The old delimiter
tail is preserved verbatim. -/
theorem thinGroupWide (b c : Bool) (gs : List Bool) (L R : Side) :
    zrun (groupTime b gs+3) (a false (pre [false,b] (bank gs (pre [false,false,c] L))) (thin R)) =
       some (a c L (P (qpPower (gs.length+1) (push false R)))) := by
  rw [zrunAdd,thinZeroGroup,Option.bind_some]
  exact left00 _ _ _

/-- An exceptional F/P restart after a further 010 packet prepends
A(QP)^(groups+1) to the delimiter suffix. -/
theorem thinGroupRestart (b c : Bool) (gs : List Bool) (L R : Side) :
    zrun (groupTime b gs+6)
      (a false (pre [false,b] (bank gs (pre [false,true,false,false,false,c] L))) (thin R)) =
       some (a c L (pre [true,false,true,true]
        (pre [false,true] (qpPower (gs.length+1) (push false R))))) := by
  rw [zrunAdd,thinZeroGroup,Option.bind_some]
  change zrun (3+3) (d0 (pre [false,true,false] (pre [false,false,c] L)) _)=_
  rw [zrunAdd,left010,Option.bind_some,left00]
  rfl

theorem restartTag (n : Nat) (ts : List Bool) :
    hTag ([false]++aw n++ts) = one 1 (shift n (hTag ts)) := by
  rw [List.append_assoc]
  have H := prependA 1 (aw n++ts)
  change hTag ([false]++(aw n++ts)) = _ at H
  rw [H]
  unfold hTag
  rw [hAppend,List.foldl_append,groupList]

theorem groupZo {s : Scan} (h : PairSafe s) : group s=.zo ↔ s=.zo := by
  cases s <;> (try (rename_i m; cases m)) <;>
    simp_all [PairSafe,group,pairStep,BB6.F368.ThinGate.readBit,Mode.addQ,List.foldl]

theorem shiftZo (n : Nat) {s : Scan} (h : PairSafe s) : shift n s=.zo ↔ s=.zo := by
  induction n with
  | zero => rfl
  | succ n ih => exact (groupZo (shiftAllowed n h)).trans ih

theorem oneSafeOnSafe {s : Scan} (h : safe s) : safe (one 1 s) ↔ s≠.zo := by
  rcases h with rfl|rfl|rfl <;> simp [safe,one,pairStep,BB6.F368.ThinGate.readBit]

/-- The good-tag condition alone is not inductive across the F/P
restart. Among good tags, exactly pending 01 becomes bad. -/
theorem restartBoundary (n : Nat) (ts : List Bool) (h : safe (hTag ts)) :
    safe (hTag ([false]++aw n++ts)) ↔ hTag ts ≠ .zo := by
  have E := (finishSafe (hTagAllowed ts)).mpr h
  have F := (finishSafe (shiftAllowed n (hTagAllowed ts))).mp ((erasureRow n (hTagAllowed ts)).mpr h)
  rw [restartTag,oneSafeOnSafe F]
  exact not_congr (shiftZo n (hTagAllowed ts))

/-- An exceptional restart that lands at A1 with another left pair
gets one immediate right-tail repair, even if that next pair puts
the head back at 0. No condition on the unread tails is used. -/
theorem thinRestartRepair (b d : Bool) (gs : List Bool) (L R : Side) :
    zrun ((groupTime b gs+6)+12)
      (a false
        (pre [false,b] (bank gs (pre [false,true,false,false,false,true,false,d] L))) (thin R)) =
       some (a d L (pre [true,false,true,true,false,true,false,true]
          (qpPower (gs.length+1) (push false R)))) := by
  change (zrun ((groupTime b gs+6)+12)
    (a false (pre [false,b] (bank gs
      (pre [false,true,false,false,false,true] (pre [false,d] L)))) (thin R)))=_
  rw [zrunAdd,thinGroupRestart,Option.bind_some]
  change zrun 12 (a true (pre [false,d] L)
    (thin (push true (qpPower (gs.length+1) (push false R)))))=_
  rw [thinPairPop]
  rfl

theorem repairedTag (n : Nat) (ts : List Bool) (h : hTag ts=.zo) :
    hTag (List.replicate 2 false++(aw n++ts))=.start .qp := by
  rw [prependA]
  unfold hTag
  rw [hAppend,List.foldl_append,groupList]
  change one 2 (shift n (hTag ts))=.start .qp
  rw [(shiftZo n (hTagAllowed ts)).mpr h]
  rfl

#print axioms thinRestartRepair
#print axioms repairedTag
def separatedDigits (w : List Bool) : Prop :=
  (∀ a b, w≠a++[false,false]++b) ∧
  (∀ a b, w≠a++[false,true,false]++b)

theorem repairDigits (a z : List Bool) (c d : Bool)
    (h : separatedDigits (a++[true,false,c,d]++z)) : c=true ∧ d=true := by
  cases c with
  | false =>
    exact False.elim (h.1 (a++[true]) (d::z) (by simp [List.append_assoc]))
  | true =>
    cases d with
    | false =>
      exact False.elim (h.2 (a++[true]) z (by simp [List.append_assoc]))
    | true => exact ⟨rfl,rfl⟩

/-- If the exceptional restart and its next pair are still inside a
bank with separated zero digits, its two control digits must both
be one. The one-pair repair is then forced, rather than assumed. -/
theorem separatedRestartRepair (b c d : Bool) (gs : List Bool) (L R : Side)
    (gap : separatedDigits [true,false,c,d]) :
    zrun ((groupTime b gs+6)+12)
      (a false
        (pre [false,b] (bank gs (pre [false,true,false,false,false,c,false,d] L))) (thin R)) =
       some (a true L (pre [true,false,true,true,false,true,false,true]
          (qpPower (gs.length+1) (push false R)))) := by
  obtain ⟨rfl,rfl⟩ := repairDigits [] [] c d gap
  exact thinRestartRepair b true gs L R

#print axioms separatedRestartRepair
def tailBlind : Zip := a true (pre [false,false,false,false,false,false,false,true] zeroSide) (pre [true,false,true,true,false,true] zeroSide)

theorem tailBlindSurvives : ∃ c, zrun 60 tailBlind=some c ∧ c.q=.a ∧
    c.l 4=true ∧ c.l 5=true := by
  exact ⟨_,rfl,rfl,rfl,rfl⟩

#print axioms tailBlindSurvives
def thinHalt : Zip := a false (pre [false,false,false,false,false,true] zeroSide) (pre [true,false,true,true,false,true,false,true,true,false,true] zeroSide)

theorem thinHaltD1 : ∃ c, zrun 88 thinHalt=some c ∧ c.q=.d ∧ c.bit=true := by
  exact ⟨_,rfl,rfl,rfl⟩

#print axioms thinHaltD1
def exceptional : Zip := a false (pre [false,false,false,true,false,false,false,true] zeroSide) (pre [true,false,true,true,false,true] zeroSide)

theorem oneQPperiod (n : Nat) :
    one (n+3) (.start .qp) = one n (.start .qp) := by
  rw [Nat.add_comm n 3,oneCompose]
  rfl

theorem suffixAphase (n : Nat) : safe (hTag (List.replicate n false)) ↔ n%3≠2 := by
  have E := prependA n []
  simp only [List.append_nil] at E
  rw [E]
  change safe (one n (.start .qp)) ↔ _
  clear E
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases H : n<3
    · have C : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases C with rfl|rfl|rfl
      all_goals simp [safe,one,pairStep,BB6.F368.ThinGate.readBit]
    · have K : n=(n-3)+3 := by omega
      conv in one n _ => rw [K,oneQPperiod]
      have I := ih (n-3) (by omega)
      rw [I]
      omega

#print axioms suffixAphase
private theorem zPush : push false zeroSide=zeroSide := by
  funext i; cases i <;> rfl

/-- Two observed ways to leave head-0 thin mode safely even with a
bad inherited tag. They return an empty left side, not a seam. -/
theorem thinEmptyWide (R : Side) :
    zrun 19 (a false zeroSide (thin R)) =
       some (a false zeroSide (P (qpPower 1 (push false R)))) := by
  have H := thinGroupWide false false [] zeroSide R
  change zrun 19 (a false (pre [false,false,false,false,false] zeroSide) (thin R))=_ at H
  have Z : pre [false,false,false,false,false] zeroSide=zeroSide := by
    change push false (push false (push false (push false (push false zeroSide))))=_
    simp only [zPush]
  rwa [Z] at H

theorem thinThreePairsWide (R : Side) :
    zrun 27 (a false (alternating 3 zeroSide) (thin R)) =
       some (a false zeroSide (P (qpPower 2 (push false R)))) := by
  have H := thinGroupWide true false [false] zeroSide R
  have Z : pre [false,false,false,false,false] zeroSide=zeroSide := by
    change push false (push false (push false (push false (push false zeroSide))))=_
    simp only [zPush]
  change zrun 27 (a false
    (pre [false,true,false,true,false,true] (pre [false,false,false,false,false] zeroSide)) (thin R))=_ at H
  rwa [Z] at H

#print axioms thinEmptyWide
#print axioms thinThreePairsWide
#print axioms compensatedBatch
#print axioms thinGroupWide
#print axioms thinGroupRestart
#print axioms restartBoundary
#print axioms alwaysBreakP
#print axioms alwaysBreakQQ
#print axioms alwaysEof
#print axioms erasureRow
#print axioms tokenSepErase
end BB6.F368.TailPhase
