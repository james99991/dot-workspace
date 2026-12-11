import F368RightEnd

namespace BB6.F368.RightLanguage
set_option maxRecDepth 4096
open BB6.F368.TwoSweep
open BB6.F368.ThinGate (P Q)

inductive S where | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8
  deriving DecidableEq

def step : S → Bool → S
  | .s0,false => .s1 | .s0,true => .s2
  | .s1,_ => .s1
  | .s2,false => .s3 | .s2,true => .s1
  | .s3,false => .s1 | .s3,true => .s4
  | .s4,false => .s3 | .s4,true => .s5
  | .s5,false => .s3 | .s5,true => .s6
  | .s6,false => .s7 | .s6,true => .s1
  | .s7,false => .s1 | .s7,true => .s8
  | .s8,false => .s3 | .s8,true => .s6

def run (q : S) (w : List Bool) : S := w.foldl step q
def Good (q : S) : Prop := q=.s4 ∨ q=.s8
def Even (q : S) : Prop := q=.s0 ∨ q=.s1 ∨ q=.s3 ∨ q=.s5 ∨ q=.s6 ∨ q=.s7

def Lang (R : Side) : Prop := ∃ w, R=pre w zeroSide ∧ Good (run .s0 w)
def Base (R : Side) : Prop :=
  R=zeroSide ∨ ∃ w, R=pre (false::w) zeroSide ∧ Good (run .s3 w)

inductive Sub : S → S → Prop
  | refl (s) : Sub s s
  | sink (s) : Sub .s1 s
  | s7s3 : Sub .s7 .s3
  | s8s4 : Sub .s8 .s4
  | s6s5 : Sub .s6 .s5

theorem subStep {x y : S} (h : Sub x y) (b : Bool) : Sub (step x b) (step y b) := by
  cases h with
  | refl => exact .refl _
  | sink => cases b <;> exact .sink _
  | s7s3 => cases b; exact .refl _; exact .s8s4
  | s8s4 => cases b; exact .refl _; exact .s6s5
  | s6s5 => cases b; exact .s7s3; exact .sink _

theorem subGood {x y : S} (h : Sub x y) (p : Good x) : Good y := by
  cases h <;> simp_all [Good]

theorem subRun {x y : S} (h : Sub x y) (w : List Bool) : Sub (run x w) (run y w) := by
  induction w generalizing x y with
  | nil => exact h
  | cons b w ih => exact ih (subStep h b)

theorem pairEven (q : S) (h : Even q) (b : Bool) : Even (run q [true,b]) := by
  cases q <;> cases b <;> simp_all [Even,run,step,List.foldl]

theorem sinkNo (w : List Bool) : ¬ Good (run .s1 w) := by
  induction w with
  | nil => simp [Good,run]
  | cons b w ih => cases b <;> exact ih

theorem cutBase (q : S) (h : Even q) (w : List Bool)
    (e : Good (run q (false::w))) : Good (run .s3 w) := by
  cases q <;> simp_all [Even,run,step,List.foldl]
  all_goals first
    | exact False.elim (sinkNo w e)
    | exact subGood (subRun .s7s3 w) e

private theorem rightBaseAux {x L R n LL RR} (h : RightSweep x L R n LL RR)
    (q : S) (hq : Even q) (w : List Bool) (hw : R=pre w zeroSide)
    (a : Good (run q w)) : Base RR := by
  induction h generalizing q w with
  | stop x L S =>
    cases w with
    | nil => exact Or.inl hw
    | cons b w =>
      have B : b=false := (congrFun hw 0).symm
      subst b
      exact Or.inr ⟨w,hw,cutBase _ hq _ a⟩
  | @eat x v L R n LL RR h ih =>
    cases w with
    | nil =>
      have E := congrFun hw 0
      contradiction
    | cons b w =>
      have B : b=true := (congrFun hw 0).symm
      subst b
      cases w with
      | nil =>
        have hv : v=false := congrFun hw 1
        subst v
        have E : R=zeroSide := congrArg tail2 hw
        -- The final explicit right 1 had an implicit zero payload.
        cases h with
        | stop x L S => exact Or.inl E
        | eat h =>
          have Z := congrFun E 0
          contradiction
      | cons b w =>
        have B : b=v := (congrFun hw 1).symm
        subst b
        exact ih (run q [true,v]) (pairEven _ hq v) w (congrArg tail2 hw) a

theorem rightBase {x L R n LL RR} (h : RightSweep x L R n LL RR)
    (a : Lang R) : Base RR := by
  obtain ⟨w,hw,ha⟩ := a
  exact rightBaseAux h .s0 (Or.inl rfl) w hw ha

def p : List Bool := [true,false,true]
def q : List Bool := [false,true,true]
def packet (b : Bool) := if b then p else q
def words (bs : List Bool) : List Bool := bs.flatMap packet

def Loop (s : S) : Prop := s=.s4 ∨ s=.s5 ∨ s=.s8

theorem loopPacket (s : S) (hs : Loop s) (b : Bool) : Loop (run s (packet b)) := by
  cases s <;> cases b <;> simp_all [Loop,run,step,packet,p,q,List.foldl]

theorem loopWords (s : S) (hs : Loop s) (bs : List Bool) : Loop (run s (words bs)) := by
  induction bs generalizing s with
  | nil => exact hs
  | cons b bs ih =>
    change Loop (run s (packet b ++ words bs))
    unfold run
    rw [List.foldl_append]
    exact ih _ (loopPacket _ hs _)

theorem loopFinish (s : S) (hs : Loop s) : Good (run s p) := by
  cases s <;> simp_all [Loop,Good,run,p,step,List.foldl]

theorem goodConcat (w : List Bool) (hw : Good (run .s0 w)) {R : Side} (h : Base R) :
    Lang (pre w R) := by
  rcases h with rfl|⟨u,rfl,hu⟩
  · exact ⟨w,rfl,hw⟩
  · refine ⟨w++false::u,(preAppend w (false::u) zeroSide).symm,?_⟩
    unfold run
    rw [List.foldl_append]
    rcases hw with hw|hw <;> rw [show List.foldl step .s0 w=_ from hw] <;> exact hu

theorem finishPack (header : List Bool) (hs : Loop (run .s0 header)) (bs : List Bool)
    {R : Side} (h : Base R) : Lang (pre header (pre (words bs++p) R)) := by
  rw [← preAppend]
  apply goodConcat _ _ h
  unfold run
  rw [List.foldl_append,List.foldl_append]
  exact loopFinish _ (loopWords _ hs _)

def Stack (R : Side) : Prop :=
  ∃ S bs, Base S ∧ R=pre (words bs++p) S

theorem pushStack (b : Bool) {R : Side} (h : Stack R) : Stack (pre (packet b) R) := by
  obtain ⟨S,bs,h,rfl⟩ := h
  refine ⟨S,b::bs,h,?_⟩
  change pre (packet b) (pre (words bs++p) S)=pre ((packet b++words bs)++p) S
  rw [List.append_assoc]
  exact (preAppend (packet b) (words bs++p) S).symm

theorem bootStack {R : Side} (h : Base R) : Stack (P R) :=
  ⟨R,[],h,rfl⟩

theorem leftDfa {L R n c} (h : LeftSweep L R n c)
    (e : (L 0=false ∧ Base R) ∨ Stack R) :
    (c.q=.d ∧ c.bit=true) ∨
    (∃ j x L' R', zrun j c=some (a x L' (P R')) ∧ Lang (P R')) := by
  induction h with
  | hit => exact Or.inl ⟨rfl,rfl⟩
  | returnF b L R =>
    refine Or.inr ⟨0,b,L,R,rfl,?_⟩
    rcases e with ⟨_,h⟩|⟨S,bs,h,rfl⟩
    · exact goodConcat p (Or.inl rfl) h
    · exact finishPack p (Or.inl rfl) bs h
  | returnB L R =>
    rcases e with ⟨h,_⟩|⟨S,bs,h,rfl⟩
    · contradiction
    · cases bs with
      | nil =>
        exact Or.inr ⟨7,false,L,pre [false,true] S,bConnector _ _,
          goodConcat [true,false,true,false,true] (Or.inl rfl) h⟩
      | cons b bs =>
        cases b
        · exact Or.inr ⟨0,true,push false L,push true (pre (words bs++p) S),rfl,
            finishPack [true,false,true,true] (Or.inr (Or.inl rfl)) bs h⟩
        · exact Or.inr ⟨7,false,L,pre [false,true] (pre (words bs++p) S),bConnector _ _,
            finishPack [true,false,true,false,true] (Or.inl rfl) bs h⟩
  | consume010 _ ih => exact ih <| Or.inr (e.elim (fun h => bootStack h.2) (pushStack true))
  | consume10 b _ ih =>
    rcases e with ⟨h,_⟩|h
    · contradiction
    · exact ih (Or.inr (pushStack false h))

theorem outerDfaTotal (x : Bool) (L R : Side) (fl : FiniteSide L)
    (fr : FiniteSide R) (pr : Prefix101 R) (hr : Lang R) :
    (∃ k c, 0<k ∧ zrun k (a x L R)=some c ∧ c.q=.d ∧ c.bit=true) ∨
    (∃ k y L' R', 0<k ∧ zrun k (a x L R)=some (a y L' (P R')) ∧
      Lang (P R') ∧ FiniteSide L' ∧ FiniteSide (P R')) := by
  obtain ⟨j,fj⟩ := fr
  obtain ⟨n,U,V,hs⟩ := BB6.F368.WideGate.finiteRightSweep j x L R fj
  have B : R 0=true := by obtain ⟨T,rfl⟩ := pr; rfl
  obtain ⟨⟨m,hm⟩,h0,hn⟩ := rightSweepProperties hs fl (Or.inr B)
  obtain ⟨k,c,hl⟩ := BB6.F368.RightEnd.leftFiniteBound m U V hm
  have H := rightSweepSound hs
  have K := leftSweepSound hl
  rcases leftDfa hl (Or.inl ⟨h0,rightBase hs hr⟩) with ⟨hq,hb⟩|⟨t,y,L',R',J,hr'⟩
  · exact Or.inl ⟨n+k,c,by omega,by rw [zrunAdd,H,Option.bind_some]; exact K,hq,hb⟩
  · have Z : zrun (n+k+t) (a x L R)=some (a y L' (P R')) := by
      rw [zrunAdd,zrunAdd,H,Option.bind_some,K,Option.bind_some]
      exact J
    exact Or.inr ⟨n+k+t,y,L',R',by omega,Z,hr',finiteRuns fl ⟨j,fj⟩ Z⟩

theorem blankRightDfa :
    zrun 7 (readRaw BB6.F368.RawFour.blank)=some (a false zeroSide (P zeroSide)) ∧ Lang (P zeroSide) :=
  ⟨blankSeven,⟨p,rfl,Or.inl rfl⟩⟩

theorem rightWordsAppend (u v : List Bool) :
    rightWords (u++v)=rightWords u++rightWords v := by
  induction u with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append,rightWords,ih]

theorem evenWords (q : S) (h : Even q) (w : List Bool) : Even (run q (rightWords w)) := by
  induction w generalizing q with
  | nil => exact h
  | cons b w ih => exact ih _ (pairEven q h b)

theorem gapBlock (q : S) (h : Even q) (oneGap : Bool) :
    run q (if oneGap then [true,true,true,false,true,true,true]
      else [true,true,true,true,true]) = .s1 := by
  cases q <;> cases oneGap <;> simp_all [Even,run,step,List.foldl]

/-- At every right pair boundary, two data ones with zero or one data
zero between them fall into the rejecting sink once the next pair
starter is read. That starter is required only for data bits that
actually contribute deposited digits. -/
theorem noCrowdedData (u w : List Bool) (oneGap : Bool) :
    ¬ Good (run .s0 (rightWords u ++
      (if oneGap then [true,true,true,false,true,true,true]
       else [true,true,true,true,true]) ++ w)) := by
  have E := evenWords .s0 (Or.inl rfl) u
  unfold run
  rw [List.foldl_append,List.foldl_append,
    show List.foldl step (List.foldl step .s0 (rightWords u))
      (if oneGap then [true,true,true,false,true,true,true] else [true,true,true,true,true]) = .s1
      from gapBlock _ E oneGap]
  exact sinkNo w

#print axioms noCrowdedData
theorem badTailWord (q : S) (h : Even q) (b : Bool) (R : Side) (w : List Bool)
    (e : pre [true,true,true,b,false] R = pre w zeroSide) :
    ¬ Good (run q w) := by
  cases w with
  | nil =>
    have H := congrFun e 0
    contradiction
  | cons a w =>
    have A : a=true := (congrFun e 0).symm
    subst a
    cases w with
    | nil =>
      have H := congrFun e 1
      contradiction
    | cons a w =>
      have A : a=true := (congrFun e 1).symm
      subst a
      cases w with
      | nil =>
        have H := congrFun e 2
        contradiction
      | cons a w =>
        have A : a=true := (congrFun e 2).symm
        subst a
        cases w with
        | nil =>
          cases q <;> simp_all [Even,Good,run,step,List.foldl]
        | cons a w =>
          have A : a=b := (congrFun e 3).symm
          subst a
          cases w with
          | nil =>
            cases q <;> cases b <;> simp_all [Even,Good,run,step,List.foldl]
          | cons a w =>
            have A : a=false := (congrFun e 4).symm
            subst a
            have Z : run q [true,true,true,b,false]=.s1 := by
              cases q <;> cases b <;> simp_all [Even,run,step,List.foldl]
            change ¬ Good (run (run q [true,true,true,b,false]) w)
            rw [Z]
            exact sinkNo w

theorem preIndex (w : List Bool) (L : Side) (i : Nat) :
    pre w L (w.length+i)=L i := by
  induction w with
  | nil => simp [pre]
  | cons a w ih =>
    change push a (pre w L) (w.length+1+i)=_
    rw [show w.length+1+i=(w.length+i)+1 by omega]
    exact ih

theorem badTailAfterPairs (q : S) (h : Even q) (vs : List Bool)
    (b : Bool) (R : Side) (w : List Bool)
    (e : pre (rightWords vs) (pre [true,true,true,b,false] R)=pre w zeroSide) :
    ¬ Good (run q w) := by
  induction vs generalizing q w with
  | nil => exact badTailWord q h b R w e
  | cons v vs ih =>
    cases w with
    | nil =>
      have H := congrFun e 0
      contradiction
    | cons a w =>
      have A : a=true := (congrFun e 0).symm
      subst a
      cases w with
      | nil =>
        have E := congrArg tail2 e
        have F : pre (rightWords vs) (pre [true,true,true,b,false] R) = zeroSide := E
        have H := congrFun F ((rightWords vs).length+0)
        rw [preIndex] at H
        contradiction
      | cons a w =>
        have A : a=v := (congrFun e 1).symm
        subst a
        exact ih (run q [true,v]) (pairEven q h v) w (congrArg tail2 e)

/-- If a valid right word has at least two swept pairs, its penultimate
data bit is 0. This even handles either implicit-zero EOF case. -/
theorem penultimateZero (vs : List Bool) (a b : Bool) (T : Side)
    (h : Lang (pre (rightWords (vs++[a,b])) (push false T))) : a=false := by
  cases a with
  | false => rfl
  | true =>
    obtain ⟨w,e,hw⟩ := h
    rw [rightWordsAppend,preAppend] at e
    exact False.elim (badTailAfterPairs .s0 (Or.inl rfl) vs b T w e hw)

#print axioms penultimateZero
theorem depositionLast (x : Bool) (vs : List Bool) (b c : Bool) :
    deposition x (vs++[b,c]) =
      [false,!b] ++ deposition x (vs++[b]) := by
  induction vs generalizing x with
  | nil => rfl
  | cons u vs ih =>
    simp only [List.cons_append,deposition,ih,List.append_assoc]

theorem depositionOneLast (x : Bool) (vs : List Bool) (b : Bool) :
    ∃ B, deposition x (vs++[b]) = false::B := by
  induction vs generalizing x with
  | nil => exact ⟨_,rfl⟩
  | cons u vs ih =>
    obtain ⟨B,h⟩ := ih u
    exact ⟨B++[false,!x],by
      simp only [List.cons_append,deposition,h]⟩

/-- Useful direct form of the right invariant at the interface with
the next phase: the first left packet is always 010. -/
theorem firstDepositOne {x L R n LL RR} (h : RightSweep x L R n LL RR)
    (a : Lang R) (pr : Prefix101 R) : ∃ T, LL=pre [false,true,false] T := by
  obtain ⟨vs,T,e,g,_⟩ := rightSweepBankSpec h
  obtain ⟨Z,hz⟩ := pr
  cases V : vs.reverse with
  | nil =>
    have H := congrArg List.reverse V
    simp at H
    rw [H] at e
    have B := congrFun (e.symm.trans hz) 0
    contradiction
  | cons b us =>
    cases us with
    | nil =>
      have H := congrArg List.reverse V
      simp at H
      rw [H] at e
      have B := congrFun (e.symm.trans hz) 2
      contradiction
    | cons c us =>
      have H := congrArg List.reverse V
      simp [List.reverse_cons,List.append_assoc] at H
      rw [H] at e g
      have C : c=false := penultimateZero us.reverse c b T (e ▸ a)
      subst c
      have E := depositionLast x us.reverse false b
      obtain ⟨B,D⟩ := depositionOneLast x us.reverse false
      rw [E,D] at g
      exact ⟨pre B L,g⟩

theorem firstPacketP {x L R n LL RR} (h : RightSweep x L R n LL RR)
    (a : Lang R) (pr : Prefix101 R) :
    ∃ T, zrun (n+3) (BB6.F368.TwoSweep.a x L R)=some (d0 T (P RR)) := by
  obtain ⟨T,e⟩ := firstDepositOne h a pr
  exact ⟨T,by rw [zrunAdd,rightSweepSound h,Option.bind_some,e]; exact left010 _ _⟩

#print axioms firstPacketP
#print axioms firstDepositOne
def preparedDfaStop : Zip :=
  a false (push true zeroSide)
    (pre [true,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true] zeroSide)

theorem preparedDfaStopLiteral : ∃ c,
    zrun 69 preparedDfaStop=some c ∧ c.q=.d ∧ c.bit=true := by
  exact ⟨_,rfl,rfl,rfl⟩

/-- Right words are 101 followed by 01, 101 or 1101 tokens.
The bit flag records a 1101 that has not yet been separated by 01. -/
inductive Tokens : Bool → List Bool → Prop
  | nil (b) : Tokens b []
  | a {b w} : Tokens false w → Tokens b ([false,true]++w)
  | p {b w} : Tokens b w → Tokens b ([true,false,true]++w)
  | w {w} : Tokens true w → Tokens false ([true,true,false,true]++w)

def tokenState (b : Bool) : S := if b then .s8 else .s4

theorem tokensSound {b w} (h : Tokens b w) : Good (run (tokenState b) w) := by
  induction h with
  | nil b => cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
  | @a b w _ ih => cases b <;> exact ih
  | @p b w _ ih => cases b <;> exact ih
  | w _ ih => exact ih

theorem tokensComplete (b : Bool) (w : List Bool) (h : Good (run (tokenState b) w)) :
    Tokens b w := by
  cases w with
  | nil => exact .nil _
  | cons c w =>
    cases c with
    | false =>
      cases w with
      | nil => cases b <;> simp [Good,run,tokenState,step] at h
      | cons c w =>
        cases c with
        | false =>
          cases b <;> exact False.elim (sinkNo w h)
        | true =>
          exact .a (tokensComplete false w (by cases b <;> exact h))
    | true =>
      cases w with
      | nil => cases b <;> simp [Good,run,tokenState,step] at h
      | cons c w =>
        cases c with
        | false =>
          cases w with
          | nil => cases b <;> simp [Good,run,tokenState,step] at h
          | cons c w =>
            cases c with
            | false => cases b <;> exact False.elim (sinkNo w h)
            | true => exact .p (tokensComplete b w (by cases b <;> exact h))
        | true =>
          cases b with
          | true => exact False.elim (sinkNo w h)
          | false =>
            cases w with
            | nil => simp [Good,run,tokenState,step] at h
            | cons c w =>
              cases c with
              | true => exact False.elim (sinkNo w h)
              | false =>
                cases w with
                | nil => simp [Good,run,tokenState,step] at h
                | cons c w =>
                  cases c with
                  | false => exact False.elim (sinkNo w h)
                  | true => exact .w (tokensComplete true w h)
termination_by w.length

theorem acceptedTokenWord (w : List Bool) : Good (run .s0 w) ↔
    ∃ tail, w=p++tail ∧ Tokens false tail := by
  constructor
  · intro h
    cases w with
    | nil => simp [Good,run] at h
    | cons b w =>
      cases b with
      | false => exact False.elim (sinkNo w h)
      | true =>
        cases w with
        | nil => simp [Good,run,step] at h
        | cons b w =>
          cases b with
          | true => exact False.elim (sinkNo w h)
          | false =>
            cases w with
            | nil => simp [Good,run,step] at h
            | cons b w =>
              cases b with
              | false => exact False.elim (sinkNo w h)
              | true => exact ⟨w,rfl,tokensComplete false w h⟩
  · rintro ⟨t,rfl,H⟩
    exact tokensSound H

def evenToken (b : Bool) : List Bool :=
  if b then [true,true,false,true] else [false,true]

def evenData (b : Bool) : List Bool :=
  if b then [true,false] else [false]

def blockBits (ts : List Bool) := ts.flatMap evenToken
def blockData (ts : List Bool) := ts.flatMap evenData

theorem pendingStarter (ts : List Bool) :
    true::blockBits ts = rightWords (blockData ts) ++ [true] := by
  induction ts with
  | nil => rfl
  | cons b ts ih =>
    cases b
    · change true::false::true::blockBits ts = true::false::(rightWords (blockData ts)++[true])
      rw [ih]
    · change true::true::true::false::true::blockBits ts =
        true::true::true::false::(rightWords (blockData ts)++[true])
      rw [ih]

/-- At the first separator P, the right scan leaves precisely its 01
and the entire farther suffix. All preceding 01 and 1101 tokens are
decoded in place as data 0 and 10. -/
theorem firstPAdaptor (ts : List Bool) (R : Side) :
    P (pre (blockBits ts) (P R)) =
       pre (rightWords (false::(blockData ts++[true]))) (pre [false,true] R) := by
  have E : p ++ blockBits ts ++ p =
      rightWords (false::(blockData ts++[true])) ++ [false,true] := by
    change true::false::((true::blockBits ts)++p) =
      true::false::(rightWords (blockData ts++[true])++[false,true])
    rw [pendingStarter,rightWordsAppend,List.append_assoc,List.append_assoc]
    rfl
  change pre p (pre (blockBits ts) (pre p R)) = _
  rw [←preAppend,←preAppend,E,preAppend]

/-- If there is no separator, the final pending starter pairs with
a virtual zero payload, followed by a virtual zero delimiter. -/
theorem noPAdaptor (ts : List Bool) :
    P (pre (blockBits ts) zeroSide) =
       pre (rightWords (false::(blockData ts++[false]))) zeroSide := by
  have E : p ++ blockBits ts ++ [false] =
      rightWords (false::(blockData ts++[false])) := by
    change true::false::((true::blockBits ts)++[false]) =
      true::false::rightWords (blockData ts++[false])
    rw [pendingStarter,rightWordsAppend,List.append_assoc]
    rfl
  have Z : pre [false] zeroSide=zeroSide := by funext i; cases i <;> rfl
  change pre p (pre (blockBits ts) zeroSide)=_
  rw [←E,preAppend (p++blockBits ts) [false] zeroSide,Z,preAppend p (blockBits ts) zeroSide]

#print axioms firstPAdaptor
#print axioms noPAdaptor
#print axioms acceptedTokenWord
theorem preparedDfaStopMember : Lang preparedDfaStop.r := by
  refine ⟨_,rfl,?_⟩
  first | exact Or.inl rfl | exact Or.inr rfl

def preparedLongSeam : Zip := a false (pre [true,false,true,false,true] zeroSide) (pre [true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true] zeroSide)

theorem preparedLongSeamD1 : ∃ c,
    zrun 171 preparedLongSeam=some c ∧ c.q=.d ∧ c.bit=true := by
  exact ⟨_,rfl,rfl,rfl⟩

#print axioms preparedLongSeamD1
def preparedEmptyStronger : Zip := a false zeroSide (pre [true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true] zeroSide)

theorem preparedEmptyStrongerD1 : ∃ c,
    zrun 115 preparedEmptyStronger=some c ∧ c.q=.d ∧ c.bit=true := by
  exact ⟨_,rfl,rfl,rfl⟩

#print axioms preparedEmptyStrongerD1
#print axioms outerDfaTotal
#print axioms blankRightDfa
#print axioms preparedDfaStopLiteral
end BB6.F368.RightLanguage
