import F368FlatLower
import F368FirstExit

namespace BB6.F368.ShortestRich
open BB6.F368.TwoSweep
open BB6.F368.ThinGate
open BB6.F368.FusedBoundary
open BB6.F368.FusedFlatRank
open BB6.F368.FirstExit (FirstCut cutPrefix cutVirtual)
open BB6.F368.RightLanguage (Base Stack words p packet Lang Good run step firstDepositOne rightBase)
open BB6.F368.LeftProvenance (preIndex Has11)
open BB6.F368.WideGate (finitePre finiteRightSweep finiteSuffix)

def shortR : Side := P (Q (P zeroSide))

def SmallSpec (m : Mode) (L R : Side) (c : Zip) : Prop :=
  c.bit=false → c.r=shortR → R=zeroSide ∧
  ((m=.qp ∧ L=pre [false,false,false] c.l) ∨
    (m=.p ∧ ∃ b, L=pre [true,false,b,false,false,false] c.l))

private theorem frameNoLeading11 {R : Side} (h : TailOK R) :
    ¬ (R 0=true ∧ R 1=true) := by
  rcases h with (rfl | ⟨_,rfl,_⟩) | ⟨S,bs,_,rfl⟩
  · intro j; cases j.1
  · intro j; cases j.1
  · cases bs with
    | nil => intro j; cases j.2
    | cons b bs =>
      cases b
      · intro j; cases j.1
      · intro j; cases j.2

private theorem modeNonzero (m : Mode) (R : Side) : m.right R ≠ zeroSide := by
  cases m with
  | p => intro h; have F := congrFun h 0; cases F
  | qp => intro h; have F := congrFun h 1; cases F
  | qq => intro h; have F := congrFun h 1; cases F

private theorem shortTail {R : Side} (h : P (Q (P R))=shortR) : R=zeroSide := by
  funext i
  have E := congrFun h (9+i)
  change pre [true,false,true,false,true,true,true,false,true] R (9+i)=
    pre [true,false,true,false,true,true,true,false,true] zeroSide (9+i) at E
  simpa only [show (9+i)=([true,false,true,false,true,true,true,false,true] : List Bool).length+i from rfl,preIndex] using E

private theorem prefixAdj (w : List Bool) {R : Side} (h : Has11 R) :
    Has11 (pre w R) := by
  obtain ⟨i,h1,h2⟩ := h
  exact ⟨w.length+i,by rwa [preIndex],by
    rw [show w.length+i+1=w.length+(i+1) by omega,preIndex]; exact h2⟩

private theorem rightModeBad (m : Mode) (R : Side) : BadTail (m.right R) := by
  cases m with
  | p => exact Or.inl rfl
  | qp => exact Or.inr ⟨1,rfl,rfl⟩
  | qq => exact Or.inr ⟨1,rfl,rfl⟩

private theorem noAdjTail01 {R : Side} (h : ¬ BadTail (pre [false,true] R)) :
    ¬ BadTail R := by
  intro b
  apply h
  apply Or.inr
  rcases b with b|b
  · exact ⟨1,rfl,b⟩
  · exact prefixAdj [false,true] b

/-- At the shortest rich output with head zero, the scanner has
done only its final F on QP, optionally preceded by the one Q
packet that makes QP. Every other operation leaves some incompatible
right tag or puts a 1 into the now-empty stored tail. -/
theorem thinExitShortest {m : Mode} {L R : Side} (h : ThinLeave m L)
    (fr : Frame m R) :
    ∃ n c, 0<n ∧ zrun n (d0 L (m.right R))=some c ∧
      ExitShape c ∧ Lang c.r ∧ SmallSpec m L R c ∧ Escort m L R c ∧ FirstCut (.start m) L c.l := by
  induction h generalizing R with
  | fQP b L =>
    refine ⟨3,_,by decide,fOnQ b L (P R),.fQP b L R,
      tailLanguage [true,false,true,false,true,true,true,false,true] (Or.inr rfl) fr,?_,Or.inl ⟨4,rfl,rfl⟩,
      [false,false,b],L,by simp,rfl,Or.inl rfl,rfl,by intro h; cases h⟩
    intro hb hR
    change b=false at hb
    subst b
    exact ⟨shortTail hR,Or.inl ⟨rfl,rfl⟩⟩
  | fQQ b L =>
    refine ⟨3,_,by decide,fOnQ b L (Q R),.fQQ b L R,
      stackLanguage [true,false,true,false,true,true,false,true,true] (Or.inr (Or.inl rfl)) fr,?_,Or.inl ⟨4,rfl,rfl⟩,
      [false,false,b],L,by simp,rfl,Or.inl rfl,rfl,by intro h; cases h⟩
    intro _ hR
    have H := congrFun hR 6
    cases H
  | bP L =>
    refine ⟨10,_,by decide,bOnP L R,.bP L R,
      tailLanguage [true,false,true,false,true] (Or.inl rfl) fr,?_,?_,
      [true,true],L,by simp,rfl,Or.inl rfl,rfl,by intro h; cases h⟩
    · intro _ hR
      exact False.elim (frameNoLeading11 fr ⟨congrFun hR 5,congrFun hR 6⟩)
    · classical
      by_cases q : BadTail R
      · apply Or.inl
        rcases q with q | q
        · exact ⟨4,rfl,q⟩
        · exact prefixAdj [true,false,true,false,true] q
      · exact Or.inr ⟨rfl,q,0,.terminal L,rfl⟩
  | bQP L =>
    refine ⟨3,_,by decide,bOnQP L R,.bQP L R,
      tailLanguage [true,false,true,true,true,false,true] (Or.inr rfl) fr,?_,Or.inl ⟨2,rfl,rfl⟩,
      [true,true],L,by simp,rfl,Or.inr rfl,rfl,by intro h; cases h⟩
    intro hb _
    cases hb
  | @packetP m L h ih =>
    obtain ⟨n,c,hn,hh,e,l,u,rank,cut⟩ := ih (R:=m.right R) (Or.inr (modeStack fr))
    refine ⟨3+n,c,by omega,by rw [zrunAdd,left010,Option.bind_some]; exact hh,e,l,?_,?_,cutPrefix (.start m) [false,true,false] cut⟩
    · intro x r
      exact False.elim (modeNonzero m R (u x r).1)
    · rcases rank with a|⟨_,bad,_⟩
      · exact Or.inl a
      · exact False.elim (bad (rightModeBad m R))
  | @packetQ m L b h ih =>
    obtain ⟨n,c,hn,hh,e,l,u,rank,cut⟩ := ih (R:=m.qTail R) (shiftFrame fr)
    have C : FirstCut (.start m) (pre [true,false,b] L) c.l := by
      cases b <;> exact cutPrefix (.start m) [true,false,_] cut
    refine ⟨(if b then 5 else 7)+n,c,by omega,?_,e,l,?_,?_,C⟩
    · rw [zrunAdd,left10,Option.bind_some]
      change zrun n (d0 L (Q (m.right R)))=_
      rw [qShift]
      exact hh
    · intro x r
      obtain ⟨tail,shape⟩ := u x r
      cases m with
      | p =>
        rcases shape with ⟨_,eq⟩|⟨bad,_⟩
        · exact ⟨tail,Or.inr ⟨rfl,b,by rw [eq]; rfl⟩⟩
        · cases bad
      | qp =>
        rcases shape with ⟨bad,_⟩|⟨bad,_⟩ <;> cases bad
      | qq =>
        rcases shape with ⟨bad,_⟩|⟨bad,_⟩ <;> cases bad
    · rcases rank with a|⟨bad,_,_⟩
      · exact Or.inl a
      · cases m <;> contradiction
  | @thinF b L h ih =>
    obtain ⟨n,c,hn,hh,e,l,u,rank,cut⟩ := ih (R:=push false (push true R))
      (Or.inl (connectorBase [true] (Or.inl rfl) fr))
    refine ⟨3+(9+n),c,by omega,?_,e,l,?_,?_,
      cutVirtual (bs:=[!b]) (cut:=[false,false,b]) cut (by simp) (by simp)
        (by cases b <;> rfl) (by cases b <;> decide)⟩
    · rw [zrunAdd,Mode.right,fOnP,Option.bind_some,zrunAdd,enter,Option.bind_some]
      exact hh
    · intro x r
      have F := congrFun (u x r).1 1
      cases F
    · rcases rank with a|⟨_,bad,j,f,rr⟩
      · exact Or.inl a
      · refine Or.inr ⟨rfl,noAdjTail01 bad,j+1,.more _ f,?_⟩
        rw [rr]
        change P (alternating (j+1) (alternating 1 R))=_
        rw [←BB6.F368.TailPhase.alternatingAdd]
  | @thinB L h ih =>
    obtain ⟨n,c,hn,hh,e,l,u,rank,cut⟩ := ih (R:=push false (pre [true,true] R))
      (Or.inl (connectorStack [true,true] (Or.inr (Or.inl rfl)) fr))
    refine ⟨3+(9+n),c,by omega,?_,e,l,?_,?_,
      cutVirtual (bs:=[false,false]) (cut:=[true,true]) cut (by simp) (by simp) rfl (by decide)⟩
    · rw [zrunAdd,Mode.right,bOnQQ,Option.bind_some,zrunAdd,enter,Option.bind_some]
      exact hh
    · intro x r
      have F := congrFun (u x r).1 1
      cases F
    · rcases rank with a|⟨_,bad,_⟩
      · exact Or.inl a
      · exact False.elim (bad (Or.inr ⟨1,rfl,rfl⟩))

private theorem finalTrue (w : List Bool) :
    pre (w++[true]) zeroSide w.length=true := by
  rw [preAppend,show w.length=w.length+0 by omega,preIndex]
  rfl

private theorem pastEnd (w : List Bool) (i : Nat) (h : w.length≤i) :
    pre w zeroSide i=false := by
  have E : i=w.length+(i-w.length) := by omega
  rw [E,preIndex]
  rfl

private theorem preEndingOneInjective (u v : List Bool)
    (h : pre (u++[true]) zeroSide=pre (v++[true]) zeroSide) : u=v := by
  have eqLen : u.length=v.length := by
    by_cases C : u.length<v.length
    · have h' := congrFun h v.length
      rw [finalTrue,pastEnd (u++[true]) v.length (by simp; omega)] at h'
      cases h'
    · by_cases D : v.length<u.length
      · have h' := congrFun h u.length
        rw [finalTrue,pastEnd (v++[true]) u.length (by simp; omega)] at h'
        cases h'
      · omega
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons b v => simp at eqLen
  | cons a u ih =>
    cases v with
    | nil => simp at eqLen
    | cons b v =>
      have ab : a=b := congrFun h 0
      subst b
      exact congrArg (List.cons a) (ih v (congrArg pop h) (by simpa using eqLen))

theorem langNotEnding11 (w : List Bool) : ¬ Lang (pre (w++[true,true]) zeroSide) := by
  rintro ⟨v,e,h⟩
  rcases List.eq_nil_or_concat v with rfl|⟨u,b,rfl⟩
  · simp [Good,run] at h
  · rw [List.concat_eq_append] at e h
    have B : b=true := by
      cases b
      · change Good (List.foldl step .s0 (u++[false])) at h
        rw [List.foldl_append] at h
        generalize List.foldl step .s0 u=q at h
        cases q <;> simp [Good,step] at h
      · rfl
    subst b
    have E : u=w++[true] :=
      preEndingOneInjective u (w++[true]) (by rw [List.append_assoc]; exact e.symm)
    rw [E,List.append_assoc] at h
    change Good (List.foldl step .s0 (w++[true,true])) at h
    rw [List.foldl_append] at h
    generalize List.foldl step .s0 w=q at h
    cases q <;> simp [Good,step] at h

private theorem zeroPush : push false zeroSide=zeroSide := by funext i; cases i <;> rfl

private theorem alternatingClean (n : Nat) : ¬ Has11 (alternating n zeroSide) := by
  induction n with
  | zero => rintro ⟨_,h,_⟩; cases h
  | succ n ih =>
    rintro ⟨i,h1,h2⟩
    cases i with
    | zero => cases h1
    | succ i =>
      cases i with
      | zero =>
        cases n <;> cases h2
      | succ i => exact ih ⟨i,h1,h2⟩

private theorem onesClean (n : Nat) : ¬ Has11 (push true (alternating n zeroSide)) := by
  rintro ⟨i,h1,h2⟩
  cases i with
  | zero => cases n <;> cases h2
  | succ i => exact alternatingClean n ⟨i,h1,h2⟩

private theorem depLength (x : Bool) (vs : List Bool) :
    (deposition x vs).length=2*vs.length := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih => simp [deposition,ih]; omega

private theorem depZero (x : Bool) (vs : List Bool) (L : Side)
    (i : Nat) (hi : i<vs.length) : pre (deposition x vs) L (2*i)=false := by
  induction vs generalizing x L i with
  | nil => simp at hi
  | cons v vs ih =>
    change pre (deposition v vs++[false,!x]) L (2*i)=false
    rw [preAppend]
    by_cases j : i<vs.length
    · exact ih v _ i j
    · have E : i=vs.length := by simp at hi; omega
      rw [E,←depLength v vs,show (deposition v vs).length=(deposition v vs).length+0 by omega,preIndex]
      rfl

def LongTag (x : Bool) (L R : Side) : Prop :=
  BB6.F368.FlatLower.Tagged x L R ∧ (R 4=true → ¬Has11 R → R 10=true)

def BadShortLeft (U : Side) : Prop := U 1=true ∨ U 3=true

theorem noShortestRichBank {x b : Bool} {L R U : Side} {vs : List Bool}
    (tag : LongTag x L R) (pr : Prefix101 R) (hr : Lang R)
    (right : R=pre (rightWords vs) (push false zeroSide))
    (bank : pre (deposition x vs) L =
      pre [false,true,false,true,false,b,false,false,false] U) :
    ¬ BadShortLeft U := by
  intro u
  have B : vs.length≤6 := by
    by_cases C : vs.length≤6
    · exact C
    rcases u with u1|u3
    · have H := congrFun bank 10
      change pre (deposition x vs) L (2*5)=U 1 at H
      rw [depZero x vs L 5 (by omega),u1] at H
      cases H
    · have H := congrFun bank 12
      change pre (deposition x vs) L (2*6)=U 3 at H
      rw [depZero x vs L 6 (by omega),u3] at H
      cases H
  obtain ⟨T,eq⟩ := pr
  have R0 : R 0=true := congrFun eq 0
  have R1 : R 1=false := congrFun eq 1
  have R2 : R 2=true := congrFun eq 2
  cases vs with
  | nil =>
    rw [right] at R0
    cases R0
  | cons a vs =>
    have A : a=false := (congrFun right 1).symm.trans R1
    subst a
    cases vs with
    | nil =>
      rw [right] at R2
      cases R2
    | cons c vs =>
      cases vs with
      | nil =>
        have r4 : R 4=false := congrFun right 4
        rcases tag.1 with ⟨_,rfl,_⟩|out
        · rcases u with u1|u3
          · have H := congrFun bank 10
            change false=U 1 at H
            rw [u1] at H
            cases H
          · have H := congrFun bank 12
            change false=U 3 at H
            rw [u3] at H
            cases H
        · cases out <;> cases r4
      | cons d vs =>
        cases vs with
        | nil =>
          have c0 : !c=true := congrFun bank 1
          have C : c=false := by cases c <;> first | rfl | contradiction
          subst c
          cases d
          · have T : R=push true (alternating 2 zeroSide) := by
              rw [right,zeroPush]
              change push true (pre [false,true,false,true,false] zeroSide)=_
              change push true (pre [false,true,false,true] (push false zeroSide))=_
              rw [zeroPush]
              rfl
            have N : ¬Has11 R := T.symm ▸ onesClean 2
            have E := tag.2 (congrFun right 4) N
            rw [T] at E
            cases E
          · have h : R=pre ([true,false,true,false]++[true,true]) zeroSide := by rw [right,zeroPush]; rfl
            rw [h] at hr
            exact False.elim (langNotEnding11 _ hr)
        | cons e vs =>
          cases vs with
          | nil =>
            have c0 : !c=true := congrFun bank 3
            have d0 : !d=true := congrFun bank 1
            have C : c=false := by cases c <;> first | rfl | contradiction
            have D : d=false := by cases d <;> first | rfl | contradiction
            subst c
            subst d
            cases e
            · have T : R=push true (alternating 3 zeroSide) := by
                rw [right,zeroPush]
                change push true (pre [false,true,false,true,false,true] (push false zeroSide))=_
                rw [zeroPush]
                rfl
              have N : ¬Has11 R := T.symm ▸ onesClean 3
              have E := tag.2 (congrFun right 4) N
              rw [T] at E
              cases E
            · have h : R=pre ([true,false,true,false,true,false]++[true,true]) zeroSide := by rw [right,zeroPush]; rfl
              rw [h] at hr
              exact False.elim (langNotEnding11 _ hr)
          | cons e vs =>
            cases vs with
            | nil =>
              have H := congrFun bank 7
              cases H
            | cons f vs =>
              cases vs with
              | nil =>
                rcases u with u1|u3
                · have H := congrFun bank 10
                  change false=U 1 at H
                  rw [u1] at H
                  cases H
                · have K : Bool.not c = false := congrFun bank 7
                  have C : c=true := by cases c <;> first | rfl | contradiction
                  subst c
                  have r3 : R 3=true := congrFun right 3
                  have l0 : L 0=false := by
                    rcases tag.1 with ⟨_,rfl,_⟩|out
                    · rfl
                    · rcases (exitTag out).2 with bad|⟨_,l,_⟩
                      · change R 3=false at bad
                        rw [r3] at bad
                        cases bad
                      · exact l
                  have H := congrFun bank 12
                  change L 0=U 3 at H
                  rw [l0,u3] at H
                  cases H
              | cons g vs => simp at B

private theorem smallBankEmpty {x b : Bool} {L R U : Side} {vs : List Bool}
    (tag : LongTag x L R) (pr : Prefix101 R) (hr : Lang R)
    (right : R=pre (rightWords vs) (push false zeroSide))
    (bank : pre (deposition x vs) L =
      pre [false,true,false,true,false,b,false,false,false] U)
    (B : vs.length≤5) : U=zeroSide := by
  obtain ⟨T,eq⟩ := pr
  have R0 : R 0=true := congrFun eq 0
  have R1 : R 1=false := congrFun eq 1
  have R2 : R 2=true := congrFun eq 2
  cases vs with
  | nil =>
    rw [right] at R0
    cases R0
  | cons a vs =>
    have A : a=false := (congrFun right 1).symm.trans R1
    subst a
    cases vs with
    | nil =>
      rw [right] at R2
      cases R2
    | cons c vs =>
      cases vs with
      | nil =>
        have r4 : R 4=false := congrFun right 4
        rcases tag.1 with ⟨_,rfl,_⟩|out
        · funext i
          have H := congrFun bank (9+i)
          have F := pastEnd [false,true,false,!x] (9+i) (by simp; omega)
          rw [show 9+i=([false,true,false,true,false,b,false,false,false] : List Bool).length+i from rfl,preIndex] at H
          change pre [false,true,false,!x] zeroSide (9+i)=U i at H
          rw [F] at H
          exact H.symm
        · cases out <;> cases r4
      | cons d vs =>
        cases vs with
        | nil =>
          have c0 : !c=true := congrFun bank 1
          have C : c=false := by cases c <;> first | rfl | contradiction
          subst c
          cases d
          · have T : R=push true (alternating 2 zeroSide) := by
              rw [right,zeroPush]
              change push true (pre [false,true,false,true,false] zeroSide)=_
              change push true (pre [false,true,false,true] (push false zeroSide))=_
              rw [zeroPush]
              rfl
            have N : ¬Has11 R := T.symm ▸ onesClean 2
            have E := tag.2 (congrFun right 4) N
            rw [T] at E
            cases E
          · have h : R=pre ([true,false,true,false]++[true,true]) zeroSide := by rw [right,zeroPush]; rfl
            rw [h] at hr
            exact False.elim (langNotEnding11 _ hr)
        | cons e vs =>
          cases vs with
          | nil =>
            have c0 : !c=true := congrFun bank 3
            have d0 : !d=true := congrFun bank 1
            have C : c=false := by cases c <;> first | rfl | contradiction
            have D : d=false := by cases d <;> first | rfl | contradiction
            subst c
            subst d
            cases e
            · have T : R=push true (alternating 3 zeroSide) := by
                rw [right,zeroPush]
                change push true (pre [false,true,false,true,false,true] (push false zeroSide))=_
                rw [zeroPush]
                rfl
              have N : ¬Has11 R := T.symm ▸ onesClean 3
              have E := tag.2 (congrFun right 4) N
              rw [T] at E
              cases E
            · have h : R=pre ([true,false,true,false,true,false]++[true,true]) zeroSide := by rw [right,zeroPush]; rfl
              rw [h] at hr
              exact False.elim (langNotEnding11 _ hr)
          | cons e vs =>
            cases vs with
            | nil =>
              have H := congrFun bank 7
              cases H
            | cons f vs => simp at B

/-- The first inherited 1, if one survives, cannot start at an
odd position. This is an unbounded-prefix origin guard. -/
def OddFirst (U : Side) : Prop :=
  ∃ i, i%2=1 ∧ U i=true ∧ ∀ k, k<i → U k=false

theorem noShortestOddFirst {x b : Bool} {L R U : Side} {vs : List Bool}
    (tag : LongTag x L R) (pr : Prefix101 R) (hr : Lang R)
    (right : R=pre (rightWords vs) (push false zeroSide))
    (bank : pre (deposition x vs) L =
      pre [false,true,false,true,false,b,false,false,false] U) :
    ¬ OddFirst U := by
  rintro ⟨i,io,ui,first⟩
  by_cases B : vs.length≤5
  · have E := smallBankEmpty tag pr hr right bank B
    rw [E] at ui
    cases ui
  obtain ⟨T,eq⟩ := pr
  have R1 : R 1=false := congrFun eq 1
  cases vs with
  | nil => simp at B
  | cons a vs =>
    have A : a=false := (congrFun right 1).symm.trans R1
    subst a
    cases vs with
    | nil => simp at B
    | cons b' vs =>
      let k := 2*vs.length-8
      have W : 8≤2*vs.length := by simp at B; omega
      have K : 9+k=(deposition b' vs).length+1 := by rw [depLength]; omega
      have kt : U k=true := by
        have E := congrFun bank (9+k)
        rw [show 9+k=([false,true,false,true,false,b,false,false,false] : List Bool).length+k from rfl,preIndex] at E
        change pre ((deposition b' vs++[false,true])++[false,!x]) L (9+k)=U k at E
        rw [List.append_assoc,preAppend,K,preIndex] at E
        exact E.symm
      have ki : i≤k := by
        by_cases C : k<i
        · have q := first k C
          rw [q] at kt
          cases kt
        · omega
      have ke : k%2=0 := by omega
      have I : i<k := by omega
      have even : 9+i=2*((9+i)/2) := by omega
      have safe : (9+i)/2 < (false::b'::vs).length := by simp; omega
      have F := congrFun bank (9+i)
      rw [show 9+i=([false,true,false,true,false,b,false,false,false] : List Bool).length+i from rfl,preIndex] at F
      change pre (deposition x (false::b'::vs)) L (9+i)=U i at F
      rw [even,depZero x _ L _ safe] at F
      rw [ui] at F
      cases F

/-- The PQP output's left tape has an exact-origin necessary
language. Its surviving pair bank supplies a penultimate 1 at
position 2k. If the first older bit is 1, the preceding pair's
data bit must also have been 1. -/
def ShortLeftOK (U : Side) : Prop :=
  U=zeroSide ∨ ∃ k, U (2*k)=true ∧ (∀ i, i≤k → U (2*i+1)=false) ∧
    (U (2*k+3)=true → 0<k ∧ U (2*k-2)=true)

theorem shortestLeftOrigin {x b : Bool} {L R U : Side} {vs : List Bool}
    (tag : LongTag x L R) (pr : Prefix101 R) (hr : Lang R)
    (right : R=pre (rightWords vs) (push false zeroSide))
    (bank : pre (deposition x vs) L =
      pre [false,true,false,true,false,b,false,false,false] U) :
    ShortLeftOK U := by
  by_cases B : vs.length≤5
  · exact Or.inl (smallBankEmpty tag pr hr right bank B)
  obtain ⟨T,eq⟩ := pr
  have R1 : R 1=false := congrFun eq 1
  cases vs with
  | nil => simp at B
  | cons a vs =>
    have A : a=false := (congrFun right 1).symm.trans R1
    subst a
    cases vs with
    | nil => simp at B
    | cons b' vs =>
      cases vs with
      | nil => simp at B
      | cons d vs =>
        let ls := false::b'::d::vs
        let k := ls.length-6
        have len : ls.length=vs.length+3 := rfl
        have rank : ls.length=6+k := by
          change ¬ (ls.length≤5) at B
          omega
        have align (j : Nat) :
            pre (deposition x ls) L (9+j)=U j := by
          have E := congrFun bank (9+j)
          rw [show 9+j=([false,true,false,true,false,b,false,false,false] : List Bool).length+j from rfl,preIndex] at E
          exact E
        have dep :
            deposition x ls=deposition d vs++[false,!b',false,true,false,!x] := by
          change (deposition d vs++[false,!b']++[false,true])++[false,!x]=_
          simp only [List.append_assoc]
          rfl
        have lenDep : (deposition d vs).length=2*k+6 := by rw [depLength]; omega
        have evenBit : U (2*k)=true := by
          have E := align (2*k)
          rw [dep,preAppend,show 9+2*k=(deposition d vs).length+3 by omega,preIndex] at E
          exact E.symm
        refine Or.inr ⟨k,evenBit,?_,?_⟩
        · intro i hi
          have E := align (2*i+1)
          rw [show 9+(2*i+1)=2*(i+5) by omega, depZero x ls L (i+5) (by omega)] at E
          exact E.symm
        · intro A
          have E := align (2*k+3)
          rw [show 9+(2*k+3)=(deposition x ls).length+0 by rw [depLength]; omega, preIndex] at E
          have l0 : L 0=true := E.trans A
          have v1 : b'=false := by
            cases b'
            · rfl
            · have r3 : R 3=true := congrFun right 3
              rcases tag.1 with ⟨_,rfl,_⟩|out
              · cases l0
              · rcases (exitTag out).2 with bad|⟨_,f,_⟩
                · change R 3=false at bad
                  rw [r3] at bad
                  cases bad
                · change L 0=false at f
                  rw [l0] at f
                  cases f
          have p : 0<k := by
            by_cases C : 0<k
            · exact C
            have E := congrFun bank 7
            change pre (deposition x ls) L 7=false at E
            rw [dep,preAppend,show 7=(deposition d vs).length+1 by omega,preIndex] at E
            change (!b')=false at E
            rw [v1] at E
            cases E
          refine ⟨p,?_⟩
          have E := align (2*k-2)
          rw [dep,preAppend,show 9+(2*k-2)=(deposition d vs).length+1 by omega,preIndex] at E
          change (!b')=U (2*k-2) at E
          rw [v1] at E
          exact E.symm

def ShortHazard (c : Zip) : Prop :=
  c.bit=false ∧ c.r=shortR ∧ ¬ ShortLeftOK c.l

def Qualified (c : Zip) : Prop :=
  ExitShape c ∧ Lang c.r ∧ FiniteSide c.l ∧ FiniteSide c.r ∧
  (¬Has11 c.r → c.r 10=true) ∧ ¬ ShortHazard c

/-- The selected next fused boundary retains the lower bound on
flat output and excludes the whole 56-move shortest-rich cylinder.
A D1 stop on a different route is still possible. -/
def RawCut (x : Bool) (L R U : Side) : Prop :=
  ∃ vs D T, R=pre (rightWords vs) (push false D) ∧
    pre (deposition x vs) L=pre [false,true,false] T ∧
    FirstCut (.start .qp) (pre (deposition x vs) L) U

def BankHit (x : Bool) (L R : Side) : Prop :=
  ∃ vs D, R=pre (rightWords vs) (push false D) ∧
    Accepts (.start .qp) (pre (deposition x vs) L)

theorem qualifiedCutNext (x : Bool) (L R : Side) (tag : LongTag x L R)
    (fl : FiniteSide L) (fr : FiniteSide R) (pr : Prefix101 R) (hr : Lang R) :
    ((∃ n J K, 0<n ∧ zrun n (a x L R)=some (d1 J K)) ∧ BankHit x L R) ∨
    (∃ n c, 0<n ∧ zrun n (a x L R)=some c ∧ Qualified c ∧ RawCut x L R c.l) := by
  obtain ⟨j,fj⟩ := fr
  obtain ⟨n,LL,RR,hs⟩ := finiteRightSweep j x L R fj
  obtain ⟨T,e⟩ := firstDepositOne hs hr pr
  obtain ⟨vs,W,rv,hb,rr⟩ := rightSweepBankSpec hs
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
    have all : Accepts (.start .qp) LL := e.symm ▸ acceptPref (bs:=[false,true,false]) good
    exact Or.inl ⟨⟨n+3+k,J,K,by omega,by rw [zrunAdd,reach,Option.bind_some]; exact hh⟩,
      ⟨vs,W,rv,hb ▸ all⟩⟩
  · have hh : feed (w.length+9) (.start .p) (pre w zeroSide)=.exit :=
      (feedPrefix w (.start .p) zeroSide 9).trans no
    obtain ⟨k,c,hk,j,l,u,small,rank,cut⟩ := thinExitShortest (exitImpliesLeave _ _ _ hh) (R:=RR)
      (Or.inl (rightBase hs hr))
    have Z : zrun (n+3+k) (a x L R)=some c := by rw [zrunAdd,reach,Option.bind_some]; exact j
    obtain ⟨flc,frc⟩ := finiteRuns fl ⟨_,fj⟩ Z
    have cut' := cutPrefix (.start .qp) [false,true,false] cut
    rw [←e,hb] at cut'
    refine Or.inr ⟨n+3+k,c,by omega,Z,⟨l,u,flc,frc,?_,?_⟩,
      ⟨vs,W,pre w zeroSide,rv,hb.symm.trans e,cut'⟩⟩
    · intro noAdj
      rcases rank with a|⟨_,_,j,f,E⟩
      · exact False.elim (noAdj a)
      · have ge := BB6.F368.FlatLower.flatConnectorLower tag.1 pr rv (hb.symm.trans e) f
        rw [E,show j+1=4+(j-3) by omega,BB6.F368.TailPhase.alternatingAdd]
        rfl
    · rintro ⟨cx,cr,cu⟩
      obtain ⟨zero,sp⟩ := small cx cr
      rcases sp with ⟨bad,_⟩|⟨_,b,hh⟩
      · cases bad
      · have eRight : R=pre (rightWords vs) (push false zeroSide) := by
          rw [rv,←rr,zero,zeroPush]
        have eBank : pre (deposition x vs) L =
            pre [false,true,false,true,false,b,false,false,false] c.l := by
          rw [←hb,e,hh,←preAppend]
          rfl
        exact cu (shortestLeftOrigin tag pr hr eRight eBank)

theorem qualifiedNext (x : Bool) (L R : Side) (tag : LongTag x L R)
    (fl : FiniteSide L) (fr : FiniteSide R) (pr : Prefix101 R) (hr : Lang R) :
    (∃ n J K, 0<n ∧ zrun n (a x L R)=some (d1 J K)) ∨
    (∃ n c, 0<n ∧ zrun n (a x L R)=some c ∧ Qualified c) := by
  rcases qualifiedCutNext x L R tag fl fr pr hr with a|⟨n,c,p,e,h,_⟩
  · exact Or.inl a.1
  · exact Or.inr ⟨n,c,p,e,h⟩

theorem qualifiedLong {c : Zip} (h : Qualified c) :
    LongTag c.bit c.l c.r := by
  obtain ⟨e,_,_,_,bound,_⟩ := h
  cases e <;> exact ⟨Or.inr (by constructor),fun _ => bound⟩

theorem blankSeedLong : LongTag false zeroSide (P zeroSide) := by
  exact ⟨Or.inl ⟨rfl,rfl,rfl⟩,fun h => by cases h⟩

theorem qualifiedContinue {c : Zip} (h : Qualified c) :
    (∃ n J K, 0<n ∧ zrun n c=some (d1 J K)) ∨
    (∃ n d, 0<n ∧ zrun n c=some d ∧ Qualified d) := by
  have tag := qualifiedLong h
  obtain ⟨exit,hr,fl,fr,_,_⟩ := h
  have hp := exitPrefix exit
  cases c with
  | mk q x L R =>
    have Q : q=.a := (exitTag exit).1
    subst q
    exact qualifiedNext x L R tag fl fr hp hr

theorem qualifiedRoot : zrun 28 (readRaw BB6.F368.RawFour.blank)=some firstRich ∧
    Qualified firstRich := by
  refine ⟨firstRichAt28,.fQP false _ _,firstRichInLanguage.2.1,
    firstRichInLanguage.2.2.1,firstRichInLanguage.2.2.2.1,?_,?_⟩
  · intro noAdj
    exact False.elim (noAdj firstRichInLanguage.2.2.2.2)
  · rintro ⟨_,_,bad⟩
    exact bad (Or.inl rfl)

#print axioms qualifiedRoot
#print axioms qualifiedNext
#print axioms qualifiedCutNext
#print axioms noShortestRichBank
#print axioms noShortestOddFirst
#print axioms shortestLeftOrigin
#print axioms langNotEnding11
#print axioms thinExitShortest
end BB6.F368.ShortestRich
