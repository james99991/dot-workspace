/-- If all other clocks pay, the distinguished nonterminal
word can be replaced by any odd word that pays its own bill. -/
theorem clockBudgetReplaceMiddle (k v w : Nat) (A R : List Nat)
    (HR : R≠[]) (B : ClockBudget k (A++v::R))
    (O : w%2=1) (W : k*4^A.length+1≤w) :
    ClockBudget k (A++w::R) := by
  induction A generalizing k with
  | nil =>
    cases R with
    | nil => exact (HR rfl).elim
    | cons r R =>
      refine ⟨O,?_,B.2.2⟩
      simpa only [List.length_nil,Nat.pow_zero,Nat.mul_one] using W
  | cons a A ih =>
    have H0 : ClockBudget (4*k) (A++v::R) := by cases A <;> exact B.2.2
    have H1 : (4*k)*4^A.length+1≤w := by
      rw [show (4*k)*4^A.length=k*4^(A.length+1) by rw [Nat.pow_succ]; ac_rfl]
      rwa [List.length_cons] at W
    have H2 := ih (4*k) H0 H1
    cases A <;> exact ⟨B.1,B.2.1,H2⟩

def tallChildOffset : Nat → Nat
  | 0 => 7
  | 1 => 14
  | 2 => 39
  | _ => 46

def tallChildSuffix (a : Nat) (T : List (TokL × Nat)) : Nat → List (TokL × Nat)
  | 0 => (.O,1)::(.W,a+2)::T
  | 1 => (.Z,0)::(.W,a+2)::T
  | 2 => (.O,1)::(.W,0)::(.Z,0)::(.W,a)::T
  | _ => (.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T

/-- Descend past any payable prefix of the four children, without
requiring a budget for the child we enter. -/
theorem bTallDescendByDigit {n : Nat} (a b c k : Nat) (R : List Nat) (T : List (TokL × Nat))
    (K : k≤3) (B : ClockBudget (4*k) (c::R))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed ((2*b+5)::c::R)⟩) :
    MacroAt (n+(k*coreCount R.length+tallChildOffset k))
      ⟨.mBR,(.O,2)::(.W,2*b+3-k+2)::tallChildSuffix a T k,oddRelayFeed (clockSweep (4*k) (c::R))⟩ := by
  rcases k with _ | _ | _ | _ | k
  · have H := (coreEnter a b T ((.W,c)::corePack R) h).1
    simpa only [tallChildOffset,tallChildSuffix,Nat.zero_mul,Nat.zero_add,Nat.mul_zero,Nat.sub_zero,
      Nat.add_assoc,show (3:Nat)+2=5 by decide,p6SweepZero,oddRelayFeed] using H
  · have H := bTallDescendSecond a b c R T B h
    simpa only [tallChildOffset,tallChildSuffix,Nat.zero_add,Nat.one_mul,Nat.add_assoc,
      show 2*b+3-1+2=2*b+4 by omega,show (4:Nat)*1=4 by decide] using H
  · have H := bTallDescendThird a b c R T B h
    simpa only [tallChildOffset,tallChildSuffix,show 2*b+3-2+2=2*b+3 by omega,
      show (4:Nat)*2=8 by decide] using H
  · have H := bTallDescendFourth a b c R T B h
    simpa only [tallChildOffset,tallChildSuffix,show 2*b+3-3+2=2*b+2 by omega,
      show (4:Nat)*3=12 by decide] using H
  · omega

/-- The nonterminal word's clock position determines its debit. -/
def agedNextDigit (m w : Nat) : Nat :=
  if 3*4^m+1≤w then 3 else if 2*4^m+1≤w then 2 else if 4^m+1≤w then 1 else 0

private theorem agedNextDigitBound (m w : Nat) :
    agedNextDigit m w≤3 ∧ (w%2=1 → agedNextDigit m w*4^m+1≤w) := by
  unfold agedNextDigit
  by_cases H3 : 3*4^m+1≤w
  · simp only [if_pos H3]; exact ⟨Nat.le_refl _,fun _ => H3⟩
  · by_cases H2 : 2*4^m+1≤w
    · simp only [if_neg H3,if_pos H2]; exact ⟨by decide,fun _ => H2⟩
    · by_cases H1 : 4^m+1≤w
      · simp only [if_neg H3,if_neg H2,if_pos H1,Nat.one_mul]; exact ⟨by decide,fun _ => H1⟩
      · simp only [if_neg H3,if_neg H2,if_neg H1,Nat.zero_mul,Nat.zero_add]
        exact ⟨by decide,by omega⟩

private theorem agedDigitsLength (m w : Nat) : (agedTallDigits m w).1.length=m := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih => change List.length (_::(agedTallDigits m _).1)=_; rw [List.length_cons,ih]

def agedDescentTime (r : Nat) : List Nat → Nat
  | [] => 0
  | k::ks => k*coreCount (ks.length+r)+tallChildOffset k+agedDescentTime r ks

private theorem bTallDescendRightList {n : Nat} (a b k : Nat) (R : List Nat) (T : List (TokL × Nat))
    (K : k≤3) (B : ClockBudget (4*k) R)
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed ((2*b+5)::R)⟩) :
    MacroAt (n+(k*coreCount (R.length-1)+tallChildOffset k))
      ⟨.mBR,(.O,2)::(.W,2*b+3-k+2)::tallChildSuffix a T k,oddRelayFeed (clockSweep (4*k) R)⟩ := by
  cases R with
  | nil => exact B.elim
  | cons c R =>
    simpa only [List.length_cons,Nat.add_sub_cancel] using bTallDescendByDigit a b c k R T K B h

def tallPrefixZ : List (TokL × Nat) → Bool
  | (.Z,0)::_ => true
  | _ => false

private theorem tallChildSuffixZ (a k : Nat) (T : List (TokL × Nat)) (H : k≤3) :
    tallPrefixZ (tallChildSuffix a T k) = ((k==1)||(k==3)) := by
  rcases k with _ | _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

private theorem tallPrefixZ_shape (T : List (TokL × Nat)) (H : tallPrefixZ T=true) :
    ∃ V, T=(.Z,0)::V := by
  cases T with
  | nil => simp [tallPrefixZ] at H
  | cons z T =>
    obtain ⟨k,w⟩ := z
    cases k <;> cases w <;> simp [tallPrefixZ] at H
    exact ⟨T,rfl⟩

/-- The selected child prefixes accumulate in reverse order.
Its hidden sibling clock is represented by b; the new left
head is nevertheless forced to have the digit's parity. -/
inductive AgedLeftPath : Nat → List (TokL × Nat) → List Nat →
    Nat → List (TokL × Nat) → Prop
  | nil (a T) : AgedLeftPath a T [] a T
  | cons (a b k : Nat) (T : List (TokL × Nat)) {ks f V} :
      AgedLeftPath (2*b+3-k) (tallChildSuffix a T k) ks f V →
      AgedLeftPath a T (k::ks) f V

theorem AgedLeftPath.split {a T ks tail b V}
    (H : AgedLeftPath a T (ks++tail) b V) :
    ∃ c U, AgedLeftPath a T ks c U ∧ AgedLeftPath c U tail b V := by
  induction ks generalizing a T with
  | nil => exact ⟨a,T,.nil _ _,H⟩
  | cons k ks ih =>
    cases H with
    | cons a z k T H =>
      obtain ⟨c,U,P,Q⟩ := ih H
      exact ⟨c,U,.cons _ _ _ _ P,Q⟩

/-- Prefix at the W2 leaf. The first Z1 is supplied separately
by the bypass theorem; this predicate includes that Z1. -/
def AgedUnwindPrefix (V : List (TokL × Nat)) : Prop :=
  ∃ c v x L, V=(.Z,0)::(.W,0)::(.Z,0)::(.W,c)::
    (.Z,0)::(.W,0)::(.Z,0)::(.W,2*v+1)::(.O,1)::(.W,x)::L

theorem agedLeftPathEnd033 {a T ks b V}
    (H : AgedLeftPath a T (ks++[0,3,3]) b V) :
    AgedUnwindPrefix V := by
  obtain ⟨c,U,_,K⟩ := H.split
  cases K with
  | cons c z k U K =>
    cases K with
    | cons d p k U K =>
      cases K with
      | cons e q k U K =>
        cases K
        refine ⟨2*p+3-3,z+1,c+2,U,?_⟩
        simp [tallChildSuffix]
        omega

/-- Exact arithmetic coordinates of the descent leaf. Fuel equals
the length of the right-clock prefix before the marked word. -/
def agedLeafData : Nat → Nat → Nat → List Nat → List Nat →
    List (TokL × Nat) → Nat × List Nat × List (TokL × Nat)
  | 0,a,_,_,R,T => (a,R,T)
  | m+1,a,w,c::A,R,T =>
    let k := agedNextDigit (m+1) w
    let d := (4*k)*4^m
    agedLeafData m (2*((c-5)/2)+3-k) (w-d) (sweepOlderPrefix (4*k) A)
      (clockSweep (4*d) R) (tallChildSuffix a T k)
  | _+1,a,_,[],R,T => (a,R,T)

/-- The W2 bypass only changes the leading right word, sweeps
its tail, and increments the left head. -/
def agedRejoinData (f : Nat × List Nat × List (TokL × Nat)) :
    Nat × List Nat × List (TokL × Nat) :=
  match f with
  | (a,c::d::R,T) => (a+2,(c-2)::clockSweep 8 (d::R),T)
  | _ => f

def agedTallRejoinData (a : Nat) (A R : List Nat) (T : List (TokL × Nat)) :=
  agedRejoinData (agedLeafData A.length a (agedTallWord (4^A.length)) A R T)

def agedRawRejoinData (a z c : Nat) (A R : List Nat) (T : List (TokL × Nat)) :=
  agedTallRejoinData a (z::sweepOlderPrefix 14 A) (clockSweep (4*(14*4^A.length)) (c::R)) T

/-- Descend through the distinguished clock's exact digit sequence.
The other clocks retain a payable virtual full-core packet at each
level. The real packet only has to pay for completed siblings. -/
theorem bTallAgedDescent {n : Nat} (a w : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (NR : R≠[])
    (Ow : w%2=1)
    (BV : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (A++w::R)⟩) :
    ∃ b S V, S.length=R.length ∧ S≠[] ∧ ClockBudget 4 (5::S) ∧
      b%2=(agedTallDigits A.length w).1.foldl (fun _ k => (3-k)%2) (a%2) ∧
      tallPrefixZ V=(agedTallDigits A.length w).1.foldl (fun _ k => ((k==1)||(k==3))) (tallPrefixZ T) ∧
      AgedLeftPath a T (agedTallDigits A.length w).1 b V ∧
      agedLeafData A.length a w A R T=(b,S,V) ∧
      MacroAt (n+agedDescentTime R.length (agedTallDigits A.length w).1)
        ⟨.mBR,(.O,2)::(.W,b+2)::V,oddRelayFeed ((agedTallDigits A.length w).2::S)⟩ := by
  generalize EL : A.length=m
  induction m generalizing A n a w R T with
  | zero =>
    cases A with
    | nil => exact ⟨a,R,T,rfl,NR,BV,rfl,rfl,.nil _ _,rfl,H⟩
    | cons c A => simp at EL
  | succ m ih =>
    cases A with
    | nil => simp at EL
    | cons c A =>
      have EA : A.length=m := by simp only [List.length_cons] at EL; omega
      cases R with
      | nil => exact (NR rfl).elim
      | cons r R =>
        let P := 4^A.length
        let k := agedNextDigit (A.length+1) w
        let v := 4*4^(A.length+1)+1
        let d := (4*k)*P
        let w' := w-d
        let S := clockSweep (4*d) (r::R)
        let A' := sweepOlderPrefix (4*k) A
        have B0 : ClockBudget 4 (c::(A++v::r::R)) := BV
        have Cpar : c%2=1 := by cases A <;> exact B0.1
        have Csize : 5≤c := by cases A <;> exact B0.2.1
        have Cbud : ClockBudget 16 (A++v::r::R) := by cases A <;> exact B0.2.2
        let b := (c-5)/2
        have Cc : c=2*b+5 := by dsimp [b]; omega
        obtain ⟨K0,W0⟩ := agedNextDigitBound (A.length+1) w
        have K : k≤3 := K0
        have EP : 4^(A.length+1)=4*P := by rw [Nat.pow_succ,Nat.mul_comm]
        have ED : k*4^(A.length+1)=d := by rw [EP]; dsimp [d]; ac_rfl
        have W : d+1≤w := by have G := W0 Ow; rwa [ED] at G
        have Bk : ClockBudget (4*k) (A++w::r::R) :=
          clockBudgetReplaceMiddle (4*k) v w A (r::R) (by simp)
            (clockBudgetMono (by omega) _ Cbud) Ow W
        have HO : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed ((2*b+5)::(A++w::r::R))⟩ := by
          simpa only [List.cons_append,←Cc] using H
        have HC := bTallDescendRightList a b k (A++w::r::R) T K Bk HO
        have Lr : (A++w::r::R).length-1=A.length+(r::R).length := by simp [Nat.add_comm,Nat.add_left_comm]
        rw [Lr,clockSweep_middle] at HC
        change MacroAt (n+(k*coreCount (A.length+(r::R).length)+tallChildOffset k))
            ⟨.mBR,(.O,2)::(.W,2*b+3-k+2)::tallChildSuffix a T k,oddRelayFeed (A'++w'::S)⟩ at HC
        have BS := clockBudgetSweep (4*k) 4 (A++v::r::R) (by omega)
          (clockBudgetMono (by omega) _ Cbud)
        rw [clockSweep_middle] at BS
        change ClockBudget 4 (A'++(v-d)::S) at BS
        have LS : S.length=(r::R).length := clockSweep_length _ _
        have LA : A'.length=A.length := sweepOlderPrefix_length _ _
        have NS : S≠[] := by intro HS; rw [HS,List.length_nil,List.length_cons] at LS; omega
        have Bnew : ClockBudget 4 (A'++(4*4^A'.length+1)::S) :=
          clockBudgetReplaceMiddle 4 (v-d) (4*4^A'.length+1) A' S NS BS (by omega) (Nat.le_refl _)
        have Onew : w'%2=1 := by
          have D0 : d%2=0 := by dsimp [d]; rw [Nat.mul_assoc]; omega
          dsimp only [w']
          omega
        obtain ⟨f,F,V,LF,NF,BF,PF,ZF,AH,EF,HF⟩ := ih (A:=A') (R:=S) (n:=n+(k*coreCount (A.length+(r::R).length)+tallChildOffset k))
          (a:=2*b+3-k) (w:=w') (T:=tallChildSuffix a T k) NS Onew Bnew HC (LA.trans EA)
        have E : agedTallDigits (c::A).length w=
            (k::(agedTallDigits A.length w').1,(agedTallDigits A.length w').2) := by
          change agedTallDigits (A.length+1) w=_
          have J : agedTallDigits (A.length+1) w =
            ((agedNextDigit (A.length+1) w)::(agedTallDigits A.length (w-k*4^(A.length+1))).1,
              (agedTallDigits A.length (w-k*4^(A.length+1))).2) := rfl
          rw [J,ED]
        refine ⟨f,F,V,LF.trans LS,NF,BF,?_,?_,?_,?_,?_⟩
        · rw [←EL,E,List.foldl_cons]
          have Bpar : (2*b+3-k)%2=(3-k)%2 := by omega
          rw [←EA,←LA] at PF
          simpa only [Bpar,LA] using PF
        · rw [←EL,E,List.foldl_cons]
          rw [←EA,←LA,tallChildSuffixZ a k T K] at ZF
          simpa only [LA] using ZF
        · rw [←EL,E]
          rw [EA]
          exact .cons a b k T AH
        · rw [←EL]
          change agedLeafData (A.length+1) a w (c::A) (r::R) T=_
          simpa only [agedLeafData,←EA] using EF
        · rw [←EL,E]
          simp only [agedDescentTime,agedDigitsLength]
          rw [←EA,←LA,LS] at HF
          simpa only [LA,Nat.add_assoc] using HF

#print axioms bTallDescendByDigit
#print axioms bTallAgedDescent

/-- The arithmetic itinerary fixes the W2 leaf and the left parity.
The proved local bypass then rejoins a tall packet. -/
theorem bAgedTallDescentAndBypass {n : Nat} (a m : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (LA : A.length=m+11)
    (LR : 2≤R.length)
    (BV : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
      oddRelayFeed (A++agedTallWord (4^A.length)::R)⟩) :
    ∃ b c d S V, S.length+2=R.length ∧ ClockBudget 4 ((2*c+1)::clockSweep 8 ((2*d+1)::S)) ∧
      AgedUnwindPrefix ((.Z,0)::V) ∧
      agedTallRejoinData a A R T=(2*b+2,(2*c+1)::clockSweep 8 ((2*d+1)::S),(.Z,0)::V) ∧
      MacroAt (n+agedDescentTime R.length (List.replicate m 1++[2,2,0,2,3,2,1,2,0,3,3])+
          (2*coreCount S.length+39))
        ⟨.mBR,(.O,2)::(.W,2*b+4)::(.Z,0)::V,
          oddRelayFeed ((2*c+1)::clockSweep 8 ((2*d+1)::S))⟩ := by
  have NR : R≠[] := by intro I; simp [I] at LR
  have OW : agedTallWord (4^A.length)%2=1 := by
    -- Every step debits an even amount, but the parameter word is
    -- independently known odd on these power-of-four scales.
    have P : 4^A.length%3=1 := by
      generalize A.length=k
      induction k with
      | zero => decide
      | succ k ih =>
        rw [Nat.pow_succ,Nat.mul_mod]
        rw [ih]
    unfold agedTallWord
    omega
  obtain ⟨u,F,V,LF,NF,BF,PF,ZF,AH,EF,HF⟩ := bTallAgedDescent a (agedTallWord (4^A.length)) A R T NR OW BV H
  rw [LA,agedTallDigitsFull] at HF PF
  simp only [Prod.fst,Prod.snd,List.foldl_append] at PF
  have PU : u%2=0 := PF
  rw [LA,agedTallDigitsFull] at ZF
  simp only [Prod.fst,List.foldl_append] at ZF
  have PZ : tallPrefixZ V=true := ZF
  have AP : AgedUnwindPrefix V := by
    apply agedLeftPathEnd033 (ks:=List.replicate m 1++[2,2,0,2,3,2,1,2])
    rw [LA,agedTallDigitsFull] at AH
    simpa only [Prod.fst,List.append_assoc,List.cons_append,List.nil_append] using AH
  obtain ⟨V,rfl⟩ := tallPrefixZ_shape V PZ
  let b := u/2
  have U0 : u=2*b := by dsimp [b]; omega
  cases F with
  | nil => exact (NF rfl).elim
  | cons d0 F =>
    cases F with
    | nil => simp at LF; omega
    | cons e0 S =>
      have B0 : ClockBudget 16 (d0::e0::S) := BF.2.2
      have B1 : ClockBudget 64 (e0::S) := B0.2.2
      obtain ⟨c0,C0⟩ := clockOddHead 16 d0 (e0::S) B0
      have c0H : 17≤d0 := B0.2.1
      let c := c0-1
      have D0 : d0=2*c+3 := by dsimp [c]; omega
      obtain ⟨d,rfl⟩ := clockOddHead 64 e0 S B1
      have BS : ClockBudget 8 ((2*d+1)::S) := clockBudgetMono (by decide : 8≤64) _ B1
      have BG : ClockBudget 16 (clockSweep 8 ((2*d+1)::S)) :=
        clockBudgetSweep 8 16 _ (by decide)
          (clockBudgetMono (by decide : 8+16≤64) _ B1)
      have BN : ClockBudget 4 ((2*c+1)::clockSweep 8 ((2*d+1)::S)) := by
        cases ES : clockSweep 8 ((2*d+1)::S) with
        | nil =>
          change (2*c+1)%2=1
          omega
        | cons e R =>
          change (2*c+1)%2=1 ∧ 5≤2*c+1 ∧ ClockBudget 16 (e::R)
          rw [ES] at BG
          exact ⟨by omega,by omega,BG⟩
      have ER : agedTallRejoinData a A R T=(2*b+2,(2*c+1)::clockSweep 8 ((2*d+1)::S),(.Z,0)::V) := by
        unfold agedTallRejoinData
        rw [EF,U0,D0]
        simp [agedRejoinData]
      rw [U0,D0] at HF
      exact ⟨b,c,d,S,V,by simpa only [List.length_cons,Nat.add_assoc] using LF,
        BN,AP,ER,bAgedHeadTwoRejoinsTall b c d V S BS HF⟩

#print axioms bAgedTallDescentAndBypass
private def agedDigitValue : List Nat → Nat
  | [] => 0
  | k::ks => k*4^ks.length+agedDigitValue ks

private theorem agedDescentTimeWeighted (r : Nat) (ks : List Nat) :
    agedDescentTime r ks+19*ks.sum =
      72*4^r*agedDigitValue ks+(ks.map tallChildOffset).sum := by
  induction ks with
  | nil => simp [agedDescentTime,agedDigitValue]
  | cons k ks ih =>
    have E := congrArg (fun x : Nat => k*x) (coreCount_formula (ks.length+r))
    simp only [Nat.mul_add] at E
    simp only [agedDescentTime,List.sum_cons,List.map_cons,agedDigitValue,Nat.mul_add]
    calc
      _ = (k*coreCount (ks.length+r)+k*19)+(agedDescentTime r ks+19*ks.sum)+tallChildOffset k := by ac_rfl
      _ = _ := by
        rw [E,ih,Nat.pow_add]
        ac_rfl

/-- Exact clock of the deep second-child corridor, followed by
its constant eleven-digit floor. Expressed without signed subtraction. -/
theorem agedDescentTimeFull (r m : Nat) :
    agedDescentTime r (List.replicate m 1++[2,2,0,2,3,2,1,2,0,3,3])+5*m+19 =
      24*4^(r+(m+11))+91500600*4^r := by
  induction m with
  | zero =>
    have E := agedDescentTimeWeighted r [2,2,0,2,3,2,1,2,0,3,3]
    change agedDescentTime r [2,2,0,2,3,2,1,2,0,3,3]+380 =
      72*4^r*2668943+361 at E
    change agedDescentTime r [2,2,0,2,3,2,1,2,0,3,3]+19 =
      24*4^(r+11)+91500600*4^r
    rw [Nat.pow_add,show (4:Nat)^11=4194304 by decide]
    have H : 72*4^r*2668943=(72*2668943)*4^r := by ac_rfl
    have I : 24*(4^r*4194304)=(24*4194304)*4^r := by ac_rfl
    rw [H] at E
    rw [I]
    omega
  | succ m ih =>
    simp only [List.replicate_succ,List.cons_append,agedDescentTime,Nat.one_mul,tallChildOffset,
      List.length_append,List.length_replicate,List.length_cons,List.length_nil,Nat.zero_add,Nat.reduceAdd]
    have K := coreCount_formula (m+11+r)
    rw [show m+11+r=r+(m+11) by omega] at K ⊢
    rw [show r+(m+1+11)=r+(m+11)+1 by omega,Nat.pow_succ]
    have E : 24*(4^(r+(m+11))*4)=96*4^(r+(m+11)) := by
      rw [←show (24:Nat)*4=96 by decide]; ac_rfl
    rw [E]
    omega

#print axioms agedDescentTimeFull

theorem agedBypassTimeFull (s m : Nat) :
    agedDescentTime (s+2) (List.replicate m 1++[2,2,0,2,3,2,1,2,0,3,3])+
      (2*coreCount s+39)+5*m+18 =
    24*4^((s+2)+(m+11))+91500609*4^(s+2) := by
  have E := agedDescentTimeFull (s+2) m
  have C := coreCount_formula s
  rw [Nat.pow_add 4 s 2,show (4:Nat)^2=16 by decide]
  rw [Nat.pow_add 4 s 2,show (4:Nat)^2=16 by decide] at E
  have H : 91500609*(4^s*16)=(91500609*16)*4^s := by ac_rfl
  have I : 91500600*(4^s*16)=(91500600*16)*4^s := by ac_rfl
  rw [H]
  rw [I] at E
  omega

#print axioms agedBypassTimeFull
/-- Lift the raw pre-short seal budget through the debit and the
newly prepended marker clock. The corrected budget is virtual:
only its one replaced word differs from the real tape. -/
theorem bAgedRawSealToBypass {n : Nat} (a z m c : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (LA : A.length+1=m+11)
    (LR : 1≤R.length)
    (Z0 : 5≤z) (ZO : z%2=1)
    (HP : 7625054≤4*4^A.length)
    (B : ClockBudget 30 (A++(30*4^A.length+1)::c::R))
    (H : let P := 4^A.length
         let w := agedFourthStored (4*P)-(2*P-2)
         MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
           oddRelayFeed (z::clockSweep 14 (A++w::c::R))⟩) :
    ∃ b p q S V, S.length+1=R.length ∧ ClockBudget 4 ((2*p+1)::clockSweep 8 ((2*q+1)::S)) ∧
      AgedUnwindPrefix ((.Z,0)::V) ∧
      agedRawRejoinData a z c A R T=(2*b+2,(2*p+1)::clockSweep 8 ((2*q+1)::S),(.Z,0)::V) ∧
      MacroAt (n+agedDescentTime (R.length+1) (List.replicate m 1++[2,2,0,2,3,2,1,2,0,3,3])+
          (2*coreCount S.length+39))
        ⟨.mBR,(.O,2)::(.W,2*b+4)::(.Z,0)::V,
          oddRelayFeed ((2*p+1)::clockSweep 8 ((2*q+1)::S))⟩ := by
  let P := 4^A.length
  let w := agedFourthStored (4*P)-(2*P-2)
  let A' := z::sweepOlderPrefix 14 A
  let R' := clockSweep (4*(14*P)) (c::R)
  have AL : A'.length=A.length+1 := by simp only [A',List.length_cons,sweepOlderPrefix_length]
  have RL : R'.length=R.length+1 := clockSweep_length _ _
  have B16 := clockBudgetSweep 14 16 (A++(30*P+1)::c::R) (by decide) B
  rw [clockSweep_middle] at B16
  have E : 30*P+1-14*P=16*P+1 := by omega
  change ClockBudget 16 (sweepOlderPrefix 14 A++(30*P+1-14*P)::R') at B16
  rw [E] at B16
  have B4 : ClockBudget 4 (A'++(4*4^A'.length+1)::R') := by
    have Q : 4*4^A'.length=16*P := by
      rw [AL,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_right_comm]
    rw [Q]
    let V := sweepOlderPrefix 14 A++(16*P+1)::R'
    change ClockBudget 4 (z::V)
    change ClockBudget 16 V at B16
    cases L : V with
    | nil =>
      rw [L] at B16
      exact B16.elim
    | cons h U =>
      rw [L] at B16
      exact ⟨ZO,Z0,B16⟩
  have H0 : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
      oddRelayFeed (z::clockSweep 14 (A++w::c::R))⟩ := H
  rw [clockSweep_middle] at H0
  have EW : w-14*P=agedTallWord (4*P) := agedRawFourthToTallWidth P HP
  have AP : 4^A'.length=4*P := by rw [AL,Nat.pow_succ,Nat.mul_comm]
  change MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (A'++(w-14*P)::R')⟩ at H0
  rw [EW,←AP] at H0
  obtain ⟨b,p,q,S,V,LS,BS,AP,ER,Z⟩ := bAgedTallDescentAndBypass a m A' R' T
    (by rwa [AL]) (by rw [RL]; omega) B4 H0
  rw [RL] at LS Z
  exact ⟨b,p,q,S,V,by omega,BS,AP,ER,Z⟩

#print axioms bAgedRawSealToBypass
/-- The guarded D2 exceptional prefix, recursive aged descent, and
W2 bypass compose without a premise that the full tall core pays.
The virtual raw budget changes only the distinguished old word. -/
theorem dTwoAgedThroughBypass {n : Nat} (x y z j u m c : Nat) (xs A R : List Nat)
    (hx : 8*arcPow (z::xs)≤x) (hy : 2*arcPow (z::xs)≤y)
    (HL : ∀ a ∈ (x+1)::y::z::xs, 1≤a)
    (I : p7PeelInsert 14 (384*arcPow (z::xs)-14) (32*arcPow (z::xs)-1)
      (((x+1)::y::z::xs).map (·-1)))
    (E : peelEnd (384*arcPow (z::xs)-14) (32*arcPow (z::xs)-1) (((x+1)::y::z::xs).map (·-1))=(j,u+1))
    (Hj : 3≤j)
    (LA : A.length+1=m+11)
    (LR : 1≤R.length)
    (HP : 7625054≤4*4^A.length)
    (BR : ClockBudget 30 (A++(30*4^A.length+1)::c::R))
    (RAW : fourthRestartRight (512*arcPow (z::xs)+51) (384*arcPow (z::xs)-14)
         (32*arcPow (z::xs)-1) (((x+1)::y::z::xs).map (·-1)) =
        A++(agedFourthStored (4*4^A.length)-(2*4^A.length-2))::c::R)
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,48*arcPow (z::xs)+2*x)::(.Z,1)::
        passWidthStack (geoWidths 12 (y::z::xs)) passBase,
      [(.W,1),(.O,1),(.W,256*arcPow (z::xs)-1),(.O,1),(.W,9)]⟩) :
    ∃ b p q S V, S.length+1=R.length ∧ ClockBudget 4 ((2*p+1)::clockSweep 8 ((2*q+1)::S)) ∧
      AgedUnwindPrefix ((.Z,0)::V) ∧
      agedRawRejoinData (2*u+2) (2*j+1-2) c A R [(.Z,0),(.W,0)]=
        (2*b+2,(2*p+1)::clockSweep 8 ((2*q+1)::S),(.Z,0)::V) ∧
      MacroAt (n+(59904*arcPow (z::xs)+17*(z::xs).length+2116)+
          agedDescentTime (R.length+1) (List.replicate m 1++[2,2,0,2,3,2,1,2,0,3,3])+
          (2*coreCount S.length+39))
        ⟨.mBR,(.O,2)::(.W,2*b+4)::(.Z,0)::V,
          oddRelayFeed ((2*p+1)::clockSweep 8 ((2*q+1)::S))⟩ := by
  have H := dTwoLowToFourthTall x y z j u xs hx hy HL I E (by omega) h
  dsimp only at H
  rw [RAW] at H
  have W : 2*u+4=(2*u+2)+2 := by omega
  rw [W] at H
  exact bAgedRawSealToBypass (2*u+2) (2*j+1-2) m c A R [(.Z,0),(.W,0)] LA LR
    (by omega) (by omega) HP BR (by
      change MacroAt _ ⟨.mBR,(.O,2)::(.W,(2*u+2)+2)::(.Z,0)::(.W,0)::[],
        oddRelayFeed ((2*j+1-2)::clockSweep 14
          (A++(agedFourthStored (4*4^A.length)-(2*4^A.length-2))::c::R))⟩
      exact H)

#print axioms dTwoAgedThroughBypass
/-- Boolean certificates for clock and peel guards; soundness uses
ordinary kernel reductions, not a native evaluator. -/
def checkClockBudgetAged (k : Nat) : List Nat → Bool
  | [] => false
  | [b] => decide (b%2=1)
  | b::c::R => decide (b%2=1) && (decide (k+1≤b) && checkClockBudgetAged (4*k) (c::R))

theorem checkClockBudgetAgedSound (k : Nat) (R : List Nat)
    (H : checkClockBudgetAged k R=true) : ClockBudget k R := by
  induction R generalizing k with
  | nil => simp [checkClockBudgetAged] at H
  | cons b R ih =>
    cases R with
    | nil => simpa [checkClockBudgetAged,ClockBudget] using H
    | cons c R =>
      simp only [checkClockBudgetAged,Bool.and_eq_true,decide_eq_true_eq] at H
      exact ⟨H.1,H.2.1,ih _ H.2.2⟩

def checkAgedInsert (j p q : Nat) : List Nat → Bool
  | [] => true
  | a::U => decide (peelCharge j U.length≤2*p) && checkAgedInsert j q a U

theorem checkAgedInsertSound (j p q : Nat) (U : List Nat)
    (H : checkAgedInsert j p q U=true) : p7PeelInsert j p q U := by
  induction U generalizing p q with
  | nil => exact True.intro
  | cons a U ih =>
    simp only [checkAgedInsert,Bool.and_eq_true,decide_eq_true_eq] at H
    exact ⟨H.1,ih q a H.2⟩

/-- Once the W2 bypass rejoins, its first full tall core needs
no additional reserve: the aged descent preserved enough to pay
it. This one core does not yet unwind the rest of the exception. -/
theorem bAgedRejoinedTallRuns {n : Nat} (a p : Nat) (R : List Nat)
    (V : List (TokL × Nat)) (B : ClockBudget 4 ((2*p+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::V,
      oddRelayFeed ((2*p+1)::R)⟩) :
    ∃ d S, clockSweep 4 ((2*p+1)::R)=d::S ∧
      MacroAt (n+coreCount R.length)
        ⟨.mBR,(.O,1)::(.W,2*a+3)::(.Z,0)::V,(.W,d+1)::corePack S⟩ := by
  obtain ⟨d,S,DS,P⟩ := corePlanOfBudget (2*p+1) R B
  exact ⟨d,S,DS,(P.runWithNoEThree (2*a+2) n ((.Z,0)::V) H).1⟩

#print axioms bAgedRejoinedTallRuns
