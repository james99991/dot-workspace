import MixedExactSuffix
namespace BB6.H452
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
private theorem qSweepZero (A : List Nat) : sweepOlderPrefix 0 A=A := by
  induction A with
  | nil => rfl
  | cons h A ih => simp [sweepOlderPrefix,ih]

private theorem p6SweepZero (V : List Nat) : clockSweep 0 V=V := by
  induction V with
  | nil => rfl
  | cons c V ih => cases V <;> simp [clockSweep,ih]

private theorem postPeelNextDigitBound (m w : Nat) :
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


private theorem postPeelTallDescendList {n : Nat} (a b k : Nat) (R : List Nat) (T : List (TokL × Nat))
    (K : k≤3) (B : ClockBudget (4*k) R)
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed ((2*b+5)::R)⟩) :
    MacroAt (n+(k*coreCount (R.length-1)+tallChildOffset k))
      ⟨.mBR,(.O,2)::(.W,2*b+3-k+2)::tallChildSuffix a T k,oddRelayFeed (clockSweep (4*k) R)⟩ := by
  cases R with
  | nil => exact B.elim
  | cons c R =>
    simpa only [List.length_cons,Nat.add_sub_cancel] using bTallDescendByDigit a b c k R T K B h


private theorem postPeelSweepOlderLength (j : Nat) (A : List Nat) :
    (sweepOlderPrefix j A).length=A.length := by
  induction A generalizing j with
  | nil => rfl
  | cons a A ih => simp only [sweepOlderPrefix,List.length_cons,ih]

private theorem postPeelClockSweepMiddle (j b c : Nat) (A R : List Nat) :
    clockSweep j (A++b::c::R)=sweepOlderPrefix j A++
      (b-j*4^A.length)::clockSweep (4*(j*4^A.length)) (c::R) := by
  induction A generalizing j with
  | nil => simp only [sweepOlderPrefix,List.nil_append,List.length_nil,Nat.pow_zero,Nat.mul_one,clockSweep]
  | cons a A ih =>
    have E : clockSweep j ((a::A)++b::c::R)=(a-j)::clockSweep (4*j) (A++b::c::R) := by
      cases A <;> rfl
    rw [E,ih]
    simp only [sweepOlderPrefix,List.length_cons,Nat.pow_succ,List.cons_append]
    rw [show j*(4^A.length*4)=(4*j)*4^A.length by ac_rfl]

/-- The arithmetic ledger also remembers the exact source word.
This permits stronger requirements at selected consumed positions,
without imposing the same extra reserve on an entire tape. -/
inductive H452LeftLedgerInput : Nat → Nat → List Nat → List (TokL × Nat) →
    List Nat → Nat → List (TokL × Nat) → Prop
  | nil (s a : Nat) (A : List Nat) (T : List (TokL × Nat)) :
      H452LeftLedgerInput s a A T [] a T
  | cons {s a k : Nat} {A : List Nat} {T : List (TokL × Nat)} {ks f U} (b : Nat)
      (R : H452LeftLedgerInput (4*(s-k)) (2*b+3-k) (sweepOlderPrefix (4*k) A)
        (tallChildSuffix a T k) ks f U) :
      H452LeftLedgerInput s a ((2*b+5)::A) T (k::ks) f U

theorem bH452MarkedPrefixWithInputLedger {n : Nat}
    (l a w slope e : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (L : l≤A.length) (NR : R≠[]) (Ow : w%2=1)
    (J : 4≤slope) (Je : slope%2=0)
    (BV : ClockBudget slope (A++(slope*4^A.length+1)::R))
    (BE : h452UniformDeposit slope e A)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (A++w::R)⟩) :
    let ds := (agedTallDigits A.length w).1
    let j := (ds.take l).foldl (fun j k => 4*(j-k)) slope
    ∃ t b w' A' R' T', n≤t ∧ A'.length+l=A.length ∧ R'.length=R.length ∧
      w'%2=1 ∧ slope≤j ∧ j%2=0 ∧
      b%2=(ds.take l).foldl (fun _ k => (3-k)%2) (a%2) ∧
      (b+2=a+2 ∧ l=0 ∨ slope-2≤b+2 ∧ 0<l) ∧
      ClockBudget j (A'++(j*4^A'.length+1)::R') ∧
      w'≤w ∧ R'=clockSweep (4*(w-w')) R ∧
      agedTallDigits A'.length w'=(ds.drop l,(agedTallDigits A.length w).2) ∧
      H452LeftLedgerUniform e slope a T (ds.take l) b T' ∧
      H452LeftLedgerInput slope a A T (ds.take l) b T' ∧
      h452UniformDeposit j e A' ∧ A'=sweepOlderPrefix (slope*4^l-j) (A.drop l) ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,b+2)::T',oddRelayFeed (A'++w'::R')⟩ := by
  induction l generalizing n a w slope e A R T with
  | zero =>
    exact ⟨n,a,w,A,R,T,by omega,by omega,rfl,Ow,Nat.le_refl slope,Je,rfl,by exact Or.inl ⟨rfl,rfl⟩,BV,by omega,by simp only [Nat.sub_self,Nat.mul_zero,p6SweepZero],rfl,.nil _ _ _ _,.nil _ _ _ _,by simpa using BE,by simp [qSweepZero],H⟩
  | succ l ih =>
    cases A with
    | nil => simp at L
    | cons c A =>
      cases R with
      | nil => exact (NR rfl).elim
      | cons r R =>
        let P := 4^A.length
        let k := agedNextDigit (A.length+1) w
        let j := 4*(slope-k)
        let v := slope*4^(A.length+1)+1
        let d := (4*k)*P
        let w' := w-d
        let S := clockSweep (4*d) (r::R)
        let A' := sweepOlderPrefix (4*k) A
        have B0 : ClockBudget slope (c::(A++v::r::R)) := BV
        have Cpar : c%2=1 := by cases A <;> exact B0.1
        have Csize : slope+1≤c := by cases A <;> exact B0.2.1
        have Cbud : ClockBudget (4*slope) (A++v::r::R) := by cases A <;> exact B0.2.2
        let b := (c-5)/2
        have Cc : c=2*b+5 := by dsimp [b]; omega
        obtain ⟨K0,W0⟩ := postPeelNextDigitBound (A.length+1) w
        have K : k≤3 := K0
        have EP : 4^(A.length+1)=4*P := by rw [Nat.pow_succ,Nat.mul_comm]
        have ED : k*4^(A.length+1)=d := by rw [EP]; dsimp [d]; ac_rfl
        have W : d+1≤w := by have G := W0 Ow; rwa [ED] at G
        have Bk : ClockBudget (4*k) (A++w::r::R) :=
          clockBudgetReplaceMiddle (4*k) v w A (r::R) (by simp)
            (clockBudgetMono (by omega) _ Cbud) Ow W
        have HO : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed ((2*b+5)::(A++w::r::R))⟩ := by
          simpa only [List.cons_append,←Cc] using H
        have HC := postPeelTallDescendList a b k (A++w::r::R) T K Bk HO
        have Lr : (A++w::r::R).length-1=A.length+(r::R).length := by simp [Nat.add_comm,Nat.add_left_comm]
        rw [Lr,postPeelClockSweepMiddle] at HC
        let n' := n+(k*coreCount (A.length+(r::R).length)+tallChildOffset k)
        change MacroAt n'
            ⟨.mBR,(.O,2)::(.W,2*b+3-k+2)::tallChildSuffix a T k,oddRelayFeed (A'++w'::S)⟩ at HC
        have EJ : 4*k+j=4*slope := by dsimp [j]; omega
        have BS := clockBudgetSweep (4*k) j (A++v::r::R) (by omega)
          (by rwa [EJ])
        rw [postPeelClockSweepMiddle] at BS
        change ClockBudget j (A'++(v-d)::S) at BS
        have LS : S.length=(r::R).length := clockSweep_length _ _
        have LA : A'.length=A.length := postPeelSweepOlderLength _ _
        have NS : S≠[] := by intro HS; rw [HS,List.length_nil,List.length_cons] at LS; omega
        have JE : j%2=0 := by dsimp [j]; omega
        have JS : slope≤j := by dsimp [j]; omega
        have BJ : ClockBudget j (A'++(j*4^A'.length+1)::S) := by
          have EQ : v-d=j*4^A'.length+1 := by
            dsimp only [v,d]
            rw [EP,LA,show slope*(4*P)=(4*slope)*P by ac_rfl,←EJ,Nat.add_mul]
            change (4*k*P+j*P)+1-4*k*P=j*P+1
            omega
          rwa [EQ] at BS
        have Onew : w'%2=1 := by
          have D0 : d%2=0 := by dsimp [d]; rw [Nat.mul_assoc]; omega
          dsimp only [w']
          omega
        have LA' : l≤A'.length := by rw [LA]; simp only [List.length_cons] at L; omega
        obtain ⟨_,Cstrong,Bstrong⟩ := BE
        have EStrong : 4*slope-4*k=j := by dsimp [j]; omega
        have BS' : h452UniformDeposit j e A' := by
          rw [←EStrong]
          exact h452UniformSpend (4*slope) (4*k) e A (by omega) Bstrong (by omega)
        obtain ⟨t,f,wf,F,Q,U,T0,LF,LQ,Of,JF,EF,PF,HF,BF,NW,RS,DF,LFd,LFSource,BFD,BRx,Rf⟩ :=
          ih (n:=n') (a:=2*b+3-k) (w:=w') (slope:=j) (e:=e) (A:=A') (R:=S)
            (T:=tallChildSuffix a T k) LA' NS Onew (by omega) JE BJ BS' HC
        have E : agedTallDigits (c::A).length w=
            (k::(agedTallDigits A.length w').1,(agedTallDigits A.length w').2) := by
          change agedTallDigits (A.length+1) w=_
          have G : agedTallDigits (A.length+1) w =
            ((agedNextDigit (A.length+1) w)::(agedTallDigits A.length (w-k*4^(A.length+1))).1,
              (agedTallDigits A.length (w-k*4^(A.length+1))).2) := rfl
          rw [G,ED]
        have Ppar : (2*b+3-k)%2=(3-k)%2 := by omega
        dsimp only at JF EF PF BF DF BFD BRx ⊢
        rw [E]
        simp only [List.take_succ_cons,List.drop_succ_cons,List.foldl_cons]
        rw [Ppar,LA] at PF
        rw [LA] at JF EF BF DF LFd LFSource BFD BRx
        refine ⟨t,f,wf,F,Q,U,?_,?_,LQ.trans LS,Of,Nat.le_trans JS JF,EF,PF,?_,BF,?_,?_,DF,?_,?_,?_,?_,Rf⟩
        · dsimp [n'] at T0
          omega
        · rw [LA] at LF
          simp only [List.length_cons]
          omega
        · exact Or.inr ⟨by rcases HF with ⟨G,_⟩|⟨G,_⟩ <;> omega,by omega⟩
        · dsimp [w'] at NW
          omega
        · rw [RS,show S=clockSweep (4*d) (r::R) from rfl,clockSweep_add]
          have Wsum : 4*d+4*(w'-wf)=4*(w-wf) := by
            dsimp [w'] at NW ⊢
            omega
          rw [Wsum]
        · exact .cons b (Cc ▸ Cstrong) LFd
        · rw [Cc]
          exact .cons b LFSource
        · exact BFD
        · rw [BRx,show A'=sweepOlderPrefix (4*k) A from rfl,h452SweepOlderPrefixDrop,h452SweepOlderPrefixAdd]
          let v := ((agedTallDigits A.length w').1.take l).foldl (fun j k => 4*(j-k)) j
          have LV : v≤j*4^l := h452LoadedDigitBillTakeLe j l (agedTallDigits A.length w').1
          have EQ : (4*k)*4^l+j*4^l=slope*4^(l+1) := by
            rw [←Nat.add_mul,EJ,Nat.pow_succ]
            ac_rfl
          have Bill : (4*k)*4^l+(j*4^l-v)=slope*4^(l+1)-v := by omega
          exact congrArg (fun debit => sweepOlderPrefix debit (A.drop l)) Bill

#print axioms bH452MarkedPrefixWithInputLedger
end BB6.H452
