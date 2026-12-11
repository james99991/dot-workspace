import F368ThinGate

namespace BB6.F368.WideGate
open BB6.F368.TwoSweep
open BB6.F368.ThinGate

theorem acceptList (bs : List Bool) (s : Scan) (L : Side) :
    Accepts s (pre bs L) ↔ Accepts (bs.foldl readBit s) L := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    change Accepts s (push b (pre bs L)) ↔ Accepts (bs.foldl readBit (readBit s b)) L
    exact (acceptPushIff _ _ _).trans (ih _)

theorem finitePre {L : Side} (h : FiniteSide L) : ∃ bs, L=pre bs zeroSide := by
  obtain ⟨n,h⟩ := h
  induction n generalizing L with
  | zero =>
    exact ⟨[],funext (fun i => h i (by omega))⟩
  | succ n ih =>
    obtain ⟨bs,e⟩ := ih (L:=pop L) (by intro i hi; exact h (i+1) (by omega))
    exact ⟨L 0::bs,by
      change L=push (L 0) (pre bs zeroSide)
      rw [←e]
      funext i; cases i <;> rfl⟩

abbrev DResult (center : Zip) (accept : Prop) : Prop :=
  (accept ∧ ∃ n J K, zrun n center=some (d1 J K)) ∨
  (¬accept ∧ ∃ n c, zrun n center=some c ∧ Leaves c)

theorem dscanFinite (m : Mode) (L R : Side) (hf : FiniteSide L) :
    DResult (d0 L (m.right R)) (Accepts (.start m) L) := by
  obtain ⟨bs,rfl⟩ := finitePre hf
  let final := bs.foldl readBit (.start m)
  rcases zerosResolve final with h|h
  · have H : Accepts (.start m) (pre bs zeroSide) := acceptPref (bs:=bs) ⟨9,h⟩
    exact Or.inl ⟨H,thinHitSound ((scannerExact _ _).mp H) R⟩
  · have hn : feed (bs.length+9) (.start m) (pre bs zeroSide)=.exit :=
      (feedPrefix bs (.start m) zeroSide 9).trans h
    refine Or.inr ⟨?_,thinLeaveSound (exitImpliesLeave _ _ _ hn) R⟩
    intro H
    have hh : final=.hit := (acceptZerosIff final).mp ((acceptList _ _ _).mp H)
    rw [hh,feedHit] at h
    contradiction

theorem finiteSuffix {L : Side} (h : FiniteSide L) : FiniteSide (tail3 L) := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,fun i hi => h (i+3) (by omega)⟩

/-- At the right delimiter the right tape begins with 0, not QP.
The deposited bank begins with zero. Its first packet is therefore
00b (nonthin return), 011 (D1), or 010 (push P and enter the ordinary
scanner). These three cases give the same result as starting at QP. -/
theorem wideBoot (L R : Side) (hf : FiniteSide L) (h0 : L 0=false) :
    DResult (d0 L (push false R)) (Accepts (.start .qp) L) := by
  have E : L=pre [false,L 1,L 2] (tail3 L) := by
    funext i
    cases i with
    | zero => exact h0
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i => rfl
  have T := finiteSuffix hf
  rw [E]
  cases h1 : L 1 <;> cases h2 : L 2
  · rw [acceptList]
    refine Or.inr ⟨?_,3,_,left00 _ _ _,rfl,Or.inl rfl⟩
    rintro ⟨n,h⟩
    change feed n .exit _=.hit at h
    rw [feedExit] at h
    contradiction
  · rw [acceptList]
    refine Or.inr ⟨?_,3,_,left00 _ _ _,rfl,Or.inl rfl⟩
    rintro ⟨n,h⟩
    change feed n .exit _=.hit at h
    rw [feedExit] at h
    contradiction
  · rw [acceptList]
    change DResult (d0 (pre [false,true,false] (tail3 L)) (push false R))
      (Accepts (.start .p) (tail3 L))
    rcases dscanFinite .p (tail3 L) (push false R) T with ⟨H,n,J,K,h⟩|⟨H,n,c,h,e⟩
    · exact Or.inl ⟨H,3+n,J,K,by rw [zrunAdd,left010,Option.bind_some]; exact h⟩
    · exact Or.inr ⟨H,3+n,c,by rw [zrunAdd,left010,Option.bind_some]; exact h,e⟩
  · rw [acceptList]
    exact Or.inl ⟨⟨0,rfl⟩,3,_,_,left011 _ _⟩

/-- Complete decision of the next normalized wide return, including
any directly ensuing thin episode, conditional only on the finite input. -/
theorem wideEpisode {x L R n LL RR}
    (h : RightSweep x L R n LL RR) (hl : FiniteSide L) (hp : Prefix101 R) :
    DResult (a x L R) (Accepts (.start .qp) LL) := by
  obtain ⟨vs,T,_,_,hR⟩ := rightSweepBankSpec h
  have z : R 0=true := by obtain ⟨V,rfl⟩ := hp; rfl
  obtain ⟨hf,h0,_⟩ := rightSweepProperties h hl (Or.inr z)
  have f := rightSweepSound h
  rw [hR] at f
  rcases wideBoot LL T hf h0 with ⟨H,k,J,K,j⟩|⟨H,k,c,j,e⟩
  · exact Or.inl ⟨H,n+k,J,K,by rw [zrunAdd,f,Option.bind_some]; exact j⟩
  · exact Or.inr ⟨H,n+k,c,by rw [zrunAdd,f,Option.bind_some]; exact j,e⟩

def pairDigits (x : Bool) : List Bool → List Bool
  | [] => []
  | v::vs => pairDigits v vs ++ [!x]

theorem pairPreAppend (a b : List Bool) (L : Side) :
    pairPre (a++b) L=pairPre a (pairPre b L) := by
  induction a with
  | nil => rfl
  | cons d a ih =>
    change pre [false,d] (pairPre (a++b) L)=pre [false,d] (pairPre a (pairPre b L))
    rw [ih]

theorem sweepConstruct (x : Bool) (vs : List Bool) (L T : Side) :
    ∃ n, RightSweep x L (pre (rightWords vs) (push false T)) n
       (pairPre (pairDigits x vs) L) (push false T) := by
  induction vs generalizing x L with
  | nil => exact ⟨_,RightSweep.stop _ _ _⟩
  | cons v vs ih =>
    obtain ⟨n,h⟩ := ih v (pre [false,!x] L)
    refine ⟨2+n,RightSweep.eat ?_⟩
    rw [pairDigits,pairPreAppend]
    exact h

def BankSafe (s : Scan) : Prop :=
  PairSafe s ∨ s=.one .qp ∨ s=.start .qq ∨ s=.zz .qq

theorem bankSafeStep {s : Scan} (h : BankSafe s) (b : Bool) : BankSafe (pairStep s b) := by
  rcases h with h | rfl | rfl | rfl
  · exact Or.inl (pairSafeTwo h b)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · cases b
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl trivial
  · exact Or.inl trivial

theorem bankSafeFold (bs : List Bool) (s : Scan) (h : BankSafe s) :
    BankSafe (bs.foldl pairStep s) := by
  induction bs generalizing s with
  | nil => exact h
  | cons b bs ih => exact ih _ (bankSafeStep h b)

theorem bankSafeNotHit {s : Scan} (h : BankSafe s) : s≠.hit := by
  rintro rfl
  simp [BankSafe,PairSafe] at h

theorem noBankAccept (bs : List Bool) {s : Scan} (h : BankSafe s) :
    ¬ Accepts s (pairPre bs zeroSide) := by
  rw [acceptPairPre,acceptZerosIff]
  exact bankSafeNotHit (bankSafeFold _ _ h)

/-- For a leading unpaired 1 above an arbitrarily long zero-first
pair bank, the only dangerous classifier is the pending 01 state. -/
theorem leadingSeam (bs : List Bool) {s : Scan} (h : PairSafe s) :
    Accepts s (push true (pairPre bs zeroSide)) ↔ s=.zo := by
  rw [acceptPushIff]
  constructor
  · intro j
    by_cases hz : s=.zo
    · exact hz
    · apply False.elim
      apply noBankAccept bs _ j
      cases s <;> (try (rename_i m; cases m)) <;>
        simp_all [BankSafe,PairSafe,readBit]
  · rintro rfl
    exact ⟨0,rfl⟩

theorem prefixRejectsSeam {s : Scan} (h : PairSafe s) :
    [false,true,true,true].foldl pairStep s ≠ .zo := by
  cases s <;> (try (rename_i m; cases m)) <;>
    simp_all [PairSafe,pairStep,readBit,Mode.addQ,List.foldl]

/-- Every right tail after the prefix 1010111 is allowed. At an A0
boundary with one left seam over a pair bank, the whole next episode
returns nonthin. This is a sufficient guard, not a closure theorem. -/
theorem seamPrefixSafe (v : Bool) (vs bs : List Bool) (T : Side) :
    ∃ n c,
      zrun n (a false (push true (pairPre bs zeroSide))
        (pre (rightWords (false::false::true::v::vs)) (push false T)))=some c ∧
      Leaves c := by
  let L := push true (pairPre bs zeroSide)
  let R := pre (rightWords (false::false::true::v::vs)) (push false T)
  obtain ⟨n,h⟩ := sweepConstruct false (false::false::true::v::vs) L T
  have FL : FiniteSide L := by
    have H (bits : List Bool) (b : Bool) : FiniteSide (push b (pairPre bits zeroSide)) := by
      induction bits generalizing b with
      | nil =>
        exact ⟨1,by intro i hi; cases i with | zero => omega | succ i => rfl⟩
      | cons a bits ih =>
        obtain ⟨k,hk⟩ := ih a
        refine ⟨k+2,?_⟩
        intro i hi
        cases i with
        | zero => omega
        | succ i =>
          cases i with
          | zero => omega
          | succ i => exact hk i (by omega)
    exact H bs true
  have HR : Prefix101 R := ⟨_,rfl⟩
  have N : ¬ Accepts (.start .qp) (pairPre (pairDigits false (false::false::true::v::vs)) L) := by
    rw [acceptPairPre]
    have D : pairDigits false (false::false::true::v::vs) =
        pairDigits v vs ++ [false,true,true,true] := by
      simp only [pairDigits,List.append_assoc,List.cons_append,List.nil_append]
      rfl
    rw [D,List.foldl_append]
    let s := (pairDigits v vs).foldl pairStep (.start .qp)
    have S : PairSafe s := pairSafeFold _ _ trivial
    exact fun H => (prefixRejectsSeam S) ((leadingSeam bs (pairSafeFold _ _ S)).mp H)
  rcases wideEpisode h FL HR with ⟨H,_⟩|⟨_,k,c,j,e⟩
  · exact False.elim (N H)
  · exact ⟨k,c,j,e⟩

theorem pairPreFinite (bits : List Bool) :
    FiniteSide (pairPre bits zeroSide) := by
  induction bits with
  | nil => exact ⟨0,fun _ _ => rfl⟩
  | cons b bits ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+2,?_⟩
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      cases i with
      | zero => omega
      | succ i => exact h i (by omega)

theorem depositsPairDigits (x : Bool) (vs : List Bool) (L : Side) :
    pre (deposition x vs) L=pairPre (pairDigits x vs) L := by
  induction vs generalizing x L with
  | nil => rfl
  | cons v vs ih =>
    rw [deposition,preAppend,pairDigits,pairPreAppend]
    exact ih v _

theorem finiteRightSweep (n : Nat) (x : Bool) (L R : Side)
    (fn : ∀ i≥n, R i=false) : ∃ k LL RR, RightSweep x L R k LL RR := by
  induction n using Nat.strongRecOn generalizing x L R with
  | ind n ih =>
    cases h : R 0 with
    | false =>
      have E : R=push false (pop R) := by
        funext i; cases i with | zero => exact h | succ i => rfl
      conv in RightSweep _ _ R _ _ _ => rw [E]
      exact ⟨_,_,_,RightSweep.stop _ _ _⟩
    | true =>
      have nz : 0<n := by
        by_cases H : n=0
        · have j := fn 0 (by omega)
          rw [h] at j
          contradiction
        · omega
      let S : Side := fun i => R (i+2)
      have E : R=pre [true,R 1] S := by
        funext i
        cases i with
        | zero => exact h
        | succ i => cases i <;> rfl
      obtain ⟨k,LL,RR,j⟩ := ih (n-1) (by omega) (R 1) (pre [false,!x] L) S (by
        intro i hi; exact fn (i+2) (by omega))
      conv in RightSweep _ _ R _ _ _ => rw [E]
      exact ⟨_,_,_,RightSweep.eat j⟩

/-- All wide episodes with a left pair bank return nonthin,
independent of the entire finite normalized right tape. -/
theorem widePairedSafe (x : Bool) (bs : List Bool) (R : Side)
    (fr : FiniteSide R) (pr : Prefix101 R) :
    ∃ n c, zrun n (a x (pairPre bs zeroSide) R)=some c ∧ Leaves c := by
  let L := pairPre bs zeroSide
  obtain ⟨n,fn⟩ := fr
  obtain ⟨n,LL,RR,h⟩ := finiteRightSweep n x L R fn
  obtain ⟨vs,T,_,eqL,_⟩ := rightSweepBankSpec h
  have C : ¬ Accepts (.start .qp) LL := by
    rw [eqL,depositsPairDigits,acceptPairPre]
    exact noBankAccept _ (Or.inl (pairSafeFold _ _ trivial))
  rcases wideEpisode h (pairPreFinite bs) pr with ⟨H,_⟩|⟨_,k,c,j,e⟩
  · exact False.elim (C H)
  · exact ⟨k,c,j,e⟩

#print axioms widePairedSafe
theorem leadingPairFinite (bs : List Bool) :
    FiniteSide (push true (pairPre bs zeroSide)) := by
  obtain ⟨n,h⟩ := pairPreFinite bs
  refine ⟨n+1,?_⟩
  intro i hi
  cases i with
  | zero => omega
  | succ i => exact h i (by omega)

theorem constructedSeamSafe (x : Bool) (vs bs : List Bool) (T : Side)
    (pr : Prefix101 (pre (rightWords vs) (push false T)))
    (hs : (pairDigits x vs).foldl pairStep (.start .qp) ≠ .zo) :
    ∃ n c, zrun n (a x (push true (pairPre bs zeroSide))
      (pre (rightWords vs) (push false T)))=some c ∧ Leaves c := by
  obtain ⟨n,h⟩ := sweepConstruct x vs (push true (pairPre bs zeroSide)) T
  have C : ¬ Accepts (.start .qp) (pairPre (pairDigits x vs) (push true (pairPre bs zeroSide))) := by
    rw [acceptPairPre,leadingSeam bs (pairSafeFold (pairDigits x vs) (.start .qp) trivial)]
    exact hs
  rcases wideEpisode h (leadingPairFinite bs) pr with ⟨H,_⟩|⟨_,k,c,j,e⟩
  · exact False.elim (C H)
  · exact ⟨k,c,j,e⟩

/-- A thin F exit with two preceding Q packets cannot produce a
dangerous isolated seam either. PQQ fixes the right delimiter and
the wide classifier to QP, regardless of the right tail. -/
theorem seamPQQSafe (bs : List Bool) (R : Side) :
    ∃ n c, zrun n (a false (push true (pairPre bs zeroSide))
      (P (Q (Q R))))=some c ∧ Leaves c := by
  exact constructedSeamSafe false [false,false,true] bs (pre [true,true] R) ⟨_,rfl⟩ (by decide)

theorem headOneDigitsSafe {s : Scan} (h : PairSafe s) :
    [true,false].foldl pairStep s ≠ .zo := by
  cases s <;> (try (rename_i m; cases m)) <;>
    simp_all [PairSafe,pairStep,readBit,Mode.addQ,List.foldl]

/-- At head 1 the final two deposited pair digits alone rule out
the dangerous leading seam, for all normalized finite right tapes. -/
theorem headOneSeamSafe (bs : List Bool) (R : Side)
    (fr : FiniteSide R) (pr : Prefix101 R) :
    ∃ n c, zrun n (a true (push true (pairPre bs zeroSide)) R)=some c ∧ Leaves c := by
  let L := push true (pairPre bs zeroSide)
  obtain ⟨n,fn⟩ := fr
  obtain ⟨n,LL,RR,h⟩ := finiteRightSweep n true L R fn
  obtain ⟨vs,T,hr,_,_⟩ := rightSweepBankSpec h
  obtain ⟨Z,hz⟩ := pr
  cases vs with
  | nil =>
    have H := congrFun (hr.symm.trans hz) 0
    contradiction
  | cons v vs =>
    have V : v=false := congrFun (hr.symm.trans hz) 1
    subst v
    cases vs with
    | nil =>
      have H := congrFun (hr.symm.trans hz) 2
      contradiction
    | cons v vs =>
      rw [hr]
      apply constructedSeamSafe true (false::v::vs) bs T ⟨_,rfl⟩
      have D : pairDigits true (false::v::vs) = pairDigits v vs ++ [true,false] := by
        simp only [pairDigits,List.append_assoc,List.cons_append,List.nil_append]
        rfl
      rw [D,List.foldl_append]
      exact headOneDigitsSafe (pairSafeFold _ _ trivial)

/-- Mechanism for a safe new seam: the last complete left group
pushes QP, then F0 pushes P and exposes the leading 1. This certifies
the right prefix without any assumption about older right data. -/
theorem groupThenSeam (gs : List Bool) (b : Bool) (L R : Side) :
    zrun (dropClock gs+((if b then 8 else 10)+3))
      (d0 (bank gs (pre [false,true,false,true,false,b,false,false,false,true] L)) R) =
      some (a false (push true L) (P (Q (P (drops gs R))))) := by
  rw [zrunAdd,manyThreePairs,Option.bind_some,zrunAdd]
  change (zrun (if b then 8 else 10)
    (d0 (pre [false,true,false,true,false,b] (pre [false,false,false,true] L)) (drops gs R))).bind _=_
  rw [threePairs,Option.bind_some]
  rfl

#print axioms groupThenSeam
#print axioms seamPQQSafe
#print axioms headOneSeamSafe
def preparedBad : Zip :=
  a false zeroSide (pre [true,false,true,false,true,true,true,false,false,true,false,true] zeroSide)

theorem badNextWideD1 : ∃ c, zrun 38 preparedBad=some c ∧ c.q=.d ∧ c.bit=true := by
  exact ⟨_,rfl,rfl,rfl⟩

#print axioms seamPrefixSafe
def preparedStrongerBad : Zip :=
  a false (push true zeroSide)
    (pre [true,false,true,false,true,true,true,false,true,true,true,true,true,false,true] zeroSide)

theorem strongerBadD1 : ∃ c, zrun 85 preparedStrongerBad=some c ∧ c.q=.d ∧ c.bit=true := by
  exact ⟨_,rfl,rfl,rfl⟩

#print axioms strongerBadD1
#print axioms badNextWideD1
#print axioms wideEpisode
end BB6.F368.WideGate
