section
set_option linter.unusedSimpArgs false
/-- Preserve an explicit marked deficit through the startup,
using the virtual healthy vector only as a guard for its peers. -/
theorem h452NormalizeStartupProtected (d : Nat) (A R : List Nat) (De : d%2=0)
    (N : R≠[])
    (B : h452NormalizeTallHealth (d+64) (A++((d+64)*4^A.length+9)::R)) :
    ClockBudget d (A++((d+64)*4^A.length-25)::R) ∧
    ∃ U V : List Nat, U.length=A.length ∧ V.length=R.length ∧
      clockSweep d (A++((d+64)*4^A.length-25)::R)=U++(64*4^U.length-25)::V ∧
      h452NormalizeTallHealth 64 (U++(64*4^U.length+9)::V) := by
  cases R with
  | nil => exact (N rfl).elim
  | cons q R =>
    let k := (4:Nat)^A.length
    let T := q::R
    let w := (d+64)*k-25
    let v := (d+64)*k+9
    let U := sweepOlderPrefix d A
    let V := clockSweep (4*(d*k)) T
    have Hk : 1≤k := Nat.pow_pos (by decide)
    have E : (d+64)*k=d*k+64*k := Nat.add_mul _ _ _
    have WV : w-d*k=64*k-25 := by dsimp only [w]; rw [E]; omega
    have VV : v-d*k=64*k+9 := by dsimp only [v]; rw [E]; omega
    have W0 : d*k+1≤w := by dsimp only [w]; rw [E]; omega
    have W1 : w%2=1 := by
      have Q : ((d+64)*k)%2=0 := by rw [Nat.mul_mod]; simp [Nat.add_mod,De]
      dsimp only [w]
      omega
    have C := h452NormalizeHealthToBudget (d+64) d (A++v::T) (by omega) B
    have D := clockBudgetReplaceMiddle d v w A T N C W1 W0
    have M := h452NormalizeHealthSpend d 64 (A++v::T) De B
    rw [postPeelClockSweepMiddle,VV] at M
    have E0 : clockSweep d (A++w::T)=U++(64*k-25)::V := by
      rw [postPeelClockSweepMiddle,WV]
    have L := postPeelSweepOlderLength d A
    change U.length=A.length at L
    refine ⟨D,U,V,L,clockSweep_length _ _,?_,?_⟩
    · simpa only [L] using E0
    · simpa only [L] using M
#print axioms h452NormalizeStartupProtected
end
section
set_option linter.unusedSimpArgs false
def h452NormalizeStartupTail (l1 l3 l5 l7 l9 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 r27 r29 : Nat) (T : List (TokL × Nat)) :=
  (.Z,0)::(.W,2*r23+4285825624)::(.Z,0)::(.W,2*r21+4292681878)::(.Z,0)::(.W,2*r19+4294395941)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*r17+4294824455)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*r15+4294931584)::(.Z,0)::(.W,2*r13+4294958368)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*r11+4294965062)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*r9+4294966736)::(.Z,0)::(.W,2*r7+4294967156)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*r5+4294967259)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*r3+4294967285)::(.O,1)::(.W,2*l1+4294967293)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*l3+4294967293)::(.O,1)::(.W,2*l5+4294967296)::(.Z,0)::(.W,2*l7+4294967295)::(.O,0)::(.W,2*l9+4294967296)::T

/-- Connect the exact finite startup to the long marked descent.
The named healthy vector is a hypothesis on the incoming pre-donor
ancestry, not an assumption that the authentic run reaches it. -/
theorem bH452NormalizeStartupToFour {n : Nat} (l1 l3 l5 l7 l9 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 r27 r29 : Nat)
    (T : List (TokL × Nat)) (A R : List Nat)
    (LR : 2≤R.length)
    (G : h452NormalizeTallHealth (2340267456+64) (A++((2340267456+64)*4^A.length+9)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*l1+4294967295)::(.O,1)::(.W,2*l3+4294967295)::(.O,1)::(.W,2*l5+4294967296)::(.Z,0)::(.W,2*l7+4294967295)::(.O,0)::(.W,2*l9+4294967296)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*r3+4294967295)::(.O,1)::(.W,2*r5+4294967295)::(.O,1)::(.W,2*r7+4294967295)::(.O,1)::(.W,2*r9+4294967295)::(.O,1)::(.W,2*r11+4294967295)::(.O,1)::(.W,2*r13+4294967295)::(.O,1)::(.W,2*r15+4294967295)::(.O,1)::(.W,2*r17+4294967295)::(.O,1)::(.W,2*r19+4294967295)::(.O,1)::(.W,2*r21+4294967295)::(.O,1)::(.W,2*r23+4294967295)::(.O,1)::(.W,2*r25+4294967295)::(.O,1)::(.W,2*r27+4294967295)::(.O,1)::(.W,2*r29+4294967295)::(corePack (clockSweep 0 (A++((2340267456+64)*4^A.length-25)::R)))⟩) :
    ∃ (t x y p r : Nat) (U : List (TokL × Nat)) (S : List Nat),
      t+11*A.length+72*4^(R.length+2)=72*4^(R.length+2+A.length) ∧
      S.length+1=R.length ∧ S≠[] ∧
      MacroAt (n+h452NormalizeStartupTime (A++((2340267456+64)*4^A.length-25)::R)+
        t+2*coreCount (S.length+2)+coreCount (S.length+1)+coreCount S.length+59)
        ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+14)::(.Z,0)::(.W,2*x+7)::
          (.O,1)::(.W,0)::(.Z,0)::(.W,2*y+6)::(.Z,0)::(.W,0)::U,
          (.Z,0)::(.O,0)::(.W,2*r+7)::corePack (clockSweep 592 S)⟩ := by
  let W := A++((2340267456+64)*4^A.length-25)::R
  have NR : R≠[] := by intro E; simp [E] at LR
  obtain ⟨B,A',R',LA,LQ,EP,VP⟩ := h452NormalizeStartupProtected 2340267456 A R (by decide) NR G
  let a := r27+2074350285
  let b := r25+2129200304
  let p := 2*r29+3709900431
  let L' := h452NormalizeStartupTail l1 l3 l5 l7 l9 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 r27 r29 T
  have HA : 1≤a := by dsimp [a]; omega
  have PP : h452NormalizeTallHealth 16 ((p::A')++(16*4^((p::A').length)+9)::R') := by
    have EX : 16*4^((p::A').length)=64*4^A'.length := by
      simp only [List.length_cons,Nat.pow_succ]
      omega
    rw [EX]
    cases A' <;> exact ⟨by dsimp [p]; omega,by dsimp [p]; omega,VP⟩
  have LR' : 2≤R'.length := LQ.symm ▸ LR
  have ST := bH452NormalizeStartup l1 l3 l5 l7 l9 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 r27 r29 T W B H
  have C : MacroAt (n+h452NormalizeStartupTime W) 
      ⟨.mBR,h452NormalizeTallFrame a b L',oddRelayFeed ((p::A')++(16*4^((p::A').length)-25)::R')⟩ := by
    have AX : 16*4^((p::A').length)=64*4^A'.length := by
      simp only [List.length_cons,Nat.pow_succ]
      omega
    simpa only [h452NormalizeTallFrame,h452NormalizeStartupTail,h452NormalizeStartupResult,
      a,b,p,L',W,AX,EP,oddRelayFeed,List.cons_append,Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd] using ST
  have Z := bH452NormalizeTallRunToFour A.length a b (p::A') R' L'
    (by simp only [List.length_cons,LA]) LR' HA PP C
  simpa only [LQ,W] using Z
#print axioms bH452NormalizeStartupToFour
end
section
set_option linter.unusedSimpArgs false
/-- New right words are written in this order; the tape stores
them in reverse order, with weighted ageing. -/
def h452NormalizeStripWrites : Nat → Nat → List Nat → List Nat
  | _,_,[] => []
  | a,b,c::S => (2*a+3)::h452NormalizeStripWrites b c S

def h452NormalizeAge (i : Nat) : List Nat → List Nat
  | [] => []
  | h::R => (h-postPeelO2Reserve i)::h452NormalizeAge (i+1) R

private theorem h452NormalizeAgeAppend (i : Nat) (A R : List Nat) :
    h452NormalizeAge i (A++R)=h452NormalizeAge i A++h452NormalizeAge (i+A.length) R := by
  induction A generalizing i with
  | nil => simp [h452NormalizeAge]
  | cons h A ih =>
    simp only [List.cons_append,h452NormalizeAge,ih,List.length_cons]
    rw [show i+1+A.length=i+(A.length+1) by omega]

private theorem h452NormalizeStripWritesLength (a b : Nat) (W : List Nat) :
    (h452NormalizeStripWrites a b W).length=W.length := by
  induction W generalizing a b with
  | nil => rfl
  | cons c W ih => simp only [h452NormalizeStripWrites,List.length_cons,ih]

theorem h452NormalizeStripVector (a b : Nat) (W R : List Nat) (NR : R≠[]) :
    let (_,_,V,_) := h452NormalizeStripResult a b W R
    V=h452NormalizeAge 0 (h452NormalizeStripWrites a b W).reverse++
      clockSweep (postPeelO2Reserve W.length) R := by
  induction W generalizing a b R with
  | nil => exact (h452NormalizeClockSweepZero R).symm
  | cons c W ih =>
    let S := (2*a+3)::clockSweep 6 R
    have I := ih b c S (by simp [S])
    cases E : h452NormalizeStripResult b c W S with
    | mk x P =>
      rcases P with ⟨y,V,t⟩
      rw [E] at I
      have E2 : clockSweep (postPeelO2Reserve W.length) S =
          (2*a+3-postPeelO2Reserve W.length)::clockSweep (postPeelO2Reserve (c::W).length) R := by
        cases Z : clockSweep 6 R with
        | nil =>
          have Q := clockSweep_length 6 R
          rw [Z] at Q
          exact (NR (List.length_eq_zero_iff.mp Q.symm)).elim
        | cons h T =>
          change clockSweep (postPeelO2Reserve W.length) ((2*a+3)::clockSweep 6 R)=_
          rw [Z]
          change (2*a+3-postPeelO2Reserve W.length)::clockSweep (4*postPeelO2Reserve W.length) (h::T)=_
          rw [←Z,clockSweep_add]
          rfl
      rw [E2] at I
      change (let (_,_,V,_) := h452NormalizeStripResult b c W S;
        V=h452NormalizeAge 0 (h452NormalizeStripWrites a b (c::W)).reverse++
          clockSweep (postPeelO2Reserve (c::W).length) R)
      rw [E]
      simpa only [h452NormalizeStripWrites,List.reverse_cons,h452NormalizeAgeAppend,
        List.length_reverse,h452NormalizeStripWritesLength,Nat.zero_add,h452NormalizeAge,
        List.append_assoc,List.cons_append,List.nil_append] using I
#print axioms h452NormalizeStripVector
end
