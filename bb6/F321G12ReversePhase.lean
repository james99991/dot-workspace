import F321HFReverseMassBudget

set_option maxHeartbeats 450000
namespace BB6.F321

private theorem hfFourModThree (n : Nat) : 4^n%3=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

private theorem hfFarRightModThree {n : Nat} {s t : Nat × Nat}
    (b : HFBlockReal (.far n) s t) : hfD t%3=hfD s%3 := by
  have E := congrArg (·%3) (hfFarBlockEdges b).2
  change (4^n*hfD s+6*n*4^n)%3=(hfD t+(4^n-1)*hfSum t)%3 at E
  have A : (6*n*4^n)%3=0 := by
    have Q : 6*n*4^n=3*((2*n)*4^n) := by rw [←Nat.mul_assoc 3 (2*n) (4^n),←Nat.mul_assoc 3 2 n]
    rw [Q,Nat.mul_mod_right]
  have F : (4^n-1)%3=0 := by
    have Q := Nat.mod_add_div (4^n) 3
    rw [hfFourModThree] at Q
    omega
  rw [Nat.add_mod (4^n*hfD s) (6*n*4^n),Nat.add_mod (hfD t) ((4^n-1)*hfSum t),
    Nat.mul_mod (4^n) (hfD s),Nat.mul_mod (4^n-1) (hfSum t),A,F,hfFourModThree] at E
  simpa using E.symm

private theorem hfMulModTransfer {a b : Nat} (k : Nat) (E : a%3=b%3) :
    (k*a)%3=(k*b)%3 := by rw [Nat.mul_mod k a,Nat.mul_mod k b,E]

/-- Every Far block preserves the shifted second modulo 3,
so only the number of High steps controls the terminal phase. -/
theorem hfReverseModThree {bs : List HFBlock} {s t : Nat × Nat}
    (R : HFReverseRun bs t s) :
    hfD t%3=(2^(hfHighTotal bs)*hfD s)%3 := by
  induction R with
  | nil => simp [hfHighTotal]
  | @cons a rest src mid dst edge trace ih =>
    cases a with
    | high n =>
      simp only [hfHighTotal,Nat.pow_add]
      rw [(hfHighBlockEdges edge).2,Nat.mul_assoc]
      exact hfMulModTransfer (2^n) ih
    | far n =>
      simp only [hfHighTotal]
      exact (hfFarRightModThree edge).trans ih

private theorem g12MiddleFirstSix {p v : Nat} (P : p%24=6) (pm : p=4*v+6) :
    v%6=0 := by omega

private theorem g12MiddleFirstEight {h p v U W : Nat} (Hr : h%32=28)
    (Ur : U%64=17) (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6) :
    v%8=6 := by omega

private theorem g12MiddlePhaseSmall {v y : Nat} (v6 : v%6=0) (v8 : v%8=6)
    (oddGap : (y-v)%2=1) (vl : v<y)
    (pol : (v=1 ∧ y=1) ∨ CounterPolarity v y) :
    v%24=6 ∧ (y+3)%3=1 := by
  unfold CounterPolarity at pol
  omega

private theorem g12MiddlePhase {h j p U W v y : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (e : 3*U+12289*W=8*2^h+60)
    (oddGap : (y-v)%2=1) (vl : v<y) (reach : CounterReach v y) :
    v%24=6 ∧ (y+3)%3=1 := by
  have P := nineG12PhaseOneMod24 hh hu pFrom e
  have Ur := nineUres hh hu
  have Hr : h%32=28 := by clear hu e pFrom; omega
  exact g12MiddlePhaseSmall (g12MiddleFirstSix P pm) (g12MiddleFirstEight Hr Ur pFrom pm)
    oddGap vl (authenticCounterPolarity reach)

private theorem hfTerminalWeightPhase {c N X : Nat}
    (phase : c=1 ∨ c=2) (X3 : X%3=1) (bridge : X%3=((c+3)*2^N)%3) :
    (c=1 ∧ N%2=0) ∨ (c=2 ∧ N%2=1) := by
  rw [bridge,Nat.mul_mod (c+3) (2^N),powerTwoModThree N] at X3
  rcases phase with rfl|rfl <;> by_cases he : N%2=0 <;> simp [he] at X3 ⊢ <;> omega

private theorem hfEvenPhaseTwoFirst4 {old : Nat} (reach : CounterReach old 2) :
    (old+2)%4=0 := by
  obtain ⟨k,q,_,P⟩ := authenticEvenSecondValuation reach (by decide)
  rw [P,Nat.pow_succ,show (4^k*4)*(2*q+1)=4*(4^k*(2*q+1)) by ac_rfl,
    Nat.mul_mod_right]

private theorem hfHighPhaseOneNotSeed {old i : Nat} {s : Nat×Nat}
    (ip : 0<i) (H : HFBlockReal (.high i) (old,1) s) :
    old≠1 := by
  obtain ⟨G,_⟩ := H
  have J := G 0 ip
  simp [highBlockGood] at J
  omega

private theorem g12FinalWeightResidues {old c N weight v y : Nat}
    (phase : (c=1 ∧ N%2=0) ∨ (c=2 ∧ N%2=1))
    (v24 : v%24=6) (X3 : (y+3)%3=1) (X8 : (y+3)%8=0)
    (mass : old+c+weight=v+y)
    (oldR : CounterReach old c) (nonSeed : c=1 → old≠1) :
    (c=1 ∧ N%2=0 ∧ (weight%8=4 ∨ weight%24=10)) ∨
    (c=2 ∧ N%2=1 ∧ weight%4=3) := by
  have y24 : y%24=13 := by omega
  rcases phase with ⟨rfl,ne⟩|⟨rfl,no⟩
  · have K := phaseOneAuthenticResidues oldR
    have sn := nonSeed rfl
    exact Or.inl ⟨rfl,ne,by omega⟩
  · have K := hfEvenPhaseTwoFirst4 oldR
    exact Or.inr ⟨rfl,no,by omega⟩

/-- All-word authentic reset congruences, independent of the
small-mass guard. For a terminal High block of length at least
three, both phase and accumulated weight are restricted. -/
theorem nineG12ReversePhaseAndWeight {h j p U W v y c i g old : Nat}
    {inner : List HFBlock} {s : Nat × Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (e : 3*U+12289*W=8*2^h+60)
    (oddGap : (y-v)%2=1) (vl : v<y) (reach : CounterReach v y)
    (oldR : CounterReach old c) (phase : c=1 ∨ c=2) (ip : 0<i)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun (.high g::inner) (v,y) s) (gmin : 3≤g) :
    let n := i+hfHighTotal (.high g::inner)
    let weight := i+(hfReverseFold (.high g::inner)).sigma
    (c=1 ∧ n%2=0 ∧ (weight%8=4 ∨ weight%24=10)) ∨
    (c=2 ∧ n%2=1 ∧ weight%4=3) := by
  let n := i+hfHighTotal (.high g::inner)
  let weight := i+(hfReverseFold (.high g::inner)).sigma
  have E := hfReverseModThree R
  have D := (hfHighBlockEdges H).2
  change hfD s=2^i*(c+3) at D
  have F : (y+3)%3=((c+3)*2^n)%3 := by
    change (y+3)%3=(2^(hfHighTotal (.high g::inner))*hfD s)%3 at E
    rw [D] at E
    rw [E]
    dsimp [n]
    rw [Nat.pow_add]
    congr 1
    ac_rfl
  obtain ⟨v24,X3⟩ := g12MiddlePhase hh hu pFrom pm e oddGap vl reach
  have ph := hfTerminalWeightPhase phase X3 F
  obtain ⟨Z,_,prod,_⟩ := hfTerminalHighLedger R
  obtain ⟨k,hk⟩ := scaleDvd (h:=g) (m:=3) gmin
  change 2^g=8*k at hk
  have X8 : (y+3)%8=0 := by
    change y+3=2^g*Z at prod
    rw [prod,hk,Nat.mul_assoc,Nat.mul_mod_right]
  have M := (hfReverseFoldSound R).1
  have A := (hfHighBlockEdges H).1
  have mass : old+c+weight=v+y := by
    unfold hfSum at M A
    change s.1+s.2+5+(hfReverseFold (.high g::inner)).sigma=v+y+5 at M
    change old+c+5+i=s.1+s.2+5 at A
    dsimp [weight]
    clear hu pFrom e R H reach oldR
    omega
  have nonSeed (c1 : c=1) : old≠1 := by subst c; exact hfHighPhaseOneNotSeed ip H
  exact g12FinalWeightResidues ph v24 X3 X8 mass oldR nonSeed

#print axioms hfReverseModThree
#print axioms nineG12ReversePhaseAndWeight
end BB6.F321
