import F321G12ReversePhase

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem powTwoAboveSquare (k : Nat) : (k+1)*(k+1)≤2^(2*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have step : k+1+1≤2*(k+1) := by omega
    have mul := Nat.mul_le_mul step step
    have E : 2*(k+1)*(2*(k+1))=4*((k+1)*(k+1)) := by
      calc
        _ = (2*2)*((k+1)*(k+1)) := by ac_rfl
        _ = _ := rfl
    rw [E] at mul
    have IH := Nat.mul_le_mul_left 4 ih
    have P : 2^(2*(k+1))=4*2^(2*k) := by
      rw [Nat.mul_add,Nat.pow_add,Nat.mul_one,Nat.mul_comm]
    rw [P]
    exact Nat.le_trans mul IH

private theorem powTwoAboveLinear (A B : Nat) : ∃ n, A+B*n<2^n := by
  let k := A+2*B+1
  have E := powTwoAboveSquare k
  have slope := Nat.mul_le_mul_right k (show 2*B≤k+1 by dsimp [k]; omega)
  have S : B*(2*k)≤(k+1)*k := by
    calc
      _ = (2*B)*k := by ac_rfl
      _ ≤ _ := slope
  rw [Nat.mul_add] at E
  refine ⟨2*k,?_⟩
  have K : A<k+1 := by dsimp [k]; omega
  omega

private theorem intNatAbsLeBound (x : Int) (N : Nat)
    (lo : -(N:Int)≤x) (hi : x≤(N:Int)) : x.natAbs≤N := by omega

private theorem repeatAffineDifference (δ α β σ : Int) (M D : Nat→Int)
    (mass : ∀ n, M (n+1)=M n+σ)
    (edge : ∀ n, δ*D n+β=D (n+1)+α*M (n+1)) (n : Nat) :
    (δ-1)*(D (n+1)-D n)-α*σ = D (n+2)-2*D (n+1)+D n := by
  have E := edge n
  have F := edge (n+1)
  have G := mass (n+1)
  rw [G,Int.mul_add] at F
  simp only [Int.sub_mul,Int.mul_sub,Int.one_mul] 
  grind

/-- Bounded-by-linear counter data cannot carry a nonzero expanding
error on an indefinitely repeated exact affine word. -/
theorem repeatAffineNeedsExactSlope {δ α β σ M0 : Nat} {D : Nat→Nat}
    (δ2 : 2≤δ)
    (bound : ∀ n, D n≤M0+n*σ)
    (edge : ∀ n, δ*D n+β=D (n+1)+α*(M0+(n+1)*σ)) :
    ∀ n, ((δ:Int)-1)*((D (n+1):Int)-D n)=(α:Int)*σ := by
  let mass : Nat→Int := fun n => (M0:Int)+(n:Int)*σ
  let d : Nat→Int := fun n => D n
  let e : Nat→Int := fun n => ((δ:Int)-1)*(d (n+1)-d n)-(α:Int)*σ
  have mm : ∀ n, mass (n+1)=mass n+σ := by
    intro n
    dsimp [mass]
    rw [Int.add_mul,Int.one_mul]
    omega
  have ee : ∀ n, (δ:Int)*d n+β=d (n+1)+(α:Int)*mass (n+1) := by
    intro n
    have M := congrArg (fun x : Nat => (x:Int)) (edge n)
    simpa only [d,mass,Int.natCast_add,Int.natCast_mul] using M
  have diff : ∀ n, e n=d (n+2)-2*d (n+1)+d n :=
    repeatAffineDifference δ α β σ mass d mm ee
  have advance : ∀ n, e (n+1)=(δ:Int)*e n := by
    intro n
    change ((δ:Int)-1)*(d (n+2)-d (n+1))-(α:Int)*σ=(δ:Int)*e n
    have E : d (n+2)-d (n+1)=(d (n+1)-d n)+e n := by rw [diff n]; omega
    rw [E,Int.mul_add]
    have K : ((δ:Int)-1)*(d (n+1)-d n)=(α:Int)*σ+e n := by
      have U : e n=((δ:Int)-1)*(d (n+1)-d n)-(α:Int)*σ := rfl
      omega
    rw [K,Int.sub_mul,Int.one_mul]
    omega
  have lim : ∀ n, (e n).natAbs≤4*(M0+(n+2)*σ) := by
    intro n
    rw [diff n]
    have a := bound n
    have b := bound (n+1)
    have c := bound (n+2)
    apply intNatAbsLeBound
    · dsimp [d]
      try simp only [Nat.add_mul,Int.natCast_add,Int.natCast_mul]
      try simp only [Nat.add_mul] at a b c
      rw [Int.add_mul]
      omega
    · dsimp [d]
      try simp only [Nat.add_mul,Int.natCast_add,Int.natCast_mul]
      try simp only [Nat.add_mul] at a b c
      rw [Int.add_mul]
      omega
  have power : ∀ n, (e n).natAbs=δ^n*(e 0).natAbs := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have H : ((δ:Int)).natAbs=δ := rfl
      rw [advance,Int.natAbs_mul,H,ih,Nat.pow_succ]
      ac_rfl
  have zero : e 0=0 := by
    by_cases hz : e 0=0
    · exact hz
    · have hp : 1≤(e 0).natAbs := by omega
      obtain ⟨n,M⟩ := powTwoAboveLinear (4*(M0+2*σ)) (4*σ)
      have A := Nat.pow_le_pow_left δ2 n
      have B := Nat.le_mul_of_pos_right (δ^n) hp
      have H := lim n
      rw [power] at H
      have F : 4*(M0+(n+2)*σ)=4*(M0+2*σ)+(4*σ)*n := by
        rw [Nat.add_mul]
        have R : 4*(M0+(n*σ+2*σ))=4*M0+4*(n*σ)+4*(2*σ) := by
          rw [Nat.add_assoc,Nat.mul_add,Nat.mul_add]
        rw [R,Nat.mul_add]
        ac_rfl
      rw [F] at H
      omega
  intro n
  have E : e n=0 := by
    have P := power n
    rw [zero] at P
    simpa using P
  change ((δ:Int)-1)*((D (n+1):Int)-D n)-(α:Int)*σ=0 at E
  omega

/-- Exact guarded periodic H/F path, of any word size with at least
one physical move, must have a fixed signed increment in the
shifted second counter. -/
theorem hfPeriodicNeedsExactSlope {bs : List HFBlock} {orbit : Nat→Nat×Nat}
    (npos : 0<hfLogDelta bs)
    (trace : ∀ n, HFReverseRun bs (orbit (n+1)) (orbit n)) :
    let l := hfReverseFold bs
    ∀ n, ((l.delta:Int)-1)*((hfD (orbit (n+1)):Int)-hfD (orbit n))=(l.alpha:Int)*l.sigma := by
  let l := hfReverseFold bs
  have degree : 2≤l.delta := by
    rw [hfDeltaWidth]
    exact Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) npos
  have mass : ∀ n, hfSum (orbit n)=hfSum (orbit 0)+n*l.sigma := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have M := (hfReverseFoldSound (trace n)).1
      change hfSum (orbit n)+l.sigma=hfSum (orbit (n+1)) at M
      rw [ih] at M
      rw [Nat.succ_mul]
      omega
  change ∀ n, ((l.delta:Int)-1)*((hfD (orbit (n+1)):Int)-hfD (orbit n))=(l.alpha:Int)*l.sigma
  apply repeatAffineNeedsExactSlope (α:=l.alpha) (β:=l.beta) (σ:=l.sigma)
    (M0:=hfSum (orbit 0)) (D:=fun n => hfD (orbit n)) degree
  · intro n
    rw [←mass]
    unfold hfSum hfD
    omega
  · intro n
    have V := (hfReverseFoldSound (trace n)).2
    rw [mass] at V
    exact V

private theorem noOddPhaseWithFixedDifference {a b c : Nat} {p : Int}
    (pos : 0<p)
    (same : p*((b:Int)-a)=p*((c:Int)-b))
    (p1 : b%3=(2*a)%3) (p2 : c%3=(2*b)%3) (a0 : a%3≠0) : False := by
  have E := Int.eq_of_mul_eq_mul_left (by omega : p≠0) same
  omega

/-- No authentic reset-free infinite suffix can periodically
repeat an H/F word with an odd number of High moves. -/
theorem hfPeriodicOddImpossible {bs : List HFBlock} {orbit : Nat→Nat×Nat}
    (odd : hfHighTotal bs%2=1)
    (npos : 0<hfLogDelta bs)
    (reach : CounterReach (orbit 0).1 (orbit 0).2)
    (trace : ∀ n, HFReverseRun bs (orbit (n+1)) (orbit n)) : False := by
  let p : Int := ((hfReverseFold bs).delta:Int)-1
  have degree : 2≤(hfReverseFold bs).delta := by
    rw [hfDeltaWidth]
    exact Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) npos
  have slope := hfPeriodicNeedsExactSlope npos trace
  have o1 := hfReverseModThree (trace 0)
  have o2 := hfReverseModThree (trace 1)
  rw [Nat.mul_mod, powerTwoModThree, ite_eq_right (by omega : hfHighTotal bs%2≠0)] at o1 o2
  have first : hfD (orbit 0)%3≠0 := by
    have H := authenticCounterPolarity reach
    unfold CounterPolarity hfD at *
    omega
  have pp : 0<p := by dsimp [p]; omega
  apply noOddPhaseWithFixedDifference pp ((slope 0).trans (slope 1).symm) _ _ first
  · simpa only [Nat.mul_mod 2 (hfD (orbit 0)) 3] using o1
  · simpa only [Nat.mul_mod 2 (hfD (orbit 1)) 3] using o2

#print axioms repeatAffineNeedsExactSlope
#print axioms hfPeriodicNeedsExactSlope
#print axioms hfPeriodicOddImpossible

/-- The arithmetic condition obtained without any sign assumption
on the difference: (δ−1) divides α σ for a repeatable word. -/
theorem hfPeriodicSlopeDivisibility {bs : List HFBlock} {orbit : Nat→Nat×Nat}
    (npos : 0<hfLogDelta bs)
    (trace : ∀ n, HFReverseRun bs (orbit (n+1)) (orbit n)) :
    let l := hfReverseFold bs
    (l.delta-1) ∣ l.alpha*l.sigma := by
  let l := hfReverseFold bs
  have E := congrArg Int.natAbs (hfPeriodicNeedsExactSlope npos trace 0)
  have degree : 1≤l.delta := by
    rw [hfDeltaWidth]
    exact Nat.pow_pos (by decide)
  have A : ((l.delta:Int)-1).natAbs=l.delta-1 := by omega
  change (((l.delta:Int)-1)*((hfD (orbit 1):Int)-hfD (orbit 0))).natAbs =
    ((l.alpha:Int)*l.sigma).natAbs at E
  rw [Int.natAbs_mul,Int.natAbs_mul,A] at E
  have U : (l.alpha:Int).natAbs=l.alpha := rfl
  have V : (l.sigma:Int).natAbs=l.sigma := rfl
  rw [U,V] at E
  exact ⟨_,E.symm⟩

/-- Arithmetic end of the even-width obstruction, assuming the
negative-residue orbit pairs the bits into equally large halves.
The orbit-pairing step is a separate combinatorial obligation. -/
theorem evenBalancedPrimitivePeriodImpossible {q w ones k : Nat}
    (qOdd : q%2=1) (wEven : w%2=0)
    (wpos : 0<w) (gt : w<q) (balance : 2*ones=w)
    (mass : w+2*ones=q*k) : False := by
  have kp : 0<k := by
    by_cases zero : k=0
    · simp [zero] at mass
      omega
    · omega
  have even : k%2=0 := by
    have H := congrArg (·%2) mass
    change (w+2*ones)%2=(q*k)%2 at H
    rw [Nat.mul_mod,qOdd,Nat.one_mul,Nat.mod_mod] at H
    omega
  have two : 2≤k := by omega
  have q2 := Nat.mul_le_mul_left q two
  omega

/-- Prepared inputs on this ray have an exact two-counter-move
translation. This illustrates why a non-authentic long-history
example cannot refute a blank-root invariant. -/
theorem preparedHFTranslation {n : Nat} (hp : 1≤n) :
    run 2 (4*n-2,3*n-3)=some (4*(n+1)-2,3*(n+1)-3) := by
  have H : step (4*n-2) (3*n-3)=some (n-1,6*n-3) := by
    unfold step
    rw [ite_eq_left (by omega)]
    simp only [Option.some.injEq,Prod.mk.injEq]
    omega
  have F : step (n-1) (6*n-3)=some (4*(n+1)-2,3*(n+1)-3) := by
    unfold step
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega)]
    simp only [Option.some.injEq,Prod.mk.injEq]
    omega
  simp only [run,H,F,Option.bind_some]

theorem preparedHFTranslationNotAuthentic {n : Nat} (hp : 1≤n) :
    ¬CounterReach (4*n-2) (3*n-3) := by
  intro r
  have H := authenticCounterPolarity r
  unfold CounterPolarity at H
  omega

#print axioms hfPeriodicSlopeDivisibility
#print axioms evenBalancedPrimitivePeriodImpossible
#print axioms preparedHFTranslation
#print axioms preparedHFTranslationNotAuthentic
end BB6.F321
