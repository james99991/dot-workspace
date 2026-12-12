import F321HFPeriodicBarrier

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem residueMapNodup {w : Nat} {f : Nat→Nat}
    (inj : ∀ i j, i<w → j<w → f i=f j → i=j) :
    ((List.range w).map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  simp only [List.length_map,List.length_range,List.getElem_map,List.getElem_range]
  intro i j hi hj lt E
  have K := inj i j hi hj E
  omega

private theorem residueMapBound {w q : Nat} {f : Nat→Nat}
    (inj : ∀ i j, i<w → j<w → f i=f j → i=j)
    (bounds : ∀ i, i<w → f i<q) : w≤q := by
  have H := (residueMapNodup inj).length_le_of_subset (l₂:=List.range q) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (bounds i (List.mem_range.mp hi)))
  simpa using H

private theorem residueNarrowHasOpposites {w q : Nat} {r : Nat→Nat}
    (narrow : q<2*w)
    (range : ∀ i, 0<r i ∧ r i<q)
    (inj : ∀ i j, i<w → j<w → r i=r j → i=j) :
    ∃ i j, i<w ∧ j<w ∧ r i+r j=q := by
  classical
  by_cases P : ∃ i j, i<w ∧ j<w ∧ r i+r j=q
  · exact P
  · exfalso
    let l := (List.range w).map r
    let g := (List.range w).map (fun i => q-r i)
    have nl : l.Nodup := residueMapNodup inj
    have ng : g.Nodup := residueMapNodup (by
      intro i j hi hj E
      have X := (range i).2
      have Y := (range j).2
      exact inj i j hi hj (by omega))
    have no : ∀ a ∈ l, ∀ b ∈ g, a≠b := by
      intro a ha b hb eq
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
      have X := (range j).2
      exact P ⟨i,j,List.mem_range.mp hi,List.mem_range.mp hj,by omega⟩
    have N : (l++g).Nodup := List.nodup_append.mpr ⟨nl,ng,no⟩
    have M := N.length_le_of_subset (l₂:=List.range q) (by
      intro x hx
      rcases List.mem_append.mp hx with hl|hg
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
        exact List.mem_range.mpr (range i).2
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
        have A := range i
        exact List.mem_range.mpr (by omega))
    have Q : 2*w≤q := by simpa [l,g,Nat.two_mul] using M
    omega

private def residueBit (q r : Nat) : Nat := if 2*r<q then 0 else 1

private theorem residueOppositeBit {q a b : Nat}
    (odd : q%2=1) (sum : a+b=q) : residueBit q a+residueBit q b=1 := by
  unfold residueBit
  by_cases A : 2*a<q
  · rw [ite_eq_left A,ite_eq_right (by omega)]
  · rw [ite_eq_right A,ite_eq_left (by omega)]

private theorem residueOppositeNext {q a b : Nat}
    (odd : q%2=1) (ap : 0<a) (bp : 0<b) (sum : a+b=q) :
    (2*a)%q+(2*b)%q=q := by
  by_cases A : 2*a<q
  · rw [Nat.mod_eq_of_lt A,Nat.mod_eq_sub_mod (show q≤2*b by omega),
      Nat.mod_eq_of_lt (show 2*b-q<q by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show 2*b<q by omega),
      Nat.mod_eq_sub_mod (show q≤2*a by omega),
      Nat.mod_eq_of_lt (show 2*a-q<q by omega)]
    omega

private def countFrom (f : Nat→Nat) (s : Nat) : Nat→Nat
  | 0 => 0
  | k+1 => countFrom f s k+f (s+k)

private theorem countFromShift (f : Nat→Nat) (s n : Nat) :
    countFrom f (s+1) n+f s=countFrom f s n+f (s+n) := by
  induction n with
  | zero => simp [countFrom]
  | succ n ih =>
    simp only [countFrom]
    rw [show s+1+n=s+(n+1) by omega]
    omega

private theorem countFromPeriodic (f : Nat→Nat) {w : Nat}
    (per : ∀ i, f (i+w)=f i) (s : Nat) :
    countFrom f s w=countFrom f 0 w := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have H := countFromShift f s w
    rw [per s,ih] at H
    omega

private theorem countFromPaired {f : Nat→Nat} {i j : Nat}
    (pair : ∀ t, f (i+t)+f (j+t)=1) (n : Nat) :
    countFrom f i n+countFrom f j n=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countFrom]
    have H := pair n
    omega

private theorem countFromBound {f : Nat→Nat} (bound : ∀ i, f i≤1) (s n : Nat) :
    countFrom f s n≤n := by
  induction n with
  | zero => simp [countFrom]
  | succ n ih =>
    simp only [countFrom]
    have H := bound (s+n)
    omega

private theorem qrUpper {q w ones k : Nat}
    (qOdd : q%2=1) (wEven : w%2=0) (wp : 0<w)
    (gt : w<q) (bound : ones≤w) (mass : w+2*ones=q*k) : q<2*w := by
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
  have kk : k≤2 := by
    by_cases large : 3≤k
    · have T := Nat.mul_le_mul_left q large
      omega
    · omega
  have K : k=2 := by omega
  rw [K] at mass
  omega

/-- Kernel-checked modular symmetry of a normalized even period:
a primitive doubling orbit cannot have a denominator that divides
its F321 mass cost. This expects already normalized remainders;
extracting them from a primitive code is a separate interface. -/
theorem evenDoublingOrbitCannotPayMass {w q k : Nat} {r : Nat→Nat}
    (qOdd : q%2=1) (wEven : w%2=0) (wp : 0<w)
    (range : ∀ i, 0<r i ∧ r i<q)
    (inj : ∀ i j, i<w → j<w → r i=r j → i=j)
    (per : ∀ i, r (i+w)=r i)
    (dbl : ∀ i, r (i+1)=(2*r i)%q)
    (mass : w+2*countFrom (fun i => residueBit q (r i)) 0 w=q*k) : False := by
  let f := fun i => residueBit q (r i)
  change w+2*countFrom f 0 w=q*k at mass
  have fper : ∀ i, f (i+w)=f i := by
    intro i
    simp only [f,per]
  have bound : ∀ i, f i≤1 := by
    intro i
    unfold f residueBit
    split <;> decide
  have weak := residueMapBound inj (fun i _ => (range i).2)
  have gt : w<q := by omega
  have box := qrUpper qOdd wEven wp gt (countFromBound bound 0 w) mass
  obtain ⟨i,j,_,_,eq⟩ := residueNarrowHasOpposites box range inj
  have op : ∀ n, r (i+n)+r (j+n)=q := by
    intro n
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [show i+(n+1)=i+n+1 by omega,show j+(n+1)=j+n+1 by omega,dbl,dbl]
      exact residueOppositeNext qOdd (range _).1 (range _).1 ih
  have bits : ∀ n, f (i+n)+f (j+n)=1 := by
    intro n
    exact residueOppositeBit qOdd (op n)
  have balance := countFromPaired bits w
  rw [countFromPeriodic f fper i,countFromPeriodic f fper j] at balance
  exact evenBalancedPrimitivePeriodImpossible qOdd wEven wp gt (by omega) mass

#print axioms evenDoublingOrbitCannotPayMass
end BB6.F321
