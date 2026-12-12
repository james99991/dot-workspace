import F321HFPeriodicBarrier
import F321HFReverseBits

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
private def remainderDigits (q : Nat) (r : Nat→Nat) (start : Nat) : Nat→List Bool
  | 0 => []
  | n+1 => remainderDigits q r start n ++ [decide (q≤2*r (start+n))]

private theorem remainderDigitsLength {q : Nat} {r : Nat→Nat} {s : Nat} (n : Nat) :
    (remainderDigits q r s n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [remainderDigits,ih]

private theorem remainderDigitsCount {q : Nat} {r : Nat→Nat} {s : Nat} (n : Nat) :
    (remainderDigits q r s n).count true=countFrom (fun i => residueBit q (r i)) s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [remainderDigits,countFrom,List.count_append,ih]
    by_cases H : 2*r (s+n)<q
    · have R : ¬q≤2*r (s+n) := by omega
      simp [R,residueBit,H]
    · have R : q≤2*r (s+n) := by omega
      simp [R,residueBit,H]

private theorem bitValueAppendDigit (bits : List Bool) (bit : Bool) :
    hfBitValue (bits++[bit])=2*hfBitValue bits+(if bit then 1 else 0) := by
  induction bits with
  | nil => cases bit <;> decide
  | cons b rest ih =>
    cases b
    · simpa only [List.cons_append,hfBitValue] using ih
    · simp only [List.cons_append,hfBitValue,List.length_append,List.length_cons,List.length_nil,
        Nat.pow_add,Nat.pow_one,ih,Nat.mul_add]
      rw [Nat.mul_comm (2^rest.length) 2]
      omega

private theorem residueDoubleDigit {q a : Nat} (aq : a<q) :
    q*residueBit q a+(2*a)%q=2*a := by
  unfold residueBit
  by_cases H : 2*a<q
  · rw [ite_eq_left H,Nat.mod_eq_of_lt H,Nat.mul_zero,Nat.zero_add]
  · have L : q≤2*a := by omega
    rw [ite_eq_right H,Nat.mul_one,Nat.mod_eq_sub_mod L,
      Nat.mod_eq_of_lt (by omega : 2*a-q<q)]
    omega

private theorem remainderDigitsScaled {q : Nat} {r : Nat→Nat}
    (range : ∀ i, r i<q) (dbl : ∀ i, r (i+1)=(2*r i)%q) (n : Nat) :
    q*hfBitValue (remainderDigits q r 0 n)+r n=2^n*r 0 := by
  induction n with
  | zero => simp [remainderDigits,hfBitValue]
  | succ n ih =>
    have E := residueDoubleDigit (range n)
    rw [←dbl n] at E
    rw [remainderDigits,bitValueAppendDigit,Nat.zero_add,Nat.mul_add,Nat.pow_succ]
    have B : (if decide (q≤2*r n) then 1 else 0)=residueBit q (r n) := by
      unfold residueBit
      by_cases C : 2*r n<q
      · have D : ¬q≤2*r n := by omega
        simp [C,D]
      · have D : q≤2*r n := by omega
        simp [C,D]
    rw [B]
    have Q := congrArg (fun x : Nat => 2*x) ih
    rw [Nat.mul_add] at Q
    have H : q*(2*hfBitValue (remainderDigits q r 0 n))=
        2*(q*hfBitValue (remainderDigits q r 0 n)) := by ac_rfl
    rw [H]
    have H' : (2^n*2)*r 0=2*(2^n*r 0) := by ac_rfl
    rw [H']
    omega

private theorem bitValueBelowPower (xs : List Bool) : hfBitValue xs<2^xs.length := by
  induction xs with
  | nil => decide
  | cons b rest ih =>
    cases b <;> simp only [hfBitValue,List.length_cons,Nat.pow_succ] <;> omega

private theorem bitValueInjIfSameWidth {xs ys : List Bool}
    (width : xs.length=ys.length) (value : hfBitValue xs=hfBitValue ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons h t => simp at width
  | cons a t ih =>
    cases ys with
    | nil => simp at width
    | cons b u =>
      have W : t.length=u.length := by simpa using width
      have atop := bitValueBelowPower t
      have btop := bitValueBelowPower u
      rw [←W] at btop
      cases a <;> cases b <;> simp only [hfBitValue] at value
      · rw [ih W value]
      · rw [←W] at value; omega
      · omega
      · rw [←W] at value
        have Eq : hfBitValue t=hfBitValue u := by omega
        rw [ih W Eq]

private theorem budgetFoldBits (bs : List HFBlock) (bits : List Bool) :
    let out := bs.foldl hfPrependBlockBits bits
    out.length+2*out.count true=bits.length+2*bits.count true+hfHighTotal bs+6*hfFarCount bs := by
  induction bs generalizing bits with
  | nil => simp [hfHighTotal,hfFarCount]
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    cases a with
    | high n =>
      have Z : (List.replicate n false).count true=0 := by
        rw [List.count_replicate]
        rfl
      simp only [hfPrependBlockBits,hfBlockBits,List.length_append,List.length_replicate,
        List.count_append,Z,hfHighTotal,hfFarCount]
      omega
    | far n =>
      simp only [hfPrependBlockBits,hfBlockBits,List.length_append,List.length_replicate,
        List.count_append,List.count_replicate_self,hfHighTotal,hfFarCount]
      omega

theorem hfBinaryMassExact (bs : List HFBlock) :
    (hfReverseFold bs).sigma=(hfForwardBits bs).length+2*(hfForwardBits bs).count true := by
  unfold hfForwardBits
  rw [hfSigmaExact]
  simpa using (budgetFoldBits bs []).symm

/-- Connect an exact periodic word to the normalized even doubling
obstruction when the primitive residue orbit has been established.
No finite enumeration of bitwords is used. -/
theorem hfPeriodicEvenPrimitiveResidueImpossible {bs : List HFBlock}
    {orb : Nat→Nat×Nat} {r : Nat→Nat} {q : Nat}
    (npos : 0<hfLogDelta bs)
    (_trace : ∀ n, HFReverseRun bs (orb (n+1)) (orb n))
    (qOdd : q%2=1)
    (even : (hfForwardBits bs).length%2=0)
    (range : ∀ i, 0<r i ∧ r i<q)
    (inj : ∀ i j, i<(hfForwardBits bs).length → j<(hfForwardBits bs).length → r i=r j → i=j)
    (per : ∀ i, r (i+(hfForwardBits bs).length)=r i)
    (dbl : ∀ i, r (i+1)=(2*r i)%q)
    (frac : q*(hfReverseFold bs).alpha = r 0*((hfReverseFold bs).delta-1))
    (pay : q ∣ (hfReverseFold bs).sigma) : False := by
  let w := (hfForwardBits bs).length
  have wp : 0<w := by
    have Eq := (hfReverseBitsExact bs).2
    have Dz := hfDeltaWidth bs
    by_cases zero : w=0
    · change (hfReverseFold bs).delta=2^w at Eq
      rw [zero] at Eq
      have pos : 2≤(hfReverseFold bs).delta := by
        rw [Dz]
        exact Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) npos
      omega
    · omega
  have plate : r w=r 0 := by simpa [w] using per 0
  have R := remainderDigitsScaled (fun i => (range i).2) dbl w
  rw [plate] at R
  rw [(hfReverseBitsExact bs).2] at frac
  change q*(hfReverseFold bs).alpha=r 0*(2^w-1) at frac
  have ex : 1≤2^w := Nat.pow_pos (by decide)
  have diff : r 0*(2^w-1)+r 0=r 0*2^w := by
    have dd := Nat.sub_add_cancel ex
    conv => lhs; rhs; rw [←Nat.mul_one (r 0)]
    rw [←Nat.mul_add,dd]
  have C : q*(hfReverseFold bs).alpha+r 0=2^w*r 0 := by
    rw [frac,diff,Nat.mul_comm]
  have val := Nat.mul_left_cancel (show 0<q by omega)
    (Nat.add_right_cancel (R.trans C.symm))
  rw [(hfReverseBitsExact bs).1] at val
  have N : remainderDigits q r 0 w=hfForwardBits bs :=
    bitValueInjIfSameWidth (remainderDigitsLength _) val
  have weight := hfBinaryMassExact bs
  rw [←N,remainderDigitsLength,remainderDigitsCount] at weight
  obtain ⟨k,K⟩ := pay
  exact evenDoublingOrbitCannotPayMass qOdd even wp range inj per dbl (weight.symm.trans K)

#print axioms hfBinaryMassExact
#print axioms hfPeriodicEvenPrimitiveResidueImpossible
def doublingRemainder (q N i : Nat) : Nat := (2^i*N)%q

private theorem doublingRemainderNext {q N : Nat} (i : Nat) :
    doublingRemainder q N (i+1)=(2*doublingRemainder q N i)%q := by
  unfold doublingRemainder
  rw [Nat.pow_succ]
  have E : 2^i*2*N=2*(2^i*N) := by ac_rfl
  rw [E,Nat.mul_mod 2 (2^i*N) q,Nat.mul_mod 2 ((2^i*N)%q) q,Nat.mod_mod]

private theorem doublingRemainderPeriod {q N w : Nat} (_q1 : 1<q)
    (per : 2^w%q=1) (i : Nat) :
    doublingRemainder q N (i+w)=doublingRemainder q N i := by
  unfold doublingRemainder
  rw [Nat.pow_add]
  have E : 2^i*2^w*N=2^w*(2^i*N) := by ac_rfl
  rw [E,Nat.mul_mod,per,Nat.one_mul,Nat.mod_mod]

private theorem doublingRemainderRange {q N : Nat} (odd : q%2=1)
    (Np : 0<N) (Nq : N<q) (i : Nat) :
    0<doublingRemainder q N i ∧ doublingRemainder q N i<q := by
  induction i with
  | zero =>
    unfold doublingRemainder
    simp only [Nat.pow_zero,Nat.one_mul,Nat.mod_eq_of_lt Nq]
    exact ⟨Np,Nq⟩
  | succ i ih =>
    rw [doublingRemainderNext]
    by_cases C : 2*doublingRemainder q N i<q
    · rw [Nat.mod_eq_of_lt C]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : q≤2*doublingRemainder q N i),
        Nat.mod_eq_of_lt (by omega : 2*doublingRemainder q N i-q<q)]
      omega

private theorem doublingRemainderShift {q N a b : Nat}
    (eq : doublingRemainder q N a=doublingRemainder q N b) (i : Nat) :
    doublingRemainder q N (a+i)=doublingRemainder q N (b+i) := by
  induction i with
  | zero => exact eq
  | succ k ih =>
    rw [show a+(k+1)=a+k+1 by omega,show b+(k+1)=b+k+1 by omega,
      doublingRemainderNext,doublingRemainderNext,ih]

private theorem doublingRemainderPrimitive {q N w : Nat}
    (_Np : 0<N) (Nq : N<q)
    (per : ∀ i, doublingRemainder q N (i+w)=doublingRemainder q N i)
    (first : ∀ d, 0<d → d<w → doublingRemainder q N d≠N) :
    ∀ i j, i<w → j<w → doublingRemainder q N i=doublingRemainder q N j → i=j := by
  have root : doublingRemainder q N 0=N := by
    unfold doublingRemainder
    simp [Nat.mod_eq_of_lt Nq]
  have lt {i j : Nat} (L : i<j) (J : j<w)
      (Eq : doublingRemainder q N i=doublingRemainder q N j) : False := by
    have H := doublingRemainderShift Eq (w-i)
    rw [show i+(w-i)=w by omega,show j+(w-i)=(j-i)+w by omega] at H
    have T : doublingRemainder q N w=N := by simpa [root] using per 0
    rw [T,per] at H
    exact first (j-i) (by omega) (by omega) H.symm
  intro i j I J eq
  rcases Nat.lt_trichotomy i j with A|A|A
  · exact False.elim (lt A J eq)
  · exact A
  · exact False.elim (lt A I eq.symm)

private theorem normalizedSlopePays {p a q N σ : Nat}
    (pp : 0<p) (frac : q*a=N*p)
    (cn : Nat.Coprime q N) (paid : p ∣ a*σ) : q ∣ σ := by
  obtain ⟨k,K⟩ := paid
  have E : p*(q*k)=p*(N*σ) := by
    calc
      _ = q*(p*k) := by ac_rfl
      _ = q*(a*σ) := by rw [←K]
      _ = (q*a)*σ := by ac_rfl
      _ = p*(N*σ) := by rw [frac]; ac_rfl
  exact cn.dvd_of_dvd_mul_left ⟨k,(Nat.mul_left_cancel pp E).symm⟩

/-- An authentic repeating word with primitive code is impossible
if its normalized binary slope has no earlier remainder return.
The normalization here is numeric; reducing an arbitrary repeated
word to its shortest binary-and-macro period remains separate. -/
theorem hfPeriodicEvenPrimitiveCodeImpossible {bs : List HFBlock} {orb : Nat→Nat×Nat}
    {q N : Nat}
    (npos : 0<hfLogDelta bs) (trace : ∀ n, HFReverseRun bs (orb (n+1)) (orb n))
    (even : (hfForwardBits bs).length%2=0)
    (qOdd : q%2=1) (Np : 0<N) (Nq : N<q) (cn : Nat.Coprime q N)
    (frac : q*(hfReverseFold bs).alpha=N*((hfReverseFold bs).delta-1))
    (wrap : 2^(hfForwardBits bs).length%q=1)
    (primitive : ∀ d, 0<d → d<(hfForwardBits bs).length → doublingRemainder q N d≠N) :
    False := by
  let r := doublingRemainder q N
  have per := doublingRemainderPeriod (N:=N) (by omega : 1<q) wrap
  have inject := doublingRemainderPrimitive Np Nq per primitive
  have root : r 0=N := by dsimp [r,doublingRemainder]; simp [Nat.mod_eq_of_lt Nq]
  have δ2 : 2≤(hfReverseFold bs).delta := by
    rw [hfDeltaWidth]
    exact Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) npos
  have pay := normalizedSlopePays (by omega : 0<(hfReverseFold bs).delta-1)
    frac cn (hfPeriodicSlopeDivisibility npos trace)
  rw [←root] at frac
  exact hfPeriodicEvenPrimitiveResidueImpossible npos trace qOdd even
    (doublingRemainderRange qOdd Np Nq) inject per doublingRemainderNext frac pay

#print axioms hfPeriodicEvenPrimitiveCodeImpossible
private theorem periodValueMixed {xs : List Bool}
    (ones : true∈xs) (zeros : false∈xs) :
    0<hfBitValue xs ∧ hfBitValue xs<2^xs.length-1 := by
  constructor
  · clear zeros
    induction xs with
    | nil => simp at ones
    | cons b rest ih =>
      cases b
      · simp only [List.mem_cons,Bool.true_eq_false,false_or] at ones
        exact ih ones
      · simp only [hfBitValue]
        have P : 0<2^rest.length := Nat.pow_pos (by decide)
        omega
  · clear ones
    induction xs with
    | nil => simp at zeros
    | cons b rest ih =>
      cases b
      · simp only [hfBitValue,List.length_cons,Nat.pow_succ]
        have P := bitValueBelowPower rest
        omega
      · simp only [List.mem_cons,Bool.false_eq_true,false_or] at zeros
        have L := ih zeros
        simp only [hfBitValue,List.length_cons,Nat.pow_succ]
        omega

/-- All primitive mixed F321 periods, with normalization implicit.
Only the reduction of an arbitrary repeated word to this primitive
code is not yet a theorem in this module. -/
theorem hfPeriodicPrimitiveMixedImpossible {bs : List HFBlock} {orb : Nat→Nat×Nat}
    (npos : 0<hfLogDelta bs) (trace : ∀ n, HFReverseRun bs (orb (n+1)) (orb n))
    (reach : CounterReach (orb 0).1 (orb 0).2)
    (ones : true∈hfForwardBits bs) (zeros : false∈hfForwardBits bs)
    (primitive :
      let p := (hfReverseFold bs).delta-1
      let a := (hfReverseFold bs).alpha
      let g := p.gcd a
      ∀ d, 0<d → d<(hfForwardBits bs).length → doublingRemainder (p/g) (a/g) d≠a/g) :
    False := by
  by_cases even : (hfForwardBits bs).length%2=0
  · let p := (hfReverseFold bs).delta-1
    let a := (hfReverseFold bs).alpha
    let g := p.gcd a
    let q := p/g
    let N := a/g
    obtain ⟨ap,lt⟩ := periodValueMixed ones zeros
    have dt := (hfReverseBitsExact bs).2
    have at' := (hfReverseBitsExact bs).1
    have a0 : 0<a := by rw [show a=(hfReverseFold bs).alpha from rfl,at']; exact ap
    have al : a<p := by change (hfReverseFold bs).alpha<(hfReverseFold bs).delta-1; rwa [at',dt]
    have pp : 0<p := by omega
    have gp : 0<g := Nat.gcd_pos_of_pos_left a pp
    have pg : q*g=p := Nat.div_mul_cancel (Nat.gcd_dvd_left p a)
    have ag : N*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_right p a)
    have cn : Nat.Coprime q N := Nat.coprime_div_gcd_div_gcd gp
    have N0 : 0<N := Nat.pos_of_ne_zero (fun Z => by
      rw [Z,Nat.zero_mul] at ag
      exact (Nat.ne_of_gt a0) ag.symm)
    have Nq : N<q := by
      by_cases no : q≤N
      · have P := Nat.mul_le_mul_right g no
        rw [pg,ag] at P
        omega
      · exact Nat.lt_of_not_ge no
    have widthPos : 0<(hfForwardBits bs).length := by
      have W := List.length_pos_iff.mpr (List.ne_nil_of_mem ones)
      exact W
    have factor : 2^(hfForwardBits bs).length=q*g+1 := by
      rw [pg]
      change 2^(hfForwardBits bs).length=(hfReverseFold bs).delta-1+1
      rw [dt,Nat.sub_add_cancel (Nat.pow_pos (by decide))]
    have qOdd : q%2=1 := by
      have e : 2^(hfForwardBits bs).length%2=0 := by
        have P : (hfForwardBits bs).length=(hfForwardBits bs).length-1+1 := by omega
        conv => lhs; lhs; rw [P]
        rw [Nat.pow_succ,Nat.mul_mod_left]
      rw [factor,Nat.add_mod,Nat.mul_mod] at e
      rcases Nat.mod_two_eq_zero_or_one q with O|O
      · simp [O] at e
      · exact O
    have wrap : 2^(hfForwardBits bs).length%q=1 := by
      have q1 : 1<q := Nat.lt_of_le_of_lt N0 Nq
      rw [factor,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt q1]
    have frac : q*a=N*p := by
      calc
        q*a = q*(N*g) := by rw [ag]
        _ = N*(q*g) := by ac_rfl
        _ = N*p := by rw [pg]
    exact hfPeriodicEvenPrimitiveCodeImpossible npos trace even qOdd N0 Nq cn frac wrap primitive
  · have m := hfBinaryMassExact bs
    have n := hfSigmaExact bs
    exact hfPeriodicOddImpossible (by omega) npos reach trace

#print axioms hfPeriodicPrimitiveMixedImpossible
private theorem periodLeastPositiveInBound (P : Nat→Prop) (w : Nat)
    (has : ∃ m, 0<m ∧ m≤w ∧ P m) :
    ∃ m, 0<m ∧ m≤w ∧ P m ∧ ∀ j, 0<j → j<m → ¬P j := by
  classical
  induction w with
  | zero =>
    obtain ⟨m,mp,mb,_⟩ := has
    omega
  | succ w ih =>
    by_cases earlier : ∃ m, 0<m ∧ m≤w ∧ P m
    · obtain ⟨m,mp,mb,p,h⟩ := ih earlier
      exact ⟨m,mp,by omega,p,h⟩
    · obtain ⟨m,mp,mb,p⟩ := has
      refine ⟨m,mp,mb,p,?_⟩
      intro j jp jb J
      exact earlier ⟨j,jp,by omega,J⟩

private theorem residuePeriodMultiple {r : Nat→Nat} {m : Nat}
    (per : ∀ i, r (i+m)=r i) (i k : Nat) : r (i+k*m)=r i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,per,ih]

/-- Every positive return of the rational binary remainder is
a multiple of its least positive return. At that return the
period of all subsequent remainders is checked, not assumed. -/
theorem doublingRemainderLeastDivides {q N w : Nat}
    (wp : 0<w) (root : doublingRemainder q N w=doublingRemainder q N 0) :
    ∃ m k, 0<m ∧ 0<k ∧ w=k*m ∧
      (∀ i, doublingRemainder q N (i+m)=doublingRemainder q N i) ∧
      (∀ j, 0<j → j<m → doublingRemainder q N j≠doublingRemainder q N 0) := by
  let r := doublingRemainder q N
  obtain ⟨m,mp,mw,back,least⟩ :=
    periodLeastPositiveInBound (fun j => r j=r 0) w ⟨w,wp,by omega,root⟩
  have per : ∀ i, r (i+m)=r i := by
    intro i
    have H := doublingRemainderShift back i
    change r (m+i)=r (0+i) at H
    simpa [Nat.add_comm] using H
  have E := Nat.mod_add_div w m
  have F : w=w%m+(w/m)*m := by rw [Nat.mul_comm]; exact E.symm
  have e : r (w%m)=r 0 := by
    calc
      _ = r (w%m+(w/m)*m) := (residuePeriodMultiple per (w%m) (w/m)).symm
      _ = r w := by rw [←F]
      _ = r 0 := root
  have rem : w%m=0 := by
    by_cases zero : w%m=0
    · exact zero
    · exact False.elim (least _ (Nat.pos_of_ne_zero zero) (Nat.mod_lt _ mp) e)
  rw [rem,Nat.zero_add] at F
  have kp : 0<w/m := Nat.div_pos mw mp
  exact ⟨m,w/m,mp,kp,F,per,least⟩

private theorem remainderDigitsAppend {q : Nat} {r : Nat→Nat} (s n m : Nat) :
    remainderDigits q r s (n+m)=remainderDigits q r s n++remainderDigits q r (s+n) m := by
  induction m with
  | zero => simp [remainderDigits]
  | succ k ih =>
    rw [Nat.add_succ,remainderDigits,remainderDigits,ih,List.append_assoc,
      show s+(n+k)=s+n+k by omega]

private theorem remainderDigitsShift {q : Nat} {r : Nat→Nat} {i j : Nat}
    (same : ∀ k, r (i+k)=r (j+k)) (n : Nat) :
    remainderDigits q r i n=remainderDigits q r j n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [remainderDigits,ih,same]

/-- The bits read from one return are exact repetitions of the
least-return chunk. This is purely about the digit string; it
does not yet split actual guarded block traces at that chunk. -/
theorem remainderDigitsRepeated {q N w : Nat} (wp : 0<w)
    (root : doublingRemainder q N w=doublingRemainder q N 0) :
    ∃ m k, 0<m ∧ 0<k ∧ w=k*m ∧
      (∀ i, doublingRemainder q N (i+m)=doublingRemainder q N i) ∧
      (∀ j, 0<j → j<m → doublingRemainder q N j≠doublingRemainder q N 0) ∧
      remainderDigits q (doublingRemainder q N) 0 w=
        (List.replicate k (remainderDigits q (doublingRemainder q N) 0 m)).flatten := by
  obtain ⟨m,k,mp,kp,eq,per,min⟩ := doublingRemainderLeastDivides wp root
  let r := doublingRemainder q N
  have chunks : ∀ k, remainderDigits q r 0 (k*m) =
      (List.replicate k (remainderDigits q r 0 m)).flatten := by
    intro k
    induction k with
    | zero => simp [remainderDigits]
    | succ k ih =>
      rw [Nat.succ_mul,remainderDigitsAppend,ih,List.replicate_succ',List.flatten_append]
      simp only [Nat.zero_add,List.flatten_cons,List.flatten_nil,List.append_nil]
      have S : ∀ j, r (k*m+j)=r (0+j) := by
        intro j
        rw [Nat.zero_add,Nat.add_comm]
        exact residuePeriodMultiple per j k
      rw [remainderDigitsShift S]
  refine ⟨m,k,mp,kp,eq,per,min,?_⟩
  rw [eq]
  exact chunks k

#print axioms doublingRemainderLeastDivides
#print axioms remainderDigitsRepeated

/-- The arithmetic least-return chunk factors the *actual* encoded
H/F word into equal binary pieces. The next required lemma is
semantic: cut the original guarded blocks at these piece boundaries. -/
theorem hfWordActualBinaryRepetition {bs : List HFBlock} {q N : Nat}
    (ones : true∈hfForwardBits bs)
    (qOdd : q%2=1) (Np : 0<N) (Nq : N<q)
    (frac : q*(hfReverseFold bs).alpha=N*((hfReverseFold bs).delta-1))
    (wrap : 2^(hfForwardBits bs).length%q=1) :
    ∃ (chunk : List Bool) (k : Nat), 0<chunk.length ∧ 0<k ∧
      (∀ j, 0<j → j<chunk.length → doublingRemainder q N j≠N) ∧
      (∀ i, doublingRemainder q N (i+chunk.length)=doublingRemainder q N i) ∧
      q*hfBitValue chunk=N*(2^chunk.length-1) ∧
      hfForwardBits bs=(List.replicate k chunk).flatten := by
  let w := (hfForwardBits bs).length
  let r := doublingRemainder q N
  have wp : 0<w := List.length_pos_iff.mpr (List.ne_nil_of_mem ones)
  have init : r 0=N := by dsimp [r,doublingRemainder]; simp [Nat.mod_eq_of_lt Nq]
  have per := doublingRemainderPeriod (N:=N) (Nat.lt_of_le_of_lt Np Nq) wrap
  have root : r w=r 0 := by simpa [r,w] using per 0
  have plate : r w=N := root.trans init
  have R := remainderDigitsScaled (fun i => (doublingRemainderRange qOdd Np Nq i).2)
    doublingRemainderNext w
  change q*hfBitValue (remainderDigits q r 0 w)+r w=2^w*r 0 at R
  rw [plate,init] at R
  rw [(hfReverseBitsExact bs).2] at frac
  change q*(hfReverseFold bs).alpha=N*(2^w-1) at frac
  have ex : 1≤2^w := Nat.pow_pos (by decide)
  have diff : N*(2^w-1)+N=N*2^w := by
    have dd := Nat.sub_add_cancel ex
    conv => lhs; rhs; rw [←Nat.mul_one N]
    rw [←Nat.mul_add,dd]
  have C : q*(hfReverseFold bs).alpha+N=2^w*N := by rw [frac,diff,Nat.mul_comm]
  have val := Nat.mul_left_cancel (show 0<q by omega)
    (Nat.add_right_cancel (R.trans C.symm))
  rw [(hfReverseBitsExact bs).1] at val
  have B : remainderDigits q r 0 w=hfForwardBits bs :=
    bitValueInjIfSameWidth (remainderDigitsLength _) val
  obtain ⟨m,k,mp,kp,_,mper,least,repeated⟩ := remainderDigitsRepeated wp root
  refine ⟨remainderDigits q r 0 m,k,?_,kp,?_,?_,?_,?_⟩
  · rw [remainderDigitsLength]; exact mp
  · rw [remainderDigitsLength]
    intro j jp jm eq
    exact least j jp jm (eq.trans init.symm)
  · rw [remainderDigitsLength]
    exact mper
  · rw [remainderDigitsLength]
    have K := remainderDigitsScaled (fun i => (doublingRemainderRange qOdd Np Nq i).2)
      doublingRemainderNext m
    change q*hfBitValue (remainderDigits q r 0 m)+r m=2^m*r 0 at K
    have rt : r m=r 0 := by simpa [r] using mper 0
    rw [rt,init] at K
    have H : N*(2^m-1)+N=2^m*N := by
      conv => lhs; rhs; rw [←Nat.mul_one N]
      rw [←Nat.mul_add,Nat.sub_add_cancel (Nat.pow_pos (by decide)),Nat.mul_comm]
    exact Nat.add_right_cancel (K.trans H.symm)
  · exact B.symm.trans repeated

#print axioms hfWordActualBinaryRepetition
/-- Reduced positive binary slope for any mixed guarded block word. -/
theorem hfWordNormalizedMixedSlope {bs : List HFBlock}
    (ones : true∈hfForwardBits bs) (zeros : false∈hfForwardBits bs) :
    ∃ q N, q%2=1 ∧ 0<N ∧ N<q ∧ Nat.Coprime q N ∧
      q*(hfReverseFold bs).alpha=N*((hfReverseFold bs).delta-1) ∧
      2^(hfForwardBits bs).length%q=1 := by
  let p := (hfReverseFold bs).delta-1
  let a := (hfReverseFold bs).alpha
  let g := p.gcd a
  let q := p/g
  let N := a/g
  obtain ⟨ap,lt⟩ := periodValueMixed ones zeros
  have dt := (hfReverseBitsExact bs).2
  have at' := (hfReverseBitsExact bs).1
  have a0 : 0<a := by rw [show a=(hfReverseFold bs).alpha from rfl,at']; exact ap
  have al : a<p := by change (hfReverseFold bs).alpha<(hfReverseFold bs).delta-1; rwa [at',dt]
  have pp : 0<p := by omega
  have gp : 0<g := Nat.gcd_pos_of_pos_left a pp
  have pg : q*g=p := Nat.div_mul_cancel (Nat.gcd_dvd_left p a)
  have ag : N*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_right p a)
  have cn : Nat.Coprime q N := Nat.coprime_div_gcd_div_gcd gp
  have N0 : 0<N := Nat.pos_of_ne_zero (fun Z => by
    rw [Z,Nat.zero_mul] at ag
    exact (Nat.ne_of_gt a0) ag.symm)
  have Nq : N<q := by
    by_cases no : q≤N
    · have P := Nat.mul_le_mul_right g no
      rw [pg,ag] at P
      omega
    · exact Nat.lt_of_not_ge no
  have widthPos : 0<(hfForwardBits bs).length := by
    have W := List.length_pos_iff.mpr (List.ne_nil_of_mem ones)
    exact W
  have factor : 2^(hfForwardBits bs).length=q*g+1 := by
    rw [pg]
    change 2^(hfForwardBits bs).length=(hfReverseFold bs).delta-1+1
    rw [dt,Nat.sub_add_cancel (Nat.pow_pos (by decide))]
  have qOdd : q%2=1 := by
    have e : 2^(hfForwardBits bs).length%2=0 := by
      have P : (hfForwardBits bs).length=(hfForwardBits bs).length-1+1 := by omega
      conv => lhs; lhs; rw [P]
      rw [Nat.pow_succ,Nat.mul_mod_left]
    rw [factor,Nat.add_mod,Nat.mul_mod] at e
    rcases Nat.mod_two_eq_zero_or_one q with O|O
    · simp [O] at e
    · exact O
  have wrap : 2^(hfForwardBits bs).length%q=1 := by
    have q1 : 1<q := Nat.lt_of_le_of_lt N0 Nq
    rw [factor,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt q1]
  have frac : q*a=N*p := by
    calc
      q*a = q*(N*g) := by rw [ag]
      _ = N*(q*g) := by ac_rfl
      _ = N*p := by rw [pg]
  exact ⟨q,N,qOdd,N0,Nq,cn,frac,wrap⟩

#print axioms hfWordNormalizedMixedSlope
/-- Use a minimal remainder return obtained by shortening an
actual trace, without re-proving a multiplicative-order identity. -/
theorem hfPeriodicPrimitiveReturnImpossible {bs : List HFBlock} {orb : Nat→Nat×Nat}
    {q N : Nat}
    (npos : 0<hfLogDelta bs) (trace : ∀ n, HFReverseRun bs (orb (n+1)) (orb n))
    (reach : CounterReach (orb 0).1 (orb 0).2)
    (qOdd : q%2=1) (Np : 0<N) (Nq : N<q) (cn : Nat.Coprime q N)
    (frac : q*(hfReverseFold bs).alpha=N*((hfReverseFold bs).delta-1))
    (per : ∀ i, doublingRemainder q N (i+(hfForwardBits bs).length)=doublingRemainder q N i)
    (primitive : ∀ j, 0<j → j<(hfForwardBits bs).length → doublingRemainder q N j≠N) :
    False := by
  by_cases even : (hfForwardBits bs).length%2=0
  · let r := doublingRemainder q N
    have inject := doublingRemainderPrimitive Np Nq per primitive
    have rt : r 0=N := by dsimp [r,doublingRemainder]; simp [Nat.mod_eq_of_lt Nq]
    have δ2 : 2≤(hfReverseFold bs).delta := by
      rw [hfDeltaWidth]
      exact Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) npos
    have pay := normalizedSlopePays (by omega : 0<(hfReverseFold bs).delta-1)
      frac cn (hfPeriodicSlopeDivisibility npos trace)
    rw [←rt] at frac
    exact hfPeriodicEvenPrimitiveResidueImpossible npos trace qOdd even
      (doublingRemainderRange qOdd Np Nq) inject per doublingRemainderNext frac pay
  · have m := hfBinaryMassExact bs
    have n := hfSigmaExact bs
    exact hfPeriodicOddImpossible (by omega) npos reach trace

#print axioms hfPeriodicPrimitiveReturnImpossible
end BB6.F321
