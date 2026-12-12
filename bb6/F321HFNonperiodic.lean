import F321HFResiduePeriod
import F321HFReverseBits

namespace BB6.F321

def hfAtomCode (a : Bool) : List Bool :=
  if a then [true,true] else [false]

def hfEncodeAtoms (xs : List Bool) : List Bool := xs.flatMap hfAtomCode

theorem hfEncodeAtomsAppend (xs ys : List Bool) :
    hfEncodeAtoms (xs++ys)=hfEncodeAtoms xs++hfEncodeAtoms ys := by
  simp [hfEncodeAtoms]

theorem hfEncodeAtomsInjective {xs ys : List Bool}
    (H : hfEncodeAtoms xs=hfEncodeAtoms ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons a rest =>
      cases a <;> simp [hfEncodeAtoms,hfAtomCode] at H
  | cons a rest ih =>
    cases ys with
    | nil => cases a <;> simp [hfEncodeAtoms,hfAtomCode] at H
    | cons b rr =>
      cases a <;> cases b <;> simp [hfEncodeAtoms,hfAtomCode] at H
      · exact congrArg (List.cons false) (ih H)
      · exact congrArg (List.cons true) (ih H)

private theorem addHighAtAtomCut {xs y z a b : List Bool}
    (C : xs=y++z) (Y : hfEncodeAtoms y=a) (Z : hfEncodeAtoms z=false::b) :
    false::xs=(false::y)++z ∧ hfEncodeAtoms (false::y)=false::a ∧ hfEncodeAtoms z=false::b := by
  rw [C]
  simp [hfEncodeAtoms,hfAtomCode] at Y ⊢
  exact ⟨Y,Z⟩

private theorem addFarAtAtomCut {xs y z a b : List Bool}
    (C : xs=y++z) (Y : hfEncodeAtoms y=a) (Z : hfEncodeAtoms z=false::b) :
    true::xs=(true::y)++z ∧ hfEncodeAtoms (true::y)=true::true::a ∧ hfEncodeAtoms z=false::b := by
  rw [C]
  simp [hfEncodeAtoms,hfAtomCode] at Y ⊢
  exact ⟨Y,Z⟩

/-- A zero in the bit word is always a physical High move and
never the second half of a Far atom. -/
theorem hfSplitAtomsAtZero {xs a b : List Bool}
    (H : hfEncodeAtoms xs=a++(false::b)) :
    ∃ ys zs, xs=ys++zs ∧ hfEncodeAtoms ys=a ∧ hfEncodeAtoms zs=false::b := by
  induction xs generalizing a b with
  | nil => simp [hfEncodeAtoms] at H
  | cons z rest ih =>
    cases a with
    | nil => exact ⟨[],z::rest,rfl,rfl,H⟩
    | cons h t =>
      cases z
      · cases h
        · have Q : hfEncodeAtoms rest=t++(false::b) := by
            simpa [hfEncodeAtoms,hfAtomCode] using H
          obtain ⟨y,z,C,Y,Z⟩ := ih Q
          exact ⟨false::y,z,addHighAtAtomCut C Y Z⟩
        · simp [hfEncodeAtoms,hfAtomCode] at H
      · cases h
        · simp [hfEncodeAtoms,hfAtomCode] at H
        · cases t with
          | nil => simp [hfEncodeAtoms,hfAtomCode] at H
          | cons h' t =>
            cases h'
            · simp [hfEncodeAtoms,hfAtomCode] at H
            · have Q : hfEncodeAtoms rest=t++(false::b) := by
                simpa [hfEncodeAtoms,hfAtomCode] using H
              obtain ⟨y,z,C,Y,Z⟩ := ih Q
              exact ⟨true::y,z,addFarAtAtomCut C Y Z⟩

private theorem hfEncodeAtomsRepeated (ys : List Bool) (k : Nat) :
    hfEncodeAtoms (List.replicate k ys).flatten=
      (List.replicate k (hfEncodeAtoms ys)).flatten := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,List.flatten_cons,hfEncodeAtomsAppend,ih]

/-- If a repeated binary chunk starts at a High bit, its repetition
also factors the atom word. No assumption on atom guards is needed
for this syntactic step. -/
theorem hfRepeatedBitChunkDecodes {xs chunkTail : List Bool} {k : Nat} (kp : 0<k)
    (H : hfEncodeAtoms xs=(List.replicate k (false::chunkTail)).flatten) :
    ∃ ys, hfEncodeAtoms ys=false::chunkTail ∧ xs=(List.replicate k ys).flatten := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      have E : hfEncodeAtoms xs=false::chunkTail := by simpa using H
      exact ⟨xs,E,by simp⟩
    | succ k =>
      have E : hfEncodeAtoms xs=(false::chunkTail)++(false::(chunkTail++
          (List.replicate k (false::chunkTail)).flatten)) := by
        simpa [List.replicate_succ,List.flatten_cons] using H
      obtain ⟨ys,zs,C,Y,Z⟩ := hfSplitAtomsAtZero E
      refine ⟨ys,Y,hfEncodeAtomsInjective ?_⟩
      rw [H,hfEncodeAtomsRepeated,Y]

#print axioms hfEncodeAtomsInjective
#print axioms hfSplitAtomsAtZero
#print axioms hfRepeatedBitChunkDecodes
def hfUnitAtoms : HFBlock→List Bool
  | .high n => List.replicate n false
  | .far n => List.replicate n true

def hfForwardAtoms (bs : List HFBlock) : List Bool :=
  bs.foldl (fun acc b => hfUnitAtoms b++acc) []

private theorem hfOneBlockAtomEncode (block : HFBlock) :
    hfEncodeAtoms (hfUnitAtoms block)=hfBlockBits block := by
  cases block with
  | high n =>
    induction n with
    | zero => rfl
    | succ n ih =>
      change hfEncodeAtoms (List.replicate (n+1) false)=List.replicate (n+1) false
      rw [List.replicate_succ]
      change false::hfEncodeAtoms (List.replicate n false)=false::List.replicate n false
      rw [show hfEncodeAtoms (List.replicate n false)=List.replicate n false from ih]
  | far n =>
    induction n with
    | zero => rfl
    | succ n ih =>
      change hfEncodeAtoms (List.replicate (n+1) true)=List.replicate (2*(n+1)) true
      rw [Nat.mul_add,Nat.mul_one]
      rw [List.replicate_succ]
      change true::true::hfEncodeAtoms (List.replicate n true)=List.replicate (2*n+2) true
      rw [show hfEncodeAtoms (List.replicate n true)=List.replicate (2*n) true from ih]
      rw [List.replicate_succ,List.replicate_succ]

private theorem hfAtomsFoldEncode (bs : List HFBlock) (atms : List Bool) :
    hfEncodeAtoms (bs.foldl (fun acc b => hfUnitAtoms b++acc) atms)=
    bs.foldl hfPrependBlockBits (hfEncodeAtoms atms) := by
  induction bs generalizing atms with
  | nil => rfl
  | cons b rest ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,hfEncodeAtomsAppend,hfOneBlockAtomEncode]
    rfl

theorem hfActualAtomsEncodeBits (bs : List HFBlock) :
    hfEncodeAtoms (hfForwardAtoms bs)=hfForwardBits bs := hfAtomsFoldEncode bs []

#print axioms hfActualAtomsEncodeBits

def hfAtomBlock (b : Bool) : HFBlock := if b then .far 1 else .high 1

inductive HFAtomTrace : List Bool → (Nat×Nat) → (Nat×Nat) → Prop
  | nil (s : Nat×Nat) : HFAtomTrace [] s s
  | step {a : Bool} {as : List Bool} {s u t : Nat×Nat} :
      HFBlockReal (hfAtomBlock a) s u → HFAtomTrace as u t → HFAtomTrace (a::as) s t

theorem hfAtomTraceAppend {as bs : List Bool} {s t u : Nat×Nat}
    (A : HFAtomTrace as s t) (B : HFAtomTrace bs t u) : HFAtomTrace (as++bs) s u := by
  induction A with
  | nil => exact B
  | step E _ ih => exact .step E (ih B)

theorem hfAtomTraceSplit {as bs : List Bool} {s t : Nat×Nat}
    (A : HFAtomTrace (as++bs) s t) :
    ∃ u, HFAtomTrace as s u ∧ HFAtomTrace bs u t := by
  induction as generalizing s with
  | nil => exact ⟨s,.nil s,A⟩
  | cons a rest ih =>
    cases A with
    | step E R =>
      obtain ⟨u,F,G⟩ := ih R
      exact ⟨u,.step E F,G⟩

private theorem atomTraceHeadShiftHigh (a d j : Nat) (h : d+2≤a) :
    highBlockGood (a-d-2) (2*d+3) j ↔ highBlockGood a d (j+1) := by
  unfold highBlockGood
  have sm : a-d-2+(2*d+3)=a+d+1 := by omega
  rw [sm,Nat.pow_succ]
  have C : 2*(2*d+3+3)*2^j=2*(d+3)*(2^j*2) := by
    rw [show 2*d+3+3=2*(d+3) by omega]
    ac_rfl
  rw [C]
  omega

private theorem atomTraceHeadShiftFar (a d j : Nat) (h : 3*a+1≤d) :
    farBlockGood (4*a+6) (d-3*a) j ↔ farBlockGood a d (j+1) := by
  unfold farBlockGood
  have sm : 4*a+6+(d-3*a)=a+d+6 := by omega
  rw [sm,Nat.pow_succ]
  have C : 4*(4*a+6+2)*4^j=4*(a+2)*(4^j*4) := by
    rw [show 4*a+6+2=4*(a+2) by omega]
    ac_rfl
  rw [C]
  omega

private theorem atomTraceHigh {n : Nat} {s t : Nat×Nat} (E : HFBlockReal (.high n) s t) :
    HFAtomTrace (List.replicate n false) s t := by
  induction n generalizing s t with
  | zero =>
    have H := E.2
    change some s=some t at H
    cases Option.some.inj H
    exact .nil _
  | succ n ih =>
    let u := (s.1-s.2-2,2*s.2+3)
    have G := E.1 0 (Nat.zero_lt_succ n)
    have gate : s.2+2≤s.1 := by simp [highBlockGood] at G; omega
    have H : step s.1 s.2=some u := by unfold step; rw [ite_eq_left gate]
    have S : run 1 s=some u := by change (step s.1 s.2).bind (run 0)=some u; simp [H,run]
    have head : HFBlockReal (hfAtomBlock false) s u := by
      refine ⟨?_,S⟩
      intro j jj
      have q : j=0 := by omega
      rwa [q]
    have tail : HFBlockReal (.high n) u t := by
      constructor
      · intro j jj
        exact (atomTraceHeadShiftHigh s.1 s.2 j gate).2 (E.1 (j+1) (by omega))
      · have result := E.2
        change run (n+1) s=some t at result
        rw [Nat.add_comm n 1,run_add_exact,S,Option.bind_some] at result
        exact result
    exact .step head (ih tail)

private theorem atomTraceFar {n : Nat} {s t : Nat×Nat} (E : HFBlockReal (.far n) s t) :
    HFAtomTrace (List.replicate n true) s t := by
  induction n generalizing s t with
  | zero =>
    have H := E.2
    change some s=some t at H
    cases Option.some.inj H
    exact .nil _
  | succ n ih =>
    let u := (4*s.1+6,s.2-3*s.1)
    have G := E.1 0 (Nat.zero_lt_succ n)
    have gate : 3*s.1+1≤s.2 := by simp [farBlockGood] at G; omega
    have H : step s.1 s.2=some u := by
      unfold step
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left gate]
    have S : run 1 s=some u := by change (step s.1 s.2).bind (run 0)=some u; simp [H,run]
    have head : HFBlockReal (hfAtomBlock true) s u := by
      refine ⟨?_,S⟩
      intro j jj
      have q : j=0 := by omega
      rwa [q]
    have tail : HFBlockReal (.far n) u t := by
      constructor
      · intro j jj
        exact (atomTraceHeadShiftFar s.1 s.2 j gate).2 (E.1 (j+1) (by omega))
      · have result := E.2
        change run (n+1) s=some t at result
        rw [Nat.add_comm n 1,run_add_exact,S,Option.bind_some] at result
        exact result
    exact .step head (ih tail)

private theorem hfAtomsFoldAppend (bs : List HFBlock) (atms tail : List Bool) :
    bs.foldl (fun acc b => hfUnitAtoms b++acc) (atms++tail)=
    bs.foldl (fun acc b => hfUnitAtoms b++acc) atms++tail := by
  induction bs generalizing atms with
  | nil => rfl
  | cons b rest ih => simp only [List.foldl_cons,←List.append_assoc,ih]

theorem hfReverseRunAtomizes {bs : List HFBlock} {s t : Nat×Nat}
    (E : HFReverseRun bs t s) : HFAtomTrace (hfForwardAtoms bs) s t := by
  induction E with
  | nil => exact .nil _
  | @cons b rest src mid dst H R ih =>
    have T : HFAtomTrace (hfUnitAtoms b) mid dst := by
      cases b
      · exact atomTraceHigh H
      · exact atomTraceFar H
    have V : hfForwardAtoms (b::rest)=hfForwardAtoms rest++hfUnitAtoms b := by
      unfold hfForwardAtoms
      rw [List.foldl_cons]
      have E := hfAtomsFoldAppend rest [] (hfUnitAtoms b)
      simp at E ⊢
    rw [V]
    exact hfAtomTraceAppend ih T

theorem hfAtomTraceRun {xs : List Bool} {s t : Nat×Nat}
    (A : HFAtomTrace xs s t) : run xs.length s=some t := by
  induction A with
  | nil => rfl
  | @step a as s u t E _ ih =>
    change run (as.length+1) s=some t
    rw [Nat.add_comm _ 1,run_add_exact]
    have F : run 1 s=some u := by
      cases a <;> exact E.2
    rw [F,Option.bind_some]
    exact ih

#print axioms hfReverseRunAtomizes
#print axioms hfAtomTraceRun
theorem hfAtomTraceIsFunctional {xs : List Bool} {s t u : Nat×Nat}
    (T : HFAtomTrace xs s t) (U : HFAtomTrace xs s u) : t=u := by
  have E := hfAtomTraceRun T
  have F := hfAtomTraceRun U
  rw [E] at F
  exact Option.some.inj F

private theorem hfListFlattenCopiesAdd {α : Type} (xs : List α) (m n : Nat) :
    (List.replicate (m+n) xs).flatten=
      (List.replicate m xs).flatten++(List.replicate n xs).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ,List.replicate_succ',List.flatten_append,ih,
      List.replicate_succ',List.flatten_append,List.append_assoc]

/-- Shorter repeated atom words lift to real guarded trajectories.
The initial state stays fixed and determinism identifies the
shared prefix states. -/
theorem hfAtomTraceShortenPeriod {xs ys : List Bool} {k : Nat}
    (kp : 0<k) (shape : xs=(List.replicate k ys).flatten)
    {orb : Nat→Nat×Nat}
    (trace : ∀ n, HFAtomTrace xs (orb n) (orb (n+1))) :
    ∃ out : Nat→Nat×Nat, out 0=orb 0 ∧ ∀ n, HFAtomTrace ys (out n) (out (n+1)) := by
  have span : ∀ n, HFAtomTrace (List.replicate (n*k) ys).flatten (orb 0) (orb n) := by
    intro n
    induction n with
    | zero => simpa using HFAtomTrace.nil (orb 0)
    | succ n ih =>
      rw [Nat.succ_mul,hfListFlattenCopiesAdd,←shape]
      exact hfAtomTraceAppend ih (trace n)
  have initialPart : ∀ n, ∃ t, HFAtomTrace (List.replicate n ys).flatten (orb 0) t := by
    intro n
    have le : n≤(n+1)*k := by
      have X := Nat.le_mul_of_pos_right (n+1) kp
      omega
    have H := span (n+1)
    rw [show (n+1)*k=n+((n+1)*k-n) by omega,hfListFlattenCopiesAdd] at H
    obtain ⟨t,A,_⟩ := hfAtomTraceSplit H
    exact ⟨t,A⟩
  let out : Nat→Nat×Nat := fun n => Classical.choose (initialPart n)
  have good (n : Nat) : HFAtomTrace (List.replicate n ys).flatten (orb 0) (out n) :=
    Classical.choose_spec (initialPart n)
  refine ⟨out,?_,?_⟩
  · have R := good 0
    exact hfAtomTraceIsFunctional R (.nil _)
  · intro n
    have R := good (n+1)
    rw [List.replicate_succ',List.flatten_append] at R
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at R
    obtain ⟨t,L,Q⟩ := hfAtomTraceSplit R
    rwa [hfAtomTraceIsFunctional L (good n)] at Q

theorem hfAtomTraceBackToBlocks {xs : List Bool} {s t : Nat×Nat}
    (A : HFAtomTrace xs s t) :
    HFReverseRun (xs.reverse.map hfAtomBlock) t s := by
  induction A with
  | nil => exact .nil _
  | @step a as s u t E _ ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    have F : HFReverseRun [.high 1] u s ∨ HFReverseRun [.far 1] u s := by
      cases a
      · exact Or.inl (.cons E (.nil _))
      · exact Or.inr (.cons E (.nil _))
    exact appendHFReverseRun ih (.cons E (.nil s))

#print axioms hfAtomTraceShortenPeriod
#print axioms hfAtomTraceBackToBlocks
theorem hfActualBitsOfAtomBlocks (xs : List Bool) :
    hfForwardBits (xs.reverse.map hfAtomBlock)=hfEncodeAtoms xs := by
  rw [←hfActualAtomsEncodeBits]
  have E : hfForwardAtoms (xs.reverse.map hfAtomBlock)=xs := by
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      have Q : hfForwardAtoms (rest.reverse.map hfAtomBlock++[hfAtomBlock a])=
          hfUnitAtoms (hfAtomBlock a)++hfForwardAtoms (rest.reverse.map hfAtomBlock) := by
        unfold hfForwardAtoms
        rw [List.foldl_append]
        rfl
      rw [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,Q,ih]
      cases a <;> rfl
  rw [E]

private theorem hfReachLiftAtoms {xs : List Bool} {s t : Nat×Nat}
    (A : HFAtomTrace xs s t) (R : CounterReach s.1 s.2) : CounterReach t.1 t.2 :=
  counterRunReach xs.length s.1 s.2 t.1 t.2 R (hfAtomTraceRun A)

private theorem hfAtomRotate {as zs : List Bool} {orb : Nat→Nat×Nat}
    (reach : CounterReach (orb 0).1 (orb 0).2)
    (trace : ∀ n, HFAtomTrace (as++zs) (orb n) (orb (n+1))) :
    ∃ f : Nat→Nat×Nat, CounterReach (f 0).1 (f 0).2 ∧
      ∀ n, HFAtomTrace (zs++as) (f n) (f (n+1)) := by
  have split (n : Nat) := hfAtomTraceSplit (trace n)
  let f : Nat→Nat×Nat := fun n => Classical.choose (split n)
  have cut (n : Nat) : HFAtomTrace as (orb n) (f n) ∧ HFAtomTrace zs (f n) (orb (n+1)) :=
    Classical.choose_spec (split n)
  exact ⟨f,hfReachLiftAtoms (cut 0).1 reach,fun n => hfAtomTraceAppend (cut n).2 (cut (n+1)).1⟩

private theorem hfAtomFirstBitZero (xs : List Bool) :
    hfEncodeAtoms (false::xs)=false::hfEncodeAtoms xs := by rfl

private theorem hfAtomCodeTrueIff {xs : List Bool} :
    true∈hfEncodeAtoms xs ↔ true∈xs := by
  induction xs with
  | nil => simp [hfEncodeAtoms]
  | cons a rest ih =>
    cases a <;> simp [hfEncodeAtoms,hfAtomCode] at ih ⊢

private theorem hfAtomCodeFalseIff {xs : List Bool} :
    false∈hfEncodeAtoms xs ↔ false∈xs := by
  induction xs with
  | nil => simp [hfEncodeAtoms]
  | cons a rest ih =>
    cases a <;> simp [hfEncodeAtoms,hfAtomCode] at ih ⊢

private theorem hfNonzeroBitWidth {bs : List HFBlock} (pos : 0<(hfForwardBits bs).length) :
    0<hfLogDelta bs := by
  have H := (hfReverseBitsExact bs).2
  rw [hfDeltaWidth] at H
  by_cases z : hfLogDelta bs=0
  · rw [z,Nat.pow_zero] at H
    have d : 2≤2^(hfForwardBits bs).length := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) pos
    omega
  · exact Nat.pos_of_ne_zero z

theorem hfPeriodicMixedImpossible {bs : List HFBlock} {orb : Nat→Nat×Nat}
    (one : true∈hfForwardBits bs) (zero : false∈hfForwardBits bs)
    (reach : CounterReach (orb 0).1 (orb 0).2)
    (trace : ∀ n, HFReverseRun bs (orb (n+1)) (orb n)) :
    False := by
  have e := hfActualAtomsEncodeBits bs
  rw [←e,hfAtomCodeTrueIff] at one
  rw [←e,hfAtomCodeFalseIff] at zero
  obtain ⟨as,zs,shape⟩ := List.append_of_mem zero
  have atom (n : Nat) : HFAtomTrace (as++(false::zs)) (orb n) (orb (n+1)) := by
    rw [←shape]
    exact hfReverseRunAtomizes (trace n)
  obtain ⟨u,ur,U⟩ := hfAtomRotate reach atom
  let rotated : List Bool := false::(zs++as)
  let rBlocks : List HFBlock := rotated.reverse.map hfAtomBlock
  have enc : hfForwardBits rBlocks=hfEncodeAtoms rotated := hfActualBitsOfAtomBlocks rotated
  have ones : true∈hfForwardBits rBlocks := by
    rw [shape] at one
    rw [enc,hfAtomCodeTrueIff]
    simp only [rotated,List.mem_append,List.mem_cons] at one ⊢
    rcases one with A|B|C
    · exact Or.inr (Or.inr A)
    · exact Or.inl B
    · exact Or.inr (Or.inl C)
  have zeros : false∈hfForwardBits rBlocks := by
    rw [enc,hfAtomCodeFalseIff]
    simp [rotated]
  obtain ⟨q,N,qOdd,Np,Nq,cn,frac,wrap⟩ := hfWordNormalizedMixedSlope ones zeros
  obtain ⟨chunk,k,cp,kp,min,per,value,factors⟩ := hfWordActualBinaryRepetition ones qOdd Np Nq frac wrap
  cases chunk with
  | nil => simp at cp
  | cons bit tail =>
    have H : hfEncodeAtoms rotated=(List.replicate k (bit::tail)).flatten := enc.symm.trans factors
    have head : bit=false := by
      cases k with
      | zero => omega
      | succ k =>
        change hfEncodeAtoms (false::(zs++as))=_ at H
        rw [hfAtomFirstBitZero,List.replicate_succ,List.flatten_cons] at H
        simpa using (List.cons.inj H).1.symm
    subst bit
    obtain ⟨ys,encChunk,atomFactors⟩ := hfRepeatedBitChunkDecodes kp H
    obtain ⟨short,short0,shortTrace⟩ := hfAtomTraceShortenPeriod kp atomFactors U
    let smaller := ys.reverse.map hfAtomBlock
    have code : hfForwardBits smaller=false::tail :=
      (hfActualBitsOfAtomBlocks ys).trans encChunk
    have reachShort : CounterReach (short 0).1 (short 0).2 := by rw [short0]; exact ur
    have smallerTrace (n : Nat) : HFReverseRun smaller (short (n+1)) (short n) :=
      hfAtomTraceBackToBlocks (shortTrace n)
    have ff : q*(hfReverseFold smaller).alpha=N*((hfReverseFold smaller).delta-1) := by
      rw [(hfReverseBitsExact smaller).1,(hfReverseBitsExact smaller).2,code]
      exact value
    have R : ∀ i, doublingRemainder q N (i+(hfForwardBits smaller).length)=doublingRemainder q N i := by
      rw [code]
      exact per
    have M : ∀ j, 0<j → j<(hfForwardBits smaller).length → doublingRemainder q N j≠N := by
      rw [code]
      exact min
    exact hfPeriodicPrimitiveReturnImpossible (hfNonzeroBitWidth (by rw [code]; simp))
      smallerTrace reachShort qOdd Np Nq cn ff R M

#print axioms hfPeriodicMixedImpossible

private theorem hfListOnly {xs : List Bool} {a : Bool}
    (only : ∀ b∈xs, b=a) : xs=List.replicate xs.length a := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    have H := only h (List.mem_cons_self ..)
    have T := ih (fun b hb => only b (List.mem_cons_of_mem _ hb))
    rw [List.length_cons,List.replicate_succ,←T,H]

private theorem hfAtomPureHigh {n : Nat} {s t : Nat×Nat}
    (A : HFAtomTrace (List.replicate n false) s t) : hfD t=2^n*hfD s := by
  induction n generalizing s t with
  | zero =>
    cases A
    simp
  | succ n ih =>
    rw [List.replicate_succ] at A
    cases A with
    | step E tail =>
      have d := (hfHighBlockEdges E).2
      change _=2*_ at d
      rw [ih tail,d,Nat.pow_succ,Nat.mul_assoc]

private def hfA (s : Nat×Nat) : Nat := s.1+2

private theorem hfAtomPureFar {n : Nat} {s t : Nat×Nat}
    (A : HFAtomTrace (List.replicate n true) s t) : hfA t=4^n*hfA s := by
  induction n generalizing s t with
  | zero =>
    cases A
    simp
  | succ n ih =>
    rw [List.replicate_succ] at A
    cases A with
    | @step b bs s u t E tail =>
      have M := hfFarBlockEdges E
      change hfSum s+6=hfSum u ∧ 4*hfD s+24=hfD u+3*hfSum u at M
      have A : hfA u=4*hfA s := by unfold hfA hfSum hfD at *; omega
      rw [ih tail,A,Nat.pow_succ,Nat.mul_assoc]

private theorem hfZeroBitValue (n : Nat) : hfBitValue (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,hfBitValue] using ih

private theorem hfOneBitValue (n : Nat) : hfBitValue (List.replicate n true)=2^n-1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [List.replicate_succ,hfBitValue,List.length_replicate,Nat.pow_succ,ih]
    have P : 0<2^n := Nat.pow_pos (by decide)
    omega

private theorem hfNotBothHighAndFarPure {bs : List HFBlock} {orb : Nat→Nat×Nat}
    (npos : 0<hfLogDelta bs) (trace : ∀ n, HFReverseRun bs (orb (n+1)) (orb n))
    (pure : true∉hfForwardBits bs ∨ false∉hfForwardBits bs) : False := by
  let l := hfReverseFold bs
  let x := hfForwardAtoms bs
  let n := x.length
  have B : hfEncodeAtoms x=hfForwardBits bs := hfActualAtomsEncodeBits bs
  have nn : 0<n := by
    by_cases zero : n=0
    · have nil : x=[] := List.length_eq_zero_iff.mp zero
      rw [nil] at B
      have W : (hfForwardBits bs).length=0 := by rw [←B]; rfl
      have C := hfDeltaWidth bs
      rw [(hfReverseBitsExact bs).2,W,Nat.pow_zero] at C
      have H : 2≤2^hfLogDelta bs := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) npos
      omega
    · exact Nat.pos_of_ne_zero zero
  have A : HFAtomTrace x (orb 0) (orb 1) := hfReverseRunAtomizes (trace 0)
  have σ0 := (hfReverseFoldSound (trace 0)).1
  change hfSum (orb 0)+l.sigma=hfSum (orb 1) at σ0
  have slope := hfPeriodicNeedsExactSlope npos trace 0
  change ((l.delta:Int)-1)*((hfD (orb 1):Int)-hfD (orb 0))=(l.alpha:Int)*l.sigma at slope
  have d2 : 2≤l.delta := by
    rw [hfDeltaWidth]
    exact Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) npos
  have pp : (l.delta:Int)-1≠0 := by omega
  rcases pure with H|F
  · have no : true∉x := by rwa [←B,hfAtomCodeTrueIff] at H
    have X : x=List.replicate n false := hfListOnly (by
      intro b hb
      cases b
      · rfl
      · exact False.elim (no hb))
    have Z := hfOneBlockAtomEncode (.high n)
    change hfEncodeAtoms (List.replicate n false)=List.replicate n false at Z
    have L : l.alpha=0 := by
      rw [(hfReverseBitsExact bs).1,←B,X,Z,hfZeroBitValue]
    rw [L,Int.natCast_zero,Int.zero_mul] at slope
    have E := (Int.mul_eq_zero.mp slope).resolve_left pp
    rw [X] at A
    have P := hfAtomPureHigh A
    have bound := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) nn
    have T := Nat.mul_le_mul_right (hfD (orb 0)) bound
    rw [←P] at T
    unfold hfD at E T
    omega
  · have no : false∉x := by rwa [←B,hfAtomCodeFalseIff] at F
    have X : x=List.replicate n true := hfListOnly (by
      intro b hb
      cases b
      · exact False.elim (no hb)
      · rfl)
    have Z := hfOneBlockAtomEncode (.far n)
    change hfEncodeAtoms (List.replicate n true)=List.replicate (2*n) true at Z
    have L : l.alpha=l.delta-1 := by
      rw [(hfReverseBitsExact bs).1,(hfReverseBitsExact bs).2,←B,X,Z,List.length_replicate,hfOneBitValue]
    rw [L,Int.natCast_sub (by omega : 1≤l.delta),Int.natCast_one] at slope
    have E := Int.eq_of_mul_eq_mul_left pp slope
    rw [X] at A
    have P := hfAtomPureFar A
    have bound := Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) nn
    have T := Nat.mul_le_mul_right (hfA (orb 0)) bound
    rw [←P] at T
    unfold hfD at E
    unfold hfSum at σ0
    unfold hfA at T
    omega

/-- No reachable F321 state starts an infinite reset-free execution
whose physical High/Far itinerary is periodic. Blocks may have any
finite period, with no primitivity or width assumption. It says
nothing about infinite aperiodic suffixes or ongoing resets. -/
theorem hfPeriodicAuthenticImpossible {bs : List HFBlock} {orb : Nat→Nat×Nat}
    (npos : 0<hfLogDelta bs) (reach : CounterReach (orb 0).1 (orb 0).2)
    (trace : ∀ n, HFReverseRun bs (orb (n+1)) (orb n)) : False := by
  classical
  by_cases H : true∈hfForwardBits bs
  · by_cases F : false∈hfForwardBits bs
    · exact hfPeriodicMixedImpossible H F reach trace
    · exact hfNotBothHighAndFarPure npos trace (Or.inr F)
  · exact hfNotBothHighAndFarPure npos trace (Or.inl H)

#print axioms hfPeriodicAuthenticImpossible
private theorem periodRunMassGrows {n : Nat} {s t : Nat×Nat}
    (R : run n s=some t) : s.1+s.2+n≤t.1+t.2 := by
  induction n generalizing s t with
  | zero =>
    change some s=some t at R
    cases Option.some.inj R
    simp
  | succ n ih =>
    change (step s.1 s.2).bind (run n)=some t at R
    cases E : step s.1 s.2 with
    | none => simp [E] at R
    | some u =>
      rw [E,Option.bind_some] at R
      have mass := ih R
      have grow := stepSumGrows E
      omega

/-- Along any indefinitely continuing deterministic counter path,
visits to second-counter values at most two cannot have bounded
counter-move gaps. Thus a repeated branch word containing a reset
is impossible, independently of the reset-free periodic theorem. -/
theorem lowSecondVisitsHaveUnboundedGaps {cap : Nat} {f : Nat→Nat×Nat}
    {jump : Nat→Nat}
    (pos : ∀ i, 0<jump i) (bounded : ∀ i, jump i≤cap)
    (low : ∀ i, (f i).2≤2) (trace : ∀ i, run (jump i) (f i)=some (f (i+1))) :
    False := by
  have grow : ∀ i, i≤(f i).1+(f i).2 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      have H := periodRunMassGrows (trace i)
      have V := pos i
      omega
  let i := 10*2^cap+2
  obtain ⟨a,d,Q⟩ : ∃ a d, f i=(a,d) := ⟨(f i).1,(f i).2,rfl⟩
  -- Pick a late low-second visit with enough first-counter mass
  -- to force every one of the next cap moves to be High.
  have A : 10*2^cap≤a := by
    have H := grow i
    have D := low i
    rw [Q] at H D
    dsimp [i] at H
    omega
  have D : d≤2 := by have H := low i; rw [Q] at H; exact H
  have guards : ∀ j<jump i, highBlockGood a d j := by
    intro j lt
    have p := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) (show j≤cap from Nat.le_trans (by omega) (bounded i))
    have L := Nat.mul_le_mul_right (2^j) (show 2*(d+3)≤10 by omega)
    have R := Nat.mul_le_mul_left 10 p
    unfold highBlockGood
    omega
  have classicalOut := highGuardBlock (jump i) a d guards
  dsimp only at classicalOut
  have actual := trace i
  rw [Q] at actual
  rw [actual] at classicalOut
  simp only [Option.some.injEq] at classicalOut
  have B := congrArg Prod.snd classicalOut.2
  change (f (i+1)).2=(d+3)*2^jump i-3 at B
  have P : 2≤2^jump i := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) (pos i)
  have V := Nat.mul_le_mul_left (d+3) P
  have lowNext := low (i+1)
  omega

#print axioms lowSecondVisitsHaveUnboundedGaps
end BB6.F321
