import F368CanonicalPath

namespace BB6.F368.CodeWords
open BB6.F368.TwoSweep
open BB6.F368.BufferedWire
open BB6.F368.CanonicalPath

def Canonical (w : List Bool) : Prop := w=[] ∨ ∃ p, w=p++[true]
def bools (w : List Nat) : List Bool := w.map (fun b => b==1)
def zeros (i : Nat) : List Nat := List.replicate i 0

theorem boolsBits (w : List Bool) : bools (bits w)=w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [bools,bits,bit] at ih ⊢ <;> exact ih

theorem bitsBools (w : List Nat) (H : ∀ b∈w,b=0 ∨ b=1) : bits (bools w)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have J := ih (fun c C => H c (by simp [C]))
    rcases H b (by simp) with rfl|rfl <;> simp [bits,bools,bit] at J ⊢ <;> exact J

theorem boolsAppend (as bs : List Nat) : bools (as++bs)=bools as++bools bs := List.map_append

theorem boolsZeros (n : Nat) : bools (zeros n)=List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false::bools (zeros n)=false::List.replicate n false
    rw [ih]

theorem revZeros (n : Nat) : (List.replicate n false).reverse=List.replicate n false :=
  List.reverse_replicate

private theorem pushZero : push false zeroSide=zeroSide := by
  funext n
  cases n <;> rfl

theorem preZeros (n : Nat) : pre (List.replicate n false) zeroSide=zeroSide := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change push false (pre (List.replicate n false) zeroSide)=zeroSide
    rw [ih,pushZero]

theorem dropPad (p : List Bool) (n : Nat) : pre (p++List.replicate n false) zeroSide=pre p zeroSide := by
  rw [preAppend,preZeros]

theorem bitsAlpha (w : List Bool) (b : Nat) (H : b∈bits w) : b=0 ∨ b=1 := by
  obtain ⟨x,_,e⟩ := List.mem_map.mp H
  subst b
  cases x <;> simp [bit]

theorem encodeAlpha (x : Bool) (l r : List Bool) (b : Nat) (H : b∈encode x l r) :
    b∈[0,1,2] := by
  simp only [encode,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at H
  rcases H with (A|rfl|rfl)|B
  · rcases bitsAlpha _ _ A with rfl|rfl <;> simp
  · simp
  · cases x <;> simp [bit]
  · rcases bitsAlpha _ _ B with rfl|rfl <;> simp

theorem zerosNoSep (n : Nat) : ¬2∈zeros n := by simp [zeros]

theorem splitMarker {as bs cs ds : List Nat}
    (na : ¬2∈as) (nc : ¬2∈cs) (H : as++2::bs=cs++2::ds) : as=cs ∧ bs=ds := by
  induction as generalizing cs with
  | nil =>
    cases cs with
    | nil =>
      exact ⟨rfl,(List.cons.inj H).2⟩
    | cons c cs =>
      have B : 2=c := (List.cons.inj H).1
      subst c
      simp at nc
  | cons a as ih =>
    cases cs with
    | nil =>
      have B : a=2 := (List.cons.inj H).1
      subst a
      simp at na
    | cons c cs =>
      obtain ⟨rfl,E⟩ := List.cons.inj H
      obtain ⟨C,D⟩ := ih (by intro J; exact na (by simp [J])) (by intro J; exact nc (by simp [J])) E
      exact ⟨congrArg (List.cons a) C,D⟩

theorem sepExists (u : List Nat) (H : 2∈u) :
    ∃ p q, ¬2∈p ∧ u=p++2::q := by
  induction u with
  | nil => contradiction
  | cons a u ih =>
    by_cases C : a=2
    · exact ⟨[],u,by simp,by rw [C]; rfl⟩
    · have R : 2∈u := by simpa [C,Ne.symm C] using H
      obtain ⟨p,q,P,Q⟩ := ih R
      exact ⟨a::p,q,by simp [Ne.symm C,P],by rw [Q]; rfl⟩


/-- Removing zero padding from either exterior does not change the
physical endpoint. The remaining word must retain a head after
its separator; later this is checked directly on the allowed DFA. -/
theorem removePadding (x : Bool) (lo ro : List Bool) (i j : Nat) (u : List Nat)
    (E : encode x lo ro=zeros i++u++zeros j)
    (headOK : ∀ p, u≠p++[2]) :
    ∃ lc rc, u=encode x lc rc ∧
      pre lc zeroSide=pre lo zeroSide ∧ pre rc zeroSide=pre ro zeroSide := by
  have H : 2∈u := by
    have J : 2∈encode x lo ro := by simp [encode]
    rw [E] at J
    simpa [zerosNoSep] using J
  obtain ⟨p,q,NP,U⟩ := sepExists u H
  have Q : q≠[] := by
    intro V
    apply headOK p
    rw [U,V]
  have B : ∀ b∈p++2::q,b∈[0,1,2] := by
    intro b hb
    apply encodeAlpha x lo ro b
    rw [E,U]
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hb)))
  have K : bits ro.reverse ++ 2::(bit x::bits lo) =
      (zeros i++p)++2::(q++zeros j) := by
    unfold encode at E
    rw [U] at E
    simpa only [List.append_assoc,List.cons_append,List.singleton_append,List.nil_append] using E
  obtain ⟨R,L⟩ := splitMarker (by
    intro h; rcases bitsAlpha _ _ h with h|h <;> contradiction) (by simp [zerosNoSep,NP]) K
  cases q with
  | nil => contradiction
  | cons y ys =>
    obtain ⟨rfl,l⟩ := List.cons.inj L
    have nP : ∀ b∈p,b=0 ∨ b=1 := by
      intro b C
      have A := B b (by simp [C])
      simp at A
      rcases A with A|A|A
      · exact Or.inl A
      · exact Or.inr A
      · subst b; exact False.elim (NP C)
    change bits lo=ys++zeros j at l
    have Y : bits (bools ys)=ys := by
      apply bitsBools
      intro b C
      apply bitsAlpha lo b
      rw [l]
      exact List.mem_append.mpr (Or.inl C)
    refine ⟨bools ys,(bools p).reverse,?_,?_,?_⟩
    · rw [U,encode,List.reverse_reverse,bitsBools _ nP,Y]
      simp only [List.cons_append,List.append_assoc,List.nil_append]
    · have l' := congrArg bools l
      rw [boolsBits,boolsAppend,boolsZeros] at l'
      rw [l',dropPad]
    · have r' := congrArg (fun w => (bools w).reverse) R
      simp only [boolsBits,List.reverse_reverse,boolsAppend,List.reverse_append,boolsZeros,revZeros] at r'
      rw [r',dropPad]

#print axioms removePadding
theorem canonicalCons {b : Bool} {w : List Bool} (h : Canonical (b::w)) : Canonical w := by
  rcases h with H|⟨p,H⟩
  · contradiction
  · cases p with
    | nil => exact Or.inl (List.cons.inj H).2
    | cons a p => exact Or.inr ⟨p,(List.cons.inj H).2⟩

theorem canonicalZero {w : List Bool} (h : Canonical w) (H : pre w zeroSide=zeroSide) :
    w=[] := by
  rcases h with h|⟨p,rfl⟩
  · exact h
  · rw [preAppend] at H
    have B := congrFun H (p.length+0)
    rw [BB6.F368.RightLanguage.preIndex] at B
    contradiction

theorem canonicalUnique {u v : List Bool} (H : pre u zeroSide=pre v zeroSide)
    (hu : Canonical u) (hv : Canonical v) : u=v := by
  induction u generalizing v with
  | nil => exact (canonicalZero hv H.symm).symm
  | cons a u ih =>
    cases v with
    | nil => exact canonicalZero hu H
    | cons b v =>
      have A : a=b := congrFun H 0
      have B : pre u zeroSide=pre v zeroSide := congrArg pop H
      rw [A,ih B (canonicalCons hu) (canonicalCons hv)]

theorem preFinite (p : List Bool) : FiniteSide (pre p zeroSide) := by
  refine ⟨p.length,fun i I => ?_⟩
  rw [←Nat.add_sub_of_le I,BB6.F368.RightLanguage.preIndex]
  rfl

theorem canonList (w : List Bool) : ∃ v, Canonical v ∧ pre w zeroSide=pre v zeroSide := by
  induction w with
  | nil => exact ⟨[],Or.inl rfl,rfl⟩
  | cons a w ih =>
    obtain ⟨v,C,E⟩ := ih
    rcases C with rfl|⟨p,rfl⟩
    · cases a
      · exact ⟨[],Or.inl rfl,by change push false (pre w zeroSide)=zeroSide; rw [E]; exact pushZero⟩
      · exact ⟨[true],Or.inr ⟨[],rfl⟩,congrArg (push true) E⟩
    · exact ⟨a::(p++[true]),Or.inr ⟨a::p,rfl⟩,congrArg (push a) E⟩

theorem finiteCanon (s : Side) (H : FiniteSide s) : ∃ v, Canonical v ∧ s=pre v zeroSide := by
  obtain ⟨w,rfl⟩ := BB6.F368.WideGate.finitePre H
  exact canonList w

theorem chosenCanonical (vs : List Bool) (v : Bool) (ts : List Bool) (H : Canonical ts) :
    Canonical (inputRight vs v ts) := by
  cases ts with
  | nil =>
    cases v
    · exact Or.inr ⟨rightWords vs,rfl⟩
    · exact Or.inr ⟨rightWords vs++[true],by
        change rightWords vs++[true,true]=(rightWords vs++[true])++[true]
        rw [List.append_assoc]; rfl⟩
  | cons t ts =>
    rcases H with H|⟨p,H⟩
    · contradiction
    · refine Or.inr ⟨rightWords (vs++[v])++false::p,?_⟩
      change rightWords (vs++[v])++false::(t::ts)=_
      rw [H]
      simp only [List.append_assoc,List.cons_append]

theorem canonicalInputSplit (rho : List Bool) (C : Canonical rho)
    (pr : Prefix101 (pre rho zeroSide)) (lg : BB6.F368.RightLanguage.Lang (pre rho zeroSide)) :
    ∃ vs v ts, rho=inputRight vs v ts := by
  obtain ⟨v,vs,T,cs,R,rank,boot,base⟩ := BB6.F368.BufferedEpisode.rightStreamBoot false zeroSide
    (pre rho zeroSide) (preFinite rho) pr lg
  have B : FiniteSide T := by
    rcases base with D|⟨w,D,_⟩
    · have E : T=zeroSide := congrArg pop D
      rw [E]
      exact preFinite []
    · have E : T=pre w zeroSide := congrArg pop D
      rw [E]
      exact preFinite w
  obtain ⟨ts,TS,TT⟩ := finiteCanon T B
  have U : pre rho zeroSide=pre (inputRight vs v ts) zeroSide := by
    rw [inputSide,BB6.F368.PhysicalPath.rightInputSide,←TT]
    exact R
  exact ⟨vs,v,ts,canonicalUnique U C (chosenCanonical _ _ _ TS)⟩

#print axioms canonicalInputSplit
end BB6.F368.CodeWords
