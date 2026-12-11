import F321HFReverseTerminal
import F321G12ReverseGeometry

namespace BB6.F321

def hfHighTotal : List HFBlock → Nat
  | [] => 0
  | .high n::rest => n+hfHighTotal rest
  | .far _::rest => hfHighTotal rest

def hfHighGroups : List HFBlock → Nat
  | [] => 0
  | .high _::rest => 1+hfHighGroups rest
  | .far _::rest => hfHighGroups rest

private theorem hfSigmaExactAux (bs : List HFBlock) (l : HFReverseLedger) :
    (bs.foldl hfReversePush l).sigma=l.sigma+hfHighTotal bs+6*hfFarCount bs := by
  induction bs generalizing l with
  | nil => simp [hfHighTotal,hfFarCount]
  | cons a rest ih =>
    rw [List.foldl_cons,ih]
    cases a <;> simp only [hfReversePush,hfHighTotal,hfFarCount] <;> omega

theorem hfSigmaExact (bs : List HFBlock) :
    (hfReverseFold bs).sigma=hfHighTotal bs+6*hfFarCount bs := by
  unfold hfReverseFold
  rw [hfSigmaExactAux]
  simp [hfReverseSeed]

/-- Every High block in an actual word ending below 3·2^h is
shorter than h: its starting shifted second counter is at least 3. -/
theorem hfHighLengthsLt {h : Nat} {bs : List HFBlock} {s t : Nat × Nat}
    (R : HFReverseRun bs t s) :
    hfSum t<3*2^h → ∀ n, HFBlock.high n∈bs → n<h := by
  induction R with
  | nil => simp
  | @cons b rest src mid dst E tail ih =>
    intro cap n mem
    rw [List.mem_cons] at mem
    rcases mem with head|N
    · subst b
      have D := (hfHighBlockEdges E).2
      have E0 : 3≤hfD mid := by unfold hfD; omega
      have E1 : hfD dst≤hfSum dst := by unfold hfD hfSum; omega
      by_cases over : h≤n
      · have P := Nat.mul_le_mul_right (hfD mid) (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) over)
        have Q := Nat.mul_le_mul_left (2^h) E0
        rw [←D] at P
        omega
      · omega
    · have midLe : hfSum mid≤hfSum dst := by
        cases b with
        | high n =>
          have P := (hfHighBlockEdges E).1
          omega
        | far n =>
          have P := (hfFarBlockEdges E).1
          omega
      exact ih (Nat.lt_of_le_of_lt midLe cap) n N

private theorem hfBoundHighSum {h : Nat} (bs : List HFBlock)
    (bound : ∀ n, HFBlock.high n∈bs → n<h) :
    hfHighTotal bs≤(h-1)*hfHighGroups bs := by
  induction bs with
  | nil => simp [hfHighTotal,hfHighGroups]
  | cons a rest ih =>
    have H := ih (fun n mem => bound n (List.mem_cons_of_mem _ mem))
    cases a with
    | high n =>
      have B := bound n (List.mem_cons_self)
      simp only [hfHighTotal,hfHighGroups,Nat.mul_add,Nat.mul_one]
      omega
    | far n => exact H

/-- A symbolic sufficient condition for the small-mass guard.
It covers unbounded numbers of Far moves as h increases. -/
theorem g12ReverseGuardFromFarCount {h W : Nat} {bs : List HFBlock} {s t : Nat × Nat}
    (R : HFReverseRun bs t s) (win : G12MassWindow h W (hfSum t))
    (hm : 1≤h) (groups : hfHighGroups bs≤hfFarCount bs)
    (moves : 131072*((h+5)*hfFarCount bs)≤2^h) :
    131072*(hfReverseFold bs).sigma≤2^h := by
  have cap : hfSum t<3*2^h := by have H := win.upper; omega
  have HS := hfBoundHighSum bs (hfHighLengthsLt R cap)
  have G := Nat.mul_le_mul_left (h-1) groups
  have S : (hfReverseFold bs).sigma≤(h+5)*hfFarCount bs := by
    rw [hfSigmaExact]
    have K : (h+5)*hfFarCount bs=(h-1)*hfFarCount bs+6*hfFarCount bs := by
      rw [←Nat.add_mul,show h-1+6=h+5 by omega]
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left 131072 S) moves

/-- Alternating positive blocks, read backward, whose first
forward block is Far. The tag is true exactly when the most
recent reverse prepend was a Far. -/
inductive HFBackGroups : List HFBlock → Bool → Prop
  | single {m : Nat} : 0<m → HFBackGroups [.far m] true
  | high {n : Nat} {rest : List HFBlock} :
      0<n → HFBackGroups rest true → HFBackGroups (.high n::rest) false
  | far {m : Nat} {rest : List HFBlock} :
      0<m → HFBackGroups rest false → HFBackGroups (.far m::rest) true

theorem hfBackGroupCount {bs : List HFBlock} {tag : Bool} (canonical : HFBackGroups bs tag) :
    hfHighGroups bs+(if tag then 1 else 0)≤hfFarCount bs := by
  induction canonical with
  | single pos => simpa [hfHighGroups,hfFarCount] using (Nat.succ_le_of_lt pos)
  | high pos rest ih =>
    simp [hfHighGroups,hfFarCount] at ih ⊢
    omega
  | far pos rest ih =>
    simp [hfHighGroups,hfFarCount] at ih ⊢
    omega

theorem g12ReverseGuardFromCanonicalFarCount {h W : Nat} {bs : List HFBlock}
    {s t : Nat × Nat} {tag : Bool}
    (R : HFReverseRun bs t s) (win : G12MassWindow h W (hfSum t))
    (hm : 1≤h) (canonical : HFBackGroups bs tag)
    (moves : 131072*((h+5)*hfFarCount bs)≤2^h) :
    131072*(hfReverseFold bs).sigma≤2^h := by
  have H := hfBackGroupCount canonical
  exact g12ReverseGuardFromFarCount R win hm (by omega) moves

#print axioms g12ReverseGuardFromCanonicalFarCount
#print axioms hfSigmaExact
#print axioms hfHighLengthsLt
#print axioms g12ReverseGuardFromFarCount
end BB6.F321
