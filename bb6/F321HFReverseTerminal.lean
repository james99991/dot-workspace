import F321HFReverseLedger

set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace BB6.F321

def hfHighFactor (g : Nat) (l : HFReverseLedger) : HFReverseLedger :=
  ⟨2^g*l.alpha,2^g*(l.beta+l.alpha*g),2^g*l.delta,l.sigma+g⟩

private theorem hfHighFactorCommute (g : Nat) (l : HFReverseLedger) (b : HFBlock) :
    hfReversePush (hfHighFactor g l) b=hfHighFactor g (hfReversePush l b) := by
  cases b <;> cases l <;> simp only [hfReversePush,hfHighFactor] <;> congr 1 <;> grind

private theorem hfHighFactorFold (bs : List HFBlock) (g : Nat) (l : HFReverseLedger) :
    bs.foldl hfReversePush (hfHighFactor g l)=hfHighFactor g (bs.foldl hfReversePush l) := by
  induction bs generalizing l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldl_cons,List.foldl_cons,hfHighFactorCommute,ih]

/-- Pull a terminal High length out of an arbitrary backward
word. The generated coefficient of g is exactly alpha of the
remaining word, not a sampled fit. -/
theorem hfTerminalHighLedger {g : Nat} {inner : List HFBlock} {s t : Nat × Nat}
    (R : HFReverseRun (.high g::inner) t s) :
    ∃ Z, 3≤Z ∧ hfD t=2^g*Z ∧
      let l := hfReverseFold inner
      (l.alpha*2^g+1)*Z+l.alpha*(t.1+2)=l.delta*hfD s+l.alpha*g+l.beta := by
  let l := hfReverseFold inner
  have high : ∃ Z, 3≤Z ∧ hfD t=2^g*Z := by
    cases R with
    | cons E rest =>
      refine ⟨_,?_,(hfHighBlockEdges E).2⟩
      unfold hfD
      omega
  obtain ⟨Z,zp,Zeq⟩ := high
  have H := (hfReverseFoldSound R).2
  have seed : hfReversePush hfReverseSeed (.high g)=hfHighFactor g hfReverseSeed := by
    simp [hfReversePush,hfHighFactor,hfReverseSeed]
  unfold hfReverseFold at H
  rw [List.foldl_cons,seed,hfHighFactorFold] at H
  change (2^g*l.delta)*hfD s+2^g*(l.beta+l.alpha*g)=hfD t+(2^g*l.alpha)*hfSum t at H
  have T : hfSum t=(t.1+2)+hfD t := by unfold hfSum hfD; omega
  rw [T,Zeq] at H
  have E : 2^g*(l.delta*hfD s+l.alpha*g+l.beta)=
      2^g*((l.alpha*2^g+1)*Z+l.alpha*(t.1+2)) := by
    clear R seed T Zeq zp
    grind
  exact ⟨Z,zp,Zeq,(Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) E).symm⟩

def hfLogDelta : List HFBlock → Nat
  | [] => 0
  | .high n::rest => n+hfLogDelta rest
  | .far n::rest => 2*n+hfLogDelta rest

def hfFarCount : List HFBlock → Nat
  | [] => 0
  | .high _::rest => hfFarCount rest
  | .far n::rest => n+hfFarCount rest

theorem hfLogDeltaFarCount (bs : List HFBlock) : 2*hfFarCount bs≤hfLogDelta bs := by
  induction bs with
  | nil => decide
  | cons a rest ih => cases a <;> simp only [hfLogDelta,hfFarCount] <;> omega

private theorem hfDeltaWidthAux (bs : List HFBlock) (l : HFReverseLedger) :
    (bs.foldl hfReversePush l).delta=2^(hfLogDelta bs)*l.delta := by
  induction bs generalizing l with
  | nil => simp [hfLogDelta]
  | cons a rest ih =>
    rw [List.foldl_cons,ih]
    cases a with
    | high n =>
      simp only [hfLogDelta,hfReversePush,Nat.pow_add]
      ac_rfl
    | far n =>
      simp only [hfLogDelta,hfReversePush,Nat.pow_add]
      rw [Nat.pow_mul]
      change 2^(hfLogDelta rest)*(4^n*l.delta)=4^n*2^(hfLogDelta rest)*l.delta
      ac_rfl

theorem hfDeltaWidth (bs : List HFBlock) :
    (hfReverseFold bs).delta=2^(hfLogDelta bs) := by
  unfold hfReverseFold
  rw [hfDeltaWidthAux]
  simp [hfReverseSeed]

theorem hfFarDeltaFour {bs : List HFBlock} (someFar : 0<hfFarCount bs) :
    ∃ q, (hfReverseFold bs).delta=4*2^q := by
  have D := hfLogDeltaFarCount bs
  have L : 2≤hfLogDelta bs := by omega
  refine ⟨hfLogDelta bs-2,?_⟩
  rw [hfDeltaWidth]
  have E : hfLogDelta bs=2+(hfLogDelta bs-2) := by omega
  conv => lhs; rw [E,Nat.pow_add]

private theorem hfAlphaMonotone (bs : List HFBlock) (l : HFReverseLedger) :
    l.alpha≤(bs.foldl hfReversePush l).alpha := by
  induction bs generalizing l with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    rw [List.foldl_cons]
    apply Nat.le_trans _ (ih _)
    cases a <;> simp [hfReversePush]

private theorem hfPositiveAlphaAux (bs : List HFBlock) (l : HFReverseLedger)
    (bl : HFReverseBounds l) (someFar : 0<hfFarCount bs) :
    0<(bs.foldl hfReversePush l).alpha := by
  induction bs generalizing l with
  | nil => simp [hfFarCount] at someFar
  | cons a rest ih =>
    rw [List.foldl_cons]
    cases a with
    | high n => exact ih _ (hfReversePushBounds l _ bl) someFar
    | far n =>
      by_cases last : n=0
      · subst n
        apply ih _ (hfReversePushBounds l _ bl)
        simpa [hfFarCount] using someFar
      · have d : 0<l.delta := by have H := bl.1; omega
        have pow := Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) (show 1≤n by omega)
        have q : 0<4^n-1 := by omega
        have α : 0<(hfReversePush l (.far n)).alpha :=
          Nat.lt_of_lt_of_le (Nat.mul_pos d q) (Nat.le_add_left _ _)
        exact Nat.lt_of_lt_of_le α (hfAlphaMonotone rest _)

theorem hfPositiveAlpha {bs : List HFBlock} (someFar : 0<hfFarCount bs) :
    0<(hfReverseFold bs).alpha :=
  hfPositiveAlphaAux bs hfReverseSeed (by unfold HFReverseBounds hfReverseSeed; decide) someFar

private theorem powFourModThreeHF (n : Nat) : 4^n%3=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

private theorem hfTernaryAux (bs : List HFBlock) (l : HFReverseLedger)
    (α : 3∣l.alpha) (β : 3∣l.beta) :
    3∣(bs.foldl hfReversePush l).alpha ∧ 3∣(bs.foldl hfReversePush l).beta := by
  induction bs generalizing l with
  | nil => exact ⟨α,β⟩
  | cons a rest ih =>
    rw [List.foldl_cons]
    cases a with
    | high n => exact ih _ α β
    | far n =>
      have M := Nat.mod_add_div (4^n) 3
      rw [powFourModThreeHF] at M
      have F : 3∣4^n-1 := ⟨4^n/3, by omega⟩
      have S : 3∣6*n*4^n := ⟨2*n*4^n,by rw [←Nat.mul_assoc 3 (2*n) (4^n),←Nat.mul_assoc 3 2 n]⟩
      apply ih _
      · exact Nat.dvd_add α (Nat.dvd_trans F (Nat.dvd_mul_left _ _))
      · exact Nat.dvd_add β (Nat.dvd_trans
          (Nat.dvd_add (Nat.dvd_trans F (Nat.dvd_mul_right _ _)) S)
          (Nat.dvd_mul_left _ _))

theorem hfReverseTernary (bs : List HFBlock) :
    3∣(hfReverseFold bs).alpha ∧ 3∣(hfReverseFold bs).beta :=
  hfTernaryAux bs hfReverseSeed (by decide) (by decide)

#print axioms hfTerminalHighLedger
#print axioms hfFarDeltaFour
#print axioms hfPositiveAlpha
#print axioms hfReverseTernary
end BB6.F321
