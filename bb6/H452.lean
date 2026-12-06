import Lean

/-
Parts of the case definitions and branch decomposition are adapted from
Google LLC's Cryptids, Apache-2.0, PriorGuarded.lean at ab67d842db2f8a93efec9419fcdcb9ed19f495df.
This standalone check copies the macro definitions, not the original TM bridge.
-/
namespace BB6.H452

inductive ListCounterMode
  | mAR
  | mBR
  | mCL
  | mEL
  | mFL
  deriving DecidableEq, Repr

inductive TokL
  | Z
  | O
  | W
  deriving DecidableEq, Repr

inductive TokR
  | Z
  | O
  | W
  deriving DecidableEq, Repr

structure GLCState (M L R : Type) where
  mode : M
  L : List (L × Nat)
  R : List (R × Nat)

def validSideL : List (TokL × Nat) → Bool
  | [] => true
  | [(.Z, _)] => false
  | [_] => true
  | (.Z, _) :: (.O, _ + 1) :: _ => false
  | (t₁, _) :: (t₂, d₂) :: rest => if t₁ == t₂ then false else validSideL ((t₂, d₂) :: rest)

def validSideR : List (TokR × Nat) → Bool
  | [] => true
  | [(.Z, _)] => false
  | [_] => true
  | (.Z, _) :: (.O, _ + 1) :: _ => false
  | (t₁, _) :: (t₂, d₂) :: rest => if t₁ == t₂ then false else validSideR ((t₂, d₂) :: rest)

def pushOL (cnt : Nat) (xs : List (TokL × Nat)) : List (TokL × Nat) :=
  match cnt with
  | 0 => xs
  | k + 1 =>
    match xs with
    | (.O, d) :: rest => (.O, d + k + 1) :: rest
    | _ => (.O, k) :: xs

def pushWL (cnt : Nat) (xs : List (TokL × Nat)) : List (TokL × Nat) :=
  match cnt with
  | 0 => xs
  | k + 1 =>
    match xs with
    | (.W, d) :: rest => (.W, d + k + 1) :: rest
    | _ => (.W, k) :: xs

def pushZ1L : List (TokL × Nat) → List (TokL × Nat)
  | [] => []
  | (.Z, d) :: rest => (.Z, d + 1) :: rest
  | (.W, d) :: rest => (.Z, 0) :: (.W, d) :: rest
  | (.O, 0) :: rest => (.Z, 0) :: (.O, 0) :: rest
  | (.O, 1) :: rest => pushWL 1 rest
  | (.O, d + 2) :: rest => (.W, 0) :: (.O, d) :: rest

def pushZL (cnt : Nat) (xs : List (TokL × Nat)) : List (TokL × Nat) :=
  match cnt with
  | 0 => xs
  | 1 => pushZ1L xs
  | k + 2 =>
    match pushZ1L xs with
    | [] => []
    | (.Z, d) :: rest => (.Z, d + k + 1) :: rest
    | ys => (.Z, k) :: ys

def pushOR (cnt : Nat) (xs : List (TokR × Nat)) : List (TokR × Nat) :=
  match cnt with
  | 0 => xs
  | k + 1 =>
    match xs with
    | (.O, d) :: rest => (.O, d + k + 1) :: rest
    | _ => (.O, k) :: xs

def pushWR (cnt : Nat) (xs : List (TokR × Nat)) : List (TokR × Nat) :=
  match cnt with
  | 0 => xs
  | k + 1 =>
    match xs with
    | (.W, d) :: rest => (.W, d + k + 1) :: rest
    | _ => (.W, k) :: xs

def pushZ1R : List (TokR × Nat) → List (TokR × Nat)
  | [] => []
  | (.Z, d) :: rest => (.Z, d + 1) :: rest
  | (.W, d) :: rest => (.Z, 0) :: (.W, d) :: rest
  | (.O, 0) :: rest => (.Z, 0) :: (.O, 0) :: rest
  | (.O, 1) :: rest => pushWR 1 rest
  | (.O, d + 2) :: rest => (.W, 0) :: (.O, d) :: rest

def repZOR : Nat → List (TokR × Nat)
  | 0 => []
  | k + 1 => (.Z, 0) :: (.O, 0) :: repZOR k

def push01PairsR : Nat → List (TokR × Nat) → List (TokR × Nat)
  | 0, xs => xs
  | q + 1, xs => repZOR q ++ pushZ1R (pushOR 1 xs)

def tailZL (a : Nat) (Ls : List (TokL × Nat)) : List (TokL × Nat) :=
  match a with | 0 => Ls | a' + 1 => (.Z, a') :: Ls

def tailWL (a : Nat) (Ls : List (TokL × Nat)) : List (TokL × Nat) :=
  match a with | 0 => Ls | a' + 1 => (.W, a') :: Ls

def tailOL (a : Nat) (Ls : List (TokL × Nat)) : List (TokL × Nat) :=
  match a with | 0 => Ls | a' + 1 => (.O, a') :: Ls

def tailZR (a : Nat) (Rs : List (TokR × Nat)) : List (TokR × Nat) :=
  match a with | 0 => Rs | a' + 1 => (.Z, a') :: Rs

def tailWR (a : Nat) (Rs : List (TokR × Nat)) : List (TokR × Nat) :=
  match a with | 0 => Rs | a' + 1 => (.W, a') :: Rs

def tailOR (a : Nat) (Rs : List (TokR × Nat)) : List (TokR × Nat) :=
  match a with | 0 => Rs | a' + 1 => (.O, a') :: Rs

def stepMacro (s : GLCState ListCounterMode TokL TokR) : Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mAR =>
    match s.R with
    | [] => some ⟨.mBR, pushOL 1 s.L, []⟩
    | (.Z, 0) :: Rt => some ⟨.mBR, pushOL 1 s.L, Rt⟩
    | (.Z, d + 1) :: Rt => some ⟨.mCL, pushOL 1 s.L, pushOR 1 (tailZR d Rt)⟩
    | (.O, d) :: Rt => some ⟨.mFL, s.L, pushZ1R (tailOR d Rt)⟩
    | (.W, d) :: Rt =>
      let mm := d / 2
      if d % 2 == 0 then
        some ⟨.mBR, pushWL (2 * mm) (pushZ1L (pushOL 1 s.L)), pushOR 1 Rt⟩
      else
        some ⟨.mAR, pushOL 1 (pushWL (2 * mm + 1) (pushZ1L (pushOL 1 s.L))), Rt⟩
  | .mBR =>
    match s.R with
    | [] => some ⟨.mCL, s.L, [(.O, 0)]⟩
    | (.Z, d) :: Rt => some ⟨.mCL, s.L, pushOR 1 (tailZR d Rt)⟩
    | (.W, d) :: Rt => some ⟨.mCL, s.L, pushOR 3 (tailWR d Rt)⟩
    | (.O, d) :: Rt =>
      let L1 := pushZL (d + 1) s.L
      match Rt with
      | [] => some ⟨.mAR, pushOL 1 L1, []⟩
      | (.Z, 0) :: Rt2 => some ⟨.mAR, pushOL 1 L1, Rt2⟩
      | (.Z, 1) :: Rt2 => some ⟨.mBR, pushOL 2 L1, Rt2⟩
      | (.Z, e + 2) :: Rt2 => some ⟨.mCL, pushOL 2 L1, pushOR 1 (tailZR e Rt2)⟩
      | (.W, e) :: Rt2 =>
        match s.L with
        | [] =>
          if e % 2 == 0 then
            some ⟨.mAR, [(.O, 0), (.W, e)], Rt2⟩
          else
            some ⟨.mBR, [(.W, e)], pushOR 1 Rt2⟩
        | _ :: _ =>
          some ⟨.mFL, pushOL 1 L1, pushZ1R (pushOR 1 (tailWR e Rt2))⟩
      | (.O, _) :: _ => none
  | .mCL =>
    match s.L with
    | [] => some ⟨.mAR, [(.O, 0)], s.R⟩
    | (.Z, d) :: Lt => some ⟨.mAR, pushOL 1 (tailZL d Lt), s.R⟩
    | (.W, d) :: Lt => some ⟨.mAR, pushOL 3 (tailWL d Lt), s.R⟩
    | (.O, 0) :: Lt => some ⟨.mBR, Lt, pushOR 1 s.R⟩
    | (.O, 1) :: Lt => some ⟨.mEL, Lt, pushZ1R (pushOR 1 s.R)⟩
    | (.O, 2) :: Lt =>
      let R1 := pushZ1R (pushZ1R (pushOR 1 s.R))
      match Lt with
      | [] => some ⟨.mCL, [], pushOR 1 R1⟩
      | (.Z, 0) :: Lt2 => some ⟨.mCL, Lt2, pushOR 1 R1⟩
      | (.Z, e + 1) :: Lt2 => some ⟨.mAR, pushOL 1 (tailZL e Lt2), pushOR 1 R1⟩
      | (.W, e) :: Lt2 => some ⟨.mEL, Lt2, pushWR (e + 1) R1⟩
      | (.O, _) :: _ => none
    | (.O, d + 3) :: Lt =>
      some ⟨.mAR, pushOL 1 (pushZ1L (tailOL d Lt)), pushZ1R (pushOR 1 s.R)⟩
  | .mEL =>
    match s.L with
    | [] => some ⟨.mCL, [], pushOR 1 s.R⟩
    | (.Z, 0) :: Lt => some ⟨.mCL, Lt, pushOR 1 s.R⟩
    | (.Z, d + 1) :: Lt => some ⟨.mAR, pushOL 1 (tailZL d Lt), pushOR 1 s.R⟩
    | (.W, d) :: Lt => some ⟨.mEL, Lt, pushWR (d + 1) s.R⟩
    | (.O, 0) :: Lt =>
      let R1 := pushZ1R s.R
      match Lt with
      | [] => some ⟨.mCL, [], pushOR 1 R1⟩
      | (.Z, 0) :: Lt2 => some ⟨.mCL, Lt2, pushOR 1 R1⟩
      | (.Z, e + 1) :: Lt2 => some ⟨.mAR, pushOL 1 (tailZL e Lt2), pushOR 1 R1⟩
      | (.W, e) :: Lt2 => some ⟨.mEL, Lt2, pushWR (e + 1) R1⟩
      | (.O, _) :: _ => none
    | (.O, d + 1) :: Lt =>
      some ⟨.mAR, pushOL 1 (pushZ1L (tailOL d Lt)), s.R⟩
  | .mFL =>
    match s.L with
    | [] => none
    | (.Z, _) :: _ => none
    | (.W, _) :: _ => none
    | (.O, d) :: Lt =>
      let q := d / 2
      if d % 2 == 1 then
        some ⟨.mFL, Lt, push01PairsR (q + 1) s.R⟩
      else
        let R1 := pushOR 1 (push01PairsR q s.R)
        match Lt with
        | [] => some ⟨.mBR, [(.O, 0)], R1⟩
        | (.Z, e) :: Lt2 => some ⟨.mBR, pushOL 1 (tailZL e Lt2), R1⟩
        | (.W, e) :: Lt2 => some ⟨.mBR, pushOL 3 (tailWL e Lt2), R1⟩
        | (.O, _) :: _ => none

abbrev Config := GLCState ListCounterMode TokL TokR

private theorem adjacentL (a b : Nat) (tail : List (TokL × Nat))
    (h : validSideL ((.O,a)::(.O,b)::tail) = true) : False := by
  simp [validSideL] at h

private theorem adjacentR (a b : Nat) (tail : List (TokR × Nat))
    (h : validSideR ((.O,a)::(.O,b)::tail) = true) : False := by
  simp [validSideR] at h

theorem noneOnlyF (s : Config) (hvL : validSideL s.L = true)
    (hvR : validSideR s.R = true) (hnone : stepMacro s = none) :
    s.mode = .mFL := by
  rcases s with ⟨m, L, R⟩
  cases m with
  | mAR =>
    cases R with
    | nil => simp [stepMacro] at hnone
    | cons rR Rt =>
      rcases rR with ⟨tR, d⟩
      cases tR with
      | Z => cases d <;> simp [stepMacro] at hnone
      | O => simp [stepMacro] at hnone
      | W => by_cases h : d % 2 == 0 <;> simp [stepMacro, h] at hnone
  | mBR =>
    cases R with
    | nil => simp [stepMacro] at hnone
    | cons rR Rt =>
      rcases rR with ⟨tR, d⟩
      cases tR with
      | Z => simp [stepMacro] at hnone
      | W => simp [stepMacro] at hnone
      | O =>
        cases Rt with
        | nil => simp [stepMacro] at hnone
        | cons r2 Rt2 =>
          rcases r2 with ⟨t2, e⟩
          cases t2 with
          | O => exact False.elim (adjacentR _ _ _ hvR)
          | Z => cases e with | zero => simp [stepMacro] at hnone | succ e1 => cases e1 <;> simp [stepMacro] at hnone
          | W => cases L with
            | nil => by_cases h : e % 2 == 0 <;> simp [stepMacro, h] at hnone
            | cons _ _ => simp [stepMacro] at hnone
  | mCL =>
    cases L with
    | nil => simp [stepMacro] at hnone
    | cons rL Lt =>
      rcases rL with ⟨tL, d⟩
      cases tL with
      | Z => simp [stepMacro] at hnone
      | W => simp [stepMacro] at hnone
      | O =>
        cases d with
        | zero => simp [stepMacro] at hnone
        | succ d1 => cases d1 with
          | zero => simp [stepMacro] at hnone
          | succ d2 => cases d2 with
            | succ _ => simp [stepMacro] at hnone
            | zero => cases Lt with
              | nil => simp [stepMacro] at hnone
              | cons r2 Lt2 => rcases r2 with ⟨t2, e⟩; cases t2 with
                | O => exact False.elim (adjacentL _ _ _ hvL)
                | Z => cases e <;> simp [stepMacro] at hnone
                | W => simp [stepMacro] at hnone
  | mEL =>
    cases L with
    | nil => simp [stepMacro] at hnone
    | cons rL Lt =>
      rcases rL with ⟨tL, d⟩
      cases tL with
      | Z => cases d <;> simp [stepMacro] at hnone
      | W => simp [stepMacro] at hnone
      | O => cases d with
        | succ _ => simp [stepMacro] at hnone
        | zero => cases Lt with
          | nil => simp [stepMacro] at hnone
          | cons r2 Lt2 => rcases r2 with ⟨t2, e⟩; cases t2 with
            | O => exact False.elim (adjacentL _ _ _ hvL)
            | Z => cases e <;> simp [stepMacro] at hnone
            | W => simp [stepMacro] at hnone
  | mFL => rfl

/-- An odd record field corresponds to an even actual multiplicity. -/
theorem evenRunPops (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hd : d % 2 = 1) :
    stepMacro (⟨.mFL, (.O,d)::L, R⟩ : Config) =
      some ⟨.mFL, L, push01PairsR (d/2+1) R⟩ := by
  simp [stepMacro, hd]

theorem evenRunStopsNext (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hd : d % 2 = 1) (hv : validSideL ((.O,d)::L) = true) :
    (stepMacro (⟨.mFL, (.O,d)::L, R⟩ : Config)).bind stepMacro = none := by
  rw [evenRunPops d L R hd]
  cases L with
  | nil => rfl
  | cons p tail =>
    rcases p with ⟨t, e⟩
    cases t with
    | O => exact False.elim (adjacentL d e tail hv)
    | Z => rfl
    | W => rfl

#print axioms noneOnlyF
#print axioms evenRunStopsNext

/-- Existential right-stack head; no constraints on the unread tail. -/
def StartsO (xs : List (TokR × Nat)) : Prop :=
  ∃ e tail, xs = (.O,e)::tail

theorem startsO_pushOne (R : List (TokR × Nat)) : StartsO (pushOR 1 R) := by
  cases R with
  | nil => exact ⟨0, [], rfl⟩
  | cons p tail =>
    rcases p with ⟨t,d⟩
    cases t with
    | O => exact ⟨d+1, tail, rfl⟩
    | Z => exact ⟨0, (.Z,d)::tail, rfl⟩
    | W => exact ⟨0, (.W,d)::tail, rfl⟩

def macro3 (s : Config) : Option Config :=
  ((stepMacro s).bind stepMacro).bind stepMacro

def macro4 (s : Config) : Option Config :=
  (stepMacro s).bind macro3

theorem badA (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hr : StartsO R) (hd : d % 2 = 1) (hv : validSideL ((.O,d)::L) = true) :
    macro3 ⟨.mAR, (.O,d)::L, R⟩ = none := by
  rcases hr with ⟨e, rTail, rfl⟩
  change (stepMacro ⟨.mFL, (.O,d)::L, pushZ1R (tailOR e rTail)⟩).bind stepMacro = none
  exact evenRunStopsNext d L _ hd hv

theorem badC_Z1O1 (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hr : StartsO R) (hv : validSideL ((.O,1)::L) = true) :
    macro4 ⟨.mCL, (.Z,0)::(.O,0)::L, R⟩ = none := by
  change macro3 ⟨.mAR, (.O,1)::L, R⟩ = none
  exact badA 1 L R hr (by decide) hv

theorem badC_W1Oodd (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hr : StartsO R) (hd : d % 2 = 0)
    (hv : validSideL ((.O,d+3)::L) = true) :
    macro4 ⟨.mCL, (.W,0)::(.O,d)::L, R⟩ = none := by
  change macro3 ⟨.mAR, (.O,d+3)::L, R⟩ = none
  exact badA (d+3) L R hr (by omega) hv

theorem badC_O3Z2O1 (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hv : validSideL ((.O,1)::L) = true) :
    macro4 ⟨.mCL, (.O,2)::(.Z,1)::(.O,0)::L, R⟩ = none := by
  change macro3 ⟨.mAR, (.O,1)::L, pushOR 1 (pushZ1R (pushZ1R (pushOR 1 R)))⟩ = none
  exact badA 1 L _ (startsO_pushOne _) (by decide) hv

theorem badE_Z2O1 (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hv : validSideL ((.O,1)::L) = true) :
    macro4 ⟨.mEL, (.Z,1)::(.O,0)::L, R⟩ = none := by
  change macro3 ⟨.mAR, (.O,1)::L, pushOR 1 R⟩ = none
  exact badA 1 L _ (startsO_pushOne _) (by decide) hv

theorem badE_O1Z2O1 (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hv : validSideL ((.O,1)::L) = true) :
    macro4 ⟨.mEL, (.O,0)::(.Z,1)::(.O,0)::L, R⟩ = none := by
  change macro3 ⟨.mAR, (.O,1)::L, pushOR 1 (pushZ1R R)⟩ = none
  exact badA 1 L _ (startsO_pushOne _) (by decide) hv

#print axioms badC_Z1O1
#print axioms badC_W1Oodd
#print axioms badC_O3Z2O1
#print axioms badE_Z2O1
#print axioms badE_O1Z2O1

/-- First leg of the two-macro C-to-B left-adjacency precursor. -/
theorem cShortPrecursor (e : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mCL, (.O,0)::(.Z,0)::(.O,0)::L, (.O,e)::R⟩ =
      some ⟨.mBR, (.Z,0)::(.O,0)::L, (.O,e+1)::R⟩ := by
  rfl

/-- The B write consumes an O-run of length at least two on the right and
    lengthens the left zero immediately before its single O. -/
theorem bExtendsPrecursor (e : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hv : validSideR ((.O,e+1)::R) = true) :
    ∃ s : Config, ∃ d : Nat,
      stepMacro ⟨.mBR, (.Z,0)::(.O,0)::L, (.O,e+1)::R⟩ = some s ∧
        s.L = (.O,d)::(.Z,e+2)::(.O,0)::L := by
  have hz : pushZL (e+1+1) ((.Z,0)::(.O,0)::L) = (.Z,e+2)::(.O,0)::L := by
    change (TokL.Z,1+e+1)::(.O,0)::L = (.Z,e+2)::(.O,0)::L
    have h : 1+e+1 = e+2 := by omega
    rw [h]
  cases R with
  | nil => exact ⟨_, 0, rfl, by change pushOL 1 (pushZL (e+1+1) ((.Z,0)::(.O,0)::L)) = _; rw [hz] <;> rfl⟩
  | cons p tail =>
    rcases p with ⟨t,n⟩
    cases t with
    | O => exact False.elim (adjacentR _ _ _ hv)
    | W => exact ⟨_, 0, rfl, by change pushOL 1 (pushZL (e+1+1) ((.Z,0)::(.O,0)::L)) = _; rw [hz] <;> rfl⟩
    | Z =>
      cases n with
      | zero => exact ⟨_, 0, rfl, by change pushOL 1 (pushZL (e+1+1) ((.Z,0)::(.O,0)::L)) = _; rw [hz] <;> rfl⟩
      | succ n =>
        cases n with
        | zero => exact ⟨_, 1, rfl, by change pushOL 2 (pushZL (e+1+1) ((.Z,0)::(.O,0)::L)) = _; rw [hz] <;> rfl⟩
        | succ n => exact ⟨_, 1, rfl, by change pushOL 2 (pushZL (e+1+1) ((.Z,0)::(.O,0)::L)) = _; rw [hz] <;> rfl⟩

theorem cFourPrecursor (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mCL, (.O,3)::(.Z,0)::(.O,0)::L, R⟩ =
      some ⟨.mAR, (.O,0)::(.Z,1)::(.O,0)::L, pushZ1R (pushOR 1 R)⟩ := by
  rfl

theorem eTwoPrecursor (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mEL, (.O,1)::(.Z,0)::(.O,0)::L, R⟩ =
      some ⟨.mAR, (.O,0)::(.Z,1)::(.O,0)::L, R⟩ := by
  rfl

#print axioms cShortPrecursor
#print axioms bExtendsPrecursor
#print axioms cFourPrecursor
#print axioms eTwoPrecursor

end BB6.H452
