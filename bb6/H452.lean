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


/- Pinned source finite guard, copied below verbatim except for Nat notation.
   The following lemmas quantify over arbitrary stack tails. -/
def rPush (r : Fin 8) (b : Fin 2) : Fin 8 :=
  cond (Nat.beq b.val 0)
    (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (5 : Fin 8) (4 : Fin 8)) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (4 : Fin 8) (5 : Fin 8)) (cond (Nat.beq r.val 0) (0 : Fin 8) (2 : Fin 8))))
    (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (7 : Fin 8) (6 : Fin 8)) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (6 : Fin 8) (7 : Fin 8)) (cond (Nat.beq r.val 0) (1 : Fin 8) (3 : Fin 8))))

def dfaStep (c : Fin 22) (b : Fin 2) : Fin 22 :=
  cond (Nat.beq b.val 0)
    (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) (2 : Fin 22) (cond (Nat.beq c.val 20) (4 : Fin 22) (17 : Fin 22))) (cond (Nat.beq c.val 16) (17 : Fin 22) (cond (Nat.beq c.val 17) (15 : Fin 22) (11 : Fin 22)))) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) (6 : Fin 22) (cond (Nat.beq c.val 14) (18 : Fin 22) (4 : Fin 22))) (cond (Nat.beq c.val 11) (15 : Fin 22) (17 : Fin 22)))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) (11 : Fin 22) (cond (Nat.beq c.val 9) (2 : Fin 22) (14 : Fin 22))) (cond (Nat.beq c.val 5) (4 : Fin 22) (cond (Nat.beq c.val 6) (8 : Fin 22) (2 : Fin 22)))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) (4 : Fin 22) (cond (Nat.beq c.val 3) (6 : Fin 22) (4 : Fin 22))) (cond (Nat.beq c.val 0) (0 : Fin 22) (2 : Fin 22)))))
    (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) (13 : Fin 22) (cond (Nat.beq c.val 20) (4 : Fin 22) (13 : Fin 22))) (cond (Nat.beq c.val 16) (4 : Fin 22) (cond (Nat.beq c.val 17) (16 : Fin 22) (21 : Fin 22)))) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) (7 : Fin 22) (cond (Nat.beq c.val 14) (19 : Fin 22) (20 : Fin 22))) (cond (Nat.beq c.val 11) (16 : Fin 22) (13 : Fin 22)))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) (12 : Fin 22) (cond (Nat.beq c.val 9) (13 : Fin 22) (7 : Fin 22))) (cond (Nat.beq c.val 5) (4 : Fin 22) (cond (Nat.beq c.val 6) (9 : Fin 22) (10 : Fin 22)))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) (5 : Fin 22) (cond (Nat.beq c.val 3) (7 : Fin 22) (4 : Fin 22))) (cond (Nat.beq c.val 0) (1 : Fin 22) (3 : Fin 22)))))

def accMode (m : ListCounterMode) (r : Fin 8) (c : Fin 22) : Bool :=
  match m with
  | .mAR => (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.beq r.val 6) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) true) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true (cond (Nat.beq c.val 14) true false)) true)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) true (cond (Nat.beq c.val 5) false true)) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) true))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false))) false) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) false (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false))) (cond (Nat.beq r.val 0) false (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) false (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true (cond (Nat.beq c.val 14) true false)) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false true) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) (cond (Nat.beq c.val 0) true false)))))))
  | .mBR => (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.beq r.val 6) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) true (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) (cond (Nat.beq c.val 5) true false)) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) true (cond (Nat.beq c.val 16) true (cond (Nat.beq c.val 17) false true))) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true (cond (Nat.beq c.val 14) true false)) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) true (cond (Nat.beq c.val 5) true (cond (Nat.beq c.val 6) true false))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) true)))) (cond (Nat.beq r.val 4) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false true) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) false true))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) (cond (Nat.beq c.val 0) false true)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) false true))) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true)))))) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) false)) false) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) true (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false true) (cond (Nat.beq c.val 5) true false)) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) true)))) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) (cond (Nat.beq c.val 0) false true)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) true false)) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) true false)))))))
  | .mCL => (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.beq r.val 6) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false)) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) false true))) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true))))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false))) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false)) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true))))) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) false (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false)) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true)))))))
  | .mEL => (cond (Nat.ble 4 r.val) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false (cond (Nat.beq c.val 14) true false)) false)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) false)) (cond (Nat.ble 2 r.val) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false (cond (Nat.beq c.val 14) true false)) false)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) false)) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) false (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) false)) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false (cond (Nat.beq c.val 14) true false)) false)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) false)))))
  | .mFL => (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.beq r.val 6) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false true)) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false true) (cond (Nat.beq c.val 11) true false))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) true false) (cond (Nat.beq c.val 0) true false)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false true)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) true false))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) false) false))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) true false))) false) false)) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) true false))) false) false) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false true)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) true false))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) false) false))) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) true false))) false) false) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) true false))) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) true false))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) false) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) true false) false))))))

def rStepW (r : Fin 8) : Fin 8 :=
  rPush (rPush (rPush r 1) 1) 0

def rStepRec (r : Fin 8) (t : TokL) (d : Nat) : Fin 8 :=
  match t with
  | .Z => match d with
          | 0 => rPush r 0
          | _ => rPush (rPush r 0) 0
  | .O => match d with
          | 0 => rPush r 1
          | 1 => rPush (rPush r 1) 1
          | _ => rPush (rPush (rPush r 1) 1) 1
  | .W => rStepW r

def dfaL : List (TokL × Nat) → Fin 8
  | [] => 0
  | (t, d) :: rest => rStepRec (dfaL rest) t d

def dfaStepW (c : Fin 22) : Fin 22 :=
  dfaStep (dfaStep (dfaStep c 1) 1) 0

def dfaStepRec (c : Fin 22) (t : TokR) (d : Nat) : Fin 22 :=
  match t with
  | .Z => match d with
          | 0 => dfaStep c 0
          | 1 => dfaStep (dfaStep c 0) 0
          | 2 => dfaStep (dfaStep (dfaStep c 0) 0) 0
          | 3 => dfaStep (dfaStep (dfaStep (dfaStep c 0) 0) 0) 0
          | _ => dfaStep (dfaStep (dfaStep (dfaStep (dfaStep c 0) 0) 0) 0) 0
  | .O => match d with
          | 0 => dfaStep c 1
          | 1 => dfaStep (dfaStep c 1) 1
          | d' + 2 =>
            let c3 := dfaStep (dfaStep (dfaStep c 1) 1) 1
            if d' % 2 == 0 then c3 else dfaStep c3 1
  | .W => match d with
          | 0 => dfaStepW c
          | _ => dfaStepW (dfaStepW c)

def dfaR : List (TokR × Nat) → Fin 22
  | [] => 0
  | (t, d) :: rest => dfaStepRec (dfaR rest) t d


private theorem leftSaturates : ∀ r : Fin 8, rPush (rPush (rPush r 1) 1) 1 = 7 := by
  decide

private theorem a7NotZero : ∀ c : Fin 22, accMode .mAR 7 (dfaStep c 0) = false := by
  decide

private theorem a7NotTwoOnes : ∀ c : Fin 22,
    accMode .mAR 7 (dfaStep (dfaStep c 1) 1) = false := by
  decide

theorem aLongLeftForcesRightOne (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : accMode .mAR (dfaL ((.O, d + 2) :: L)) (dfaR R) = true) :
    ∃ R', R = (.O, 0) :: R' := by
  change accMode .mAR (rPush (rPush (rPush (dfaL L) 1) 1) 1) (dfaR R) = true at h
  rw [leftSaturates] at h
  rcases R with _ | ⟨⟨t, k⟩, Rt⟩
  · have hf : accMode .mAR 7 0 = false := by decide
    simp [dfaR, hf] at h
  · cases t with
    | Z =>
      rcases k with _ | _ | _ | _ | k <;>
        simp [dfaR, dfaStepRec, a7NotZero] at h
    | W =>
      cases k <;> simp [dfaR, dfaStepRec, dfaStepW, a7NotZero] at h
    | O =>
      rcases k with _ | _ | k
      · exact ⟨Rt, rfl⟩
      · simp [dfaR, dfaStepRec, a7NotTwoOnes] at h
      · by_cases hk : k % 2 == 0 <;> simp [dfaR, dfaStepRec, hk, a7NotTwoOnes] at h

theorem fLongLeftForcesNonemptyRight (d : Nat) (L : List (TokL × Nat))
    (h : accMode .mFL (dfaL ((.O, d + 2) :: L)) (dfaR []) = true) : False := by
  change accMode .mFL (rPush (rPush (rPush (dfaL L) 1) 1) 1) 0 = true at h
  rw [leftSaturates] at h
  have hf : accMode .mFL 7 0 = false := by decide
  simp [hf] at h

#print axioms aLongLeftForcesRightOne
#print axioms fLongLeftForcesNonemptyRight


/-- Left stack after the odd, three-one F move. -/
def fThreeLeft : List (TokL × Nat) → List (TokL × Nat)
  | [] => [(.O, 0)]
  | (.Z, e) :: Lt => pushOL 1 (tailZL e Lt)
  | (.W, e) :: Lt => pushOL 3 (tailWL e Lt)
  | (.O, _) :: _ => [] -- impossible under the canonical guard

/-- A with exactly three left ones visits F, then B, then returns to
A. The original right O1 has been consumed and replaced before
the (incremented or newly inserted) right zero run. -/
theorem aThreeSweep (L : List (TokL × Nat)) (R Rt : List (TokR × Nat)) (z : Nat)
    (hv : validSideL ((.O, 2) :: L) = true)
    (hz : pushZ1R R = (.Z, z) :: Rt) :
    (stepMacro ⟨.mAR, (.O, 2) :: L, (.O, 0) :: R⟩).bind
      (fun s => (stepMacro s).bind stepMacro) =
    some ⟨.mAR, pushOL 1 (pushZ1L (fThreeLeft L)), (.O, 0) :: (.Z, z) :: Rt⟩ := by
  change (stepMacro ⟨.mFL, (.O, 2) :: L, pushZ1R R⟩).bind stepMacro = _
  rw [hz]
  rcases L with _ | ⟨⟨t, d⟩, Lt⟩
  · rfl
  · cases t with
    | O => exact (adjacentL 2 d Lt hv).elim
    | Z => rfl
    | W => rfl

private theorem oAfterSingleZero (n : Nat) (L : List (TokL × Nat)) :
    ∃ Lt, pushOL 1 (pushZ1L ((.O, n) :: L)) = (.O, 0) :: Lt := by
  rcases n with _ | _ | n
  · exact ⟨_, rfl⟩
  · rcases L with _ | ⟨⟨t, d⟩, Lt⟩
    · exact ⟨_, rfl⟩
    · cases t <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem oAfterPositiveWrite (k : Nat) (L : List (TokL × Nat)) :
    ∃ n Lt, pushOL (k + 1) L = (.O, n) :: Lt := by
  rcases L with _ | ⟨⟨t, d⟩, Lt⟩
  · exact ⟨_, _, rfl⟩
  · cases t <;> exact ⟨_, _, rfl⟩

theorem aThreeSweepReturnsLeftOne (L : List (TokL × Nat))
    (hv : validSideL ((.O, 2) :: L) = true) :
    ∃ Lt, pushOL 1 (pushZ1L (fThreeLeft L)) = (.O, 0) :: Lt := by
  rcases L with _ | ⟨⟨t, d⟩, Lt⟩
  · exact ⟨_, rfl⟩
  · cases t with
    | O => exact (adjacentL 2 d Lt hv).elim
    | Z =>
      obtain ⟨n, xs, h⟩ := oAfterPositiveWrite 0 (tailZL d Lt)
      change ∃ ys, pushOL 1 (pushZ1L (pushOL 1 (tailZL d Lt))) = (.O, 0) :: ys
      rw [h]
      exact oAfterSingleZero n xs
    | W =>
      obtain ⟨n, xs, h⟩ := oAfterPositiveWrite 2 (tailWL d Lt)
      change ∃ ys, pushOL 1 (pushZ1L (pushOL 3 (tailWL d Lt))) = (.O, 0) :: ys
      rw [h]
      exact oAfterSingleZero n xs

#print axioms aThreeSweep
#print axioms aThreeSweepReturnsLeftOne


/-- An E self-loop stripping O1 W sets, rather than increments, the
right W head. Counts in this file are actual multiplicity minus one. -/
theorem eStripOneWordResetsRight (k j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mEL, (.O, 0) :: (.W, k) :: L, (.W, j) :: R⟩ =
      some ⟨.mEL, L, (.W, k) :: (.Z, 0) :: (.W, j) :: R⟩ := by
  rfl

theorem eStripWordAddsRight (k j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mEL, (.W, k) :: L, (.W, j) :: R⟩ =
      some ⟨.mEL, L, (.W, j + k + 1) :: R⟩ := by
  rfl

theorem cWordRightOneFromSuccessorGuard (k : Nat) (L : List (TokL × Nat))
    (R : List (TokR × Nat))
    (h : accMode .mAR (dfaL (pushOL 3 (tailWL k L))) (dfaR R) = true) :
    ∃ R', R = (.O, 0) :: R' := by
  have hw : ∃ n xs, pushOL 3 (tailWL k L) = (.O, n + 2) :: xs := by
    cases k with
    | succ k => exact ⟨0, _, rfl⟩
    | zero =>
      rcases L with _ | ⟨⟨t, d⟩, Lt⟩
      · exact ⟨0, _, rfl⟩
      · cases t with
        | Z => exact ⟨0, _, rfl⟩
        | W => exact ⟨0, _, rfl⟩
        | O => exact ⟨d + 1, _, rfl⟩
  obtain ⟨n, xs, hg⟩ := hw
  rw [hg] at h
  exact aLongLeftForcesRightOne n xs R h

#print axioms eStripOneWordResetsRight
#print axioms eStripWordAddsRight
#print axioms cWordRightOneFromSuccessorGuard


/-- Four local forward moves for the conditional odd-word provenance
audit. These equations do not assert root reachability or parity. -/
theorem eTwoBeforeWord (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mEL, (.O, 1) :: (.W, k) :: L, R⟩ =
      some ⟨.mAR, (.O, 0) :: (.Z, 0) :: (.W, k) :: L, R⟩ := by
  rfl

theorem eZeroOneBeforeWord (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mEL, (.Z, 0) :: (.O, 0) :: (.W, k) :: L, R⟩ =
      some ⟨.mCL, (.O, 0) :: (.W, k) :: L, pushOR 1 R⟩ := by
  rfl

theorem eOneZeroOneBeforeWord (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mEL, (.O, 0) :: (.Z, 0) :: (.O, 0) :: (.W, k) :: L, R⟩ =
      some ⟨.mCL, (.O, 0) :: (.W, k) :: L, pushOR 1 (pushZ1R R)⟩ := by
  rfl

theorem eFourBeforeWord (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mEL, (.O, 3) :: (.W, k) :: L, R⟩ =
      some ⟨.mAR, (.O, 0) :: (.W, k + 1) :: L, R⟩ := by
  rfl

theorem cTwoToEWithRightOneWord (j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mCL, (.O, 1) :: L, (.O, 0) :: (.W, j) :: R⟩ =
      some ⟨.mEL, L, (.W, j + 1) :: R⟩ := by
  rfl

theorem cTwoToEWithRightLongOne (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mCL, (.O, 1) :: L, (.O, d + 1) :: R⟩ =
      some ⟨.mEL, L, (.W, 0) :: (.O, d) :: R⟩ := by
  rfl

private def preparedOddWordRoute : List Config :=
  [⟨.mEL, [(.O, 3), (.W, 0), (.O, 0)], [(.W, 0)]⟩,
   ⟨.mAR, [(.O, 0), (.W, 1), (.O, 0)], [(.W, 0)]⟩,
   ⟨.mBR, [(.W, 2), (.O, 0)], [(.O, 0)]⟩,
   ⟨.mAR, [(.O, 0), (.Z, 0), (.W, 2), (.O, 0)], []⟩]

theorem preparedOddWordRouteValid :
    preparedOddWordRoute.all (fun s =>
      validSideL s.L && validSideR s.R && accMode s.mode (dfaL s.L) (dfaR s.R)) = true := by
  decide

#print axioms eTwoBeforeWord
#print axioms eZeroOneBeforeWord
#print axioms eOneZeroOneBeforeWord
#print axioms eFourBeforeWord
#print axioms cTwoToEWithRightOneWord
#print axioms cTwoToEWithRightLongOne
#print axioms preparedOddWordRouteValid


/-- Run exactly the requested number of macro transitions, propagating
the first undefined step. -/
def runMacro : Nat → Config → Option Config
  | 0, s => some s
  | n + 1, s => (stepMacro s).bind (runMacro n)

/-- An arbitrary sequence of canonical O1-W reset blocks. -/
def eResetLeft : List Nat → List (TokL × Nat) → List (TokL × Nat)
  | [], L => L
  | k :: ks, L => (.O, 0) :: (.W, k) :: eResetLeft ks L

def eResetRight : List Nat → List (TokR × Nat) → List (TokR × Nat)
  | [], R => R
  | k :: ks, R => eResetRight ks ((.W, k) :: pushZ1R R)

theorem eResetSequence (ks : List Nat) (L : List (TokL × Nat))
    (j : Nat) (R : List (TokR × Nat)) :
    runMacro ks.length ⟨.mEL, eResetLeft ks L, (.W, j) :: R⟩ =
      some ⟨.mEL, L, eResetRight ks ((.W, j) :: R)⟩ := by
  induction ks generalizing j R with
  | nil => rfl
  | cons k ks ih =>
    change (stepMacro ⟨.mEL, (.O, 0) :: (.W, k) :: eResetLeft ks L, (.W, j) :: R⟩).bind
      (runMacro ks.length) = _
    rw [eStripOneWordResetsRight]
    exact ih k ((.Z, 0) :: (.W, j) :: R)

theorem eResetRightLast (ks : List Nat) (k : Nat) (R : List (TokR × Nat)) :
    ∃ Rt, eResetRight (ks ++ [k]) R = (.W, k) :: Rt := by
  induction ks generalizing R with
  | nil => exact ⟨_, rfl⟩
  | cons j ks ih => exact ih ((.W, j) :: pushZ1R R)

#print axioms eResetSequence
#print axioms eResetRightLast


/-- A prepared starting C with no bad E pullback prefix. C itself
starts W2 rather than O2. This does not claim authentic reachability. -/
private def preparedCPreimage : Config :=
  ⟨.mCL, [(.W, 1), (.Z, 0), (.O, 0)], [(.O, 0), (.W, 0)]⟩

theorem preparedCPreimageReturnsBad :
    runMacro 8 preparedCPreimage =
      some ⟨.mCL, [(.O, 1), (.W, 0), (.O, 1), (.Z, 0), (.O, 0)], [(.O, 2)]⟩ := by
  rfl

theorem preparedCPreimageHitsERow :
    runMacro 10 preparedCPreimage =
      some ⟨.mEL, [(.O, 1), (.Z, 0), (.O, 0)], [(.W, 1), (.O, 1)]⟩ := by
  rfl

theorem preparedCPreimageGuardPath :
    (List.range 11).all (fun i =>
      (runMacro i preparedCPreimage).elim false (fun s =>
        validSideL s.L && validSideR s.R && accMode s.mode (dfaL s.L) (dfaR s.R))) = true := by
  decide

#print axioms preparedCPreimageReturnsBad
#print axioms preparedCPreimageHitsERow
#print axioms preparedCPreimageGuardPath


/-- Any two-word C head immediately before X has this E preimage.
The exact right count is irrelevant for the exposed left row. -/
theorem cWTwoXToEWithRightWord (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    ∃ Rt, runMacro 10
      ⟨.mCL, (.W, 1) :: (.Z, 0) :: (.O, 0) :: L, (.O, 0) :: (.W, k) :: R⟩ =
      some ⟨.mEL, (.O, 1) :: (.Z, 0) :: (.O, 0) :: L, Rt⟩ := by
  exact ⟨_, rfl⟩

theorem cWTwoXToEWithRightZero (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    ∃ Rt, runMacro 9
      ⟨.mCL, (.W, 1) :: (.Z, 0) :: (.O, 0) :: L, (.O, 0) :: (.Z, k) :: R⟩ =
      some ⟨.mEL, (.O, 1) :: (.Z, 0) :: (.O, 0) :: L, Rt⟩ := by
  exact ⟨_, rfl⟩

theorem cWTwoOneXToEWithRightWord (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    ∃ Rt, runMacro 10
      ⟨.mCL, (.W, 1) :: (.O, 0) :: (.Z, 0) :: (.O, 0) :: L, (.O, 0) :: (.W, k) :: R⟩ =
      some ⟨.mEL, (.O, 2) :: (.Z, 0) :: (.O, 0) :: L, Rt⟩ := by
  exact ⟨_, rfl⟩

theorem cWTwoOneXToEWithRightZero (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    ∃ Rt, runMacro 9
      ⟨.mCL, (.W, 1) :: (.O, 0) :: (.Z, 0) :: (.O, 0) :: L, (.O, 0) :: (.Z, k) :: R⟩ =
      some ⟨.mEL, (.O, 2) :: (.Z, 0) :: (.O, 0) :: L, Rt⟩ := by
  exact ⟨_, rfl⟩

#print axioms cWTwoXToEWithRightWord
#print axioms cWTwoXToEWithRightZero
#print axioms cWTwoOneXToEWithRightWord
#print axioms cWTwoOneXToEWithRightZero


private def preparedCTerminalBasin : Config :=
  ⟨.mCL, [(.W, 1), (.Z, 0), (.O, 0)], [(.O, 0), (.Z, 0), (.W, 0)]⟩

theorem preparedCTerminalBasinStops : runMacro 59 preparedCTerminalBasin = none := by
  rfl

theorem preparedCTerminalBasinGuards :
    (List.range 59).all (fun i =>
      (runMacro i preparedCTerminalBasin).elim false (fun s =>
        validSideL s.L && validSideR s.R && accMode s.mode (dfaL s.L) (dfaR s.R))) = true := by
  decide

#print axioms preparedCTerminalBasinStops
#print axioms preparedCTerminalBasinGuards


/- Right-language facts from the exact pinned guard. No reachability
assumption is needed for either implication. -/
private theorem cNotZero : ∀ l : Fin 8, ∀ r : Fin 22,
    accMode .mCL l (dfaStep r 0) = false := by decide

private theorem cNotEmpty : ∀ l : Fin 8, accMode .mCL l 0 = false := by decide

private theorem fNotOne : ∀ l : Fin 8, ∀ r : Fin 22,
    accMode .mFL l (dfaStep r 1) = false := by decide

theorem cGuardRightO (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : accMode .mCL (dfaL L) (dfaR R) = true) :
    ∃ n Rt, R = (.O,n)::Rt := by
  rcases R with _ | ⟨⟨t,n⟩,Rt⟩
  · simp [dfaR,cNotEmpty] at h
  · cases t with
    | O => exact ⟨n,Rt,rfl⟩
    | Z =>
      rcases n with _ | _ | _ | _ | n <;> simp [dfaR,dfaStepRec,cNotZero] at h
    | W =>
      cases n <;> simp [dfaR,dfaStepRec,dfaStepW,cNotZero] at h

theorem fGuardNoRightO (L : List (TokL × Nat)) (n : Nat) (R : List (TokR × Nat))
    (h : accMode .mFL (dfaL L) (dfaR ((.O,n)::R)) = true) : False := by
  rcases n with _ | _ | n
  · simp [dfaR,dfaStepRec,fNotOne] at h
  · simp [dfaR,dfaStepRec,fNotOne] at h
  · by_cases hp : n % 2 == 0 <;> simp [dfaR,dfaStepRec,hp,fNotOne] at h

def pureR : List (TokR × Nat) → Bool
  | (.Z, _) :: (.O, _) :: _ => false
  | _ :: xs => pureR xs
  | [] => true

def startsOR : List (TokR × Nat) → Bool
  | (.O, _) :: _ => true
  | _ => false

def startsO1R : List (TokR × Nat) → Bool
  | (.O, 0) :: _ => true
  | _ => false

def startsOL : List (TokL × Nat) → Bool
  | (.O, _) :: _ => true
  | _ => false

@[simp] theorem pureRO (n : Nat) (xs : List (TokR × Nat)) :
    pureR ((.O,n)::xs) = pureR xs := rfl
@[simp] theorem pureRW (n : Nat) (xs : List (TokR × Nat)) :
    pureR ((.W,n)::xs) = pureR xs := rfl
@[simp] theorem pureRZ (n : Nat) (xs : List (TokR × Nat)) :
    pureR ((.Z,n)::xs) = (!startsOR xs && pureR xs) := by
  rcases xs with _ | ⟨⟨t,k⟩,xt⟩
  · rfl
  · cases t <;> rfl

theorem pureRTail (r : TokR × Nat) (xs : List (TokR × Nat))
    (h : pureR (r::xs) = true) : pureR xs = true := by
  obtain ⟨t,n⟩ := r
  cases t <;> simp_all [Bool.and_eq_true]

theorem pureRPushO (k : Nat) (R : List (TokR × Nat))
    (h : pureR R = true) : pureR (pushOR k R) = true := by
  cases k with
  | zero => exact h
  | succ k =>
    rcases R with _ | ⟨⟨t,d⟩,Rt⟩
    · rfl
    · cases t <;> simp_all [pushOR]

theorem pureRPushW (k : Nat) (R : List (TokR × Nat))
    (h : pureR R = true) : pureR (pushWR k R) = true := by
  cases k with
  | zero => exact h
  | succ k =>
    rcases R with _ | ⟨⟨t,d⟩,Rt⟩
    · rfl
    · cases t <;> simp_all [pushWR]

theorem pureRTailZ (n : Nat) (R : List (TokR × Nat))
    (h : pureR ((.Z,n)::R) = true) : pureR (tailZR n R) = true := by
  cases n with
  | zero => exact pureRTail _ _ h
  | succ n => simpa [tailZR] using h

theorem pureRTailW (n : Nat) (R : List (TokR × Nat))
    (h : pureR ((.W,n)::R) = true) : pureR (tailWR n R) = true := by
  cases n with
  | zero => exact pureRTail _ _ h
  | succ n => simpa [tailWR] using h

theorem pureRTailO (n : Nat) (R : List (TokR × Nat))
    (h : pureR ((.O,n)::R) = true) : pureR (tailOR n R) = true := by
  cases n with
  | zero => exact pureRTail _ _ h
  | succ n => simpa [tailOR] using h

theorem pureRPushZeroUnlessOne (R : List (TokR × Nat))
    (h : pureR R = true) (ho : startsO1R R = false) :
    pureR (pushZ1R R) = true := by
  rcases R with _ | ⟨⟨t,n⟩,Rt⟩
  · rfl
  · cases t with
    | Z => simpa [pushZ1R] using h
    | W => simpa [pushZ1R, startsOR] using h
    | O =>
      rcases n with _ | _ | n
      · simp [startsO1R] at ho
      · exact pureRPushW 1 _ (pureRTail _ _ h)
      · simpa [pushZ1R] using h

private theorem nonOAfterPushZeroL (d : Nat) (L : List (TokL × Nat)) :
    startsOL (pushZL (d+1) L) = false := by
  have h : startsOL (pushZ1L L) = false := by
    rcases L with _ | ⟨⟨t,k⟩,Lt⟩
    · rfl
    · cases t with
      | Z => rfl
      | W => rfl
      | O =>
        rcases k with _ | _ | k
        · rfl
        · rcases Lt with _ | ⟨⟨t,k⟩,xs⟩
          · rfl
          · cases t <;> rfl
        · rfl
  cases d with
  | zero => exact h
  | succ d =>
    unfold pushZL
    cases hp : pushZ1L L with
    | nil => rfl
    | cons x xs =>
      obtain ⟨t,n⟩ := x
      cases t <;> rfl

private theorem pushOneAfterZeroL (d : Nat) (L : List (TokL × Nat)) :
    ∃ Lt, pushOL 1 (pushZL (d+1) L) = (.O,0)::Lt := by
  have h := nonOAfterPushZeroL d L
  cases hp : pushZL (d+1) L with
  | nil => exact ⟨_,rfl⟩
  | cons x xs =>
    obtain ⟨t,n⟩ := x
    cases t with
    | O => simp [hp,startsOL] at h
    | Z => exact ⟨_,rfl⟩
    | W => exact ⟨_,rfl⟩

#print axioms cGuardRightO
#print axioms fGuardNoRightO
#print axioms pureRPushZeroUnlessOne



inductive RightLanguage : Config → Prop
  | pure (s : Config) : pureR s.R = true → RightLanguage s
  | bPair (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      pureR R = true → RightLanguage ⟨.mBR,L,(.O,0)::(.Z,0)::(.O,0)::R⟩
  | fPair (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      pureR R = true → RightLanguage ⟨.mFL,(.O,0)::L,(.Z,0)::(.O,0)::R⟩

private theorem notOAfterO (d : Nat) (R : List (TokR × Nat))
    (h : validSideR ((.O,d)::R) = true) : startsOR R = false := by
  rcases R with _ | ⟨⟨t,n⟩,Rt⟩
  · rfl
  · cases t with
    | O => exact (adjacentR d n Rt h).elim
    | Z => rfl
    | W => rfl

private theorem notOneOfNotO (R : List (TokR × Nat))
    (h : startsOR R = false) : startsO1R R = false := by
  rcases R with _ | ⟨⟨t,n⟩,Rt⟩
  · rfl
  · cases t with
    | O => simp [startsOR] at h
    | Z => rfl
    | W => rfl

private theorem zeroAfterPushO (R : List (TokR × Nat)) (h : pureR R = true) :
    pureR (pushZ1R (pushOR 1 R)) = true ∨
    pushZ1R (pushOR 1 R) = (.Z,0)::(.O,0)::R := by
  rcases R with _ | ⟨⟨t,d⟩,Rt⟩
  · exact Or.inr rfl
  · cases t with
    | O =>
      apply Or.inl
      have hh := pureRPushO 1 _ h
      have hn : startsO1R (pushOR 1 ((.O,d)::Rt)) = false := by
        cases d <;> rfl
      exact pureRPushZeroUnlessOne _ hh hn
    | Z => exact Or.inr rfl
    | W => exact Or.inr rfl

theorem aRightLanguage
    (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s' : Config)
    (hp : pureR R = true) (hv : validSideR R = true)
    (hl : ∃ n Lt, L = (.O,n)::Lt ∧ (n = 0 ∨ n = 2))
    (ha : accMode .mAR (dfaL L) (dfaR R) = true)
    (hs : stepMacro ⟨.mAR,L,R⟩ = some s') : RightLanguage s' := by
  rcases R with _ | ⟨⟨t,n⟩,Rt⟩
  · simp only [stepMacro,Option.some.injEq] at hs
    subst s'
    exact .pure _ rfl
  · cases t with
    | Z =>
      cases n with
      | zero =>
        simp only [stepMacro,Option.some.injEq] at hs
        subst s'
        exact .pure _ (pureRTail _ _ hp)
      | succ n =>
        simp only [stepMacro,Option.some.injEq] at hs
        subst s'
        have hh : pureR ((.Z,n)::Rt) = true := by simpa using hp
        exact .pure _ (pureRPushO 1 _ (pureRTailZ _ _ hh))
    | W =>
      by_cases hh : n % 2 == 0 <;>
        simp only [stepMacro,hh,Bool.false_eq_true,ite_true,ite_false,Option.some.injEq] at hs <;> subst s'
      · exact .pure _ (pureRPushO 1 _ (pureRTail _ _ hp))
      · exact .pure _ (pureRTail _ _ hp)
    | O =>
      simp only [stepMacro,Option.some.injEq] at hs
      subst s'
      rcases n with _ | _ | n
      · exact .pure _ (pureRPushZeroUnlessOne _ (pureRTail _ _ hp)
          (notOneOfNotO _ (notOAfterO _ _ hv)))
      · obtain ⟨k,Lt,rfl,hk⟩ := hl
        rcases hk with rfl | rfl
        · exact .fPair _ _ (pureRTail _ _ hp)
        · obtain ⟨xs,he⟩ := aLongLeftForcesRightOne 0 Lt _ ha
          cases he
      · exact .pure _ (pureRPushZeroUnlessOne _ (pureRTailO _ _ hp) rfl)

theorem bRightLanguage
    (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s' : Config)
    (hp : pureR R = true)
    (hs : stepMacro ⟨.mBR,L,R⟩ = some s') : RightLanguage s' := by
  rcases R with _ | ⟨⟨t,n⟩,Rt⟩
  · simp only [stepMacro,Option.some.injEq] at hs
    subst s'
    exact .pure _ rfl
  · cases t with
    | Z =>
      simp only [stepMacro,Option.some.injEq] at hs
      subst s'
      exact .pure _ (pureRPushO 1 _ (pureRTailZ _ _ hp))
    | W =>
      simp only [stepMacro,Option.some.injEq] at hs
      subst s'
      exact .pure _ (pureRPushO 3 _ (pureRTailW _ _ hp))
    | O =>
      have hr : pureR Rt = true := pureRTail _ _ hp
      rcases Rt with _ | ⟨⟨u,e⟩,Rt'⟩
      · simp only [stepMacro,Option.some.injEq] at hs
        subst s'
        exact .pure _ rfl
      · cases u with
        | O => simp [stepMacro] at hs
        | Z =>
          rcases e with _ | _ | e
          · simp only [stepMacro,Option.some.injEq] at hs
            subst s'
            exact .pure _ (pureRTail _ _ hr)
          · simp only [stepMacro,Option.some.injEq] at hs
            subst s'
            exact .pure _ (pureRTail _ _ hr)
          · simp only [stepMacro,Option.some.injEq] at hs
            subst s'
            have hh : pureR ((.Z,e)::Rt') = true := by simpa using hr
            exact .pure _ (pureRPushO 1 _ (pureRTailZ _ _ hh))
        | W =>
          rcases L with _ | ⟨l,Lt⟩
          · by_cases hh : e % 2 == 0 <;>
              simp only [stepMacro,hh,Bool.false_eq_true,ite_true,ite_false,Option.some.injEq] at hs <;> subst s'
            · exact .pure _ (pureRTail _ _ hr)
            · exact .pure _ (pureRPushO 1 _ (pureRTail _ _ hr))
          · simp only [stepMacro,Option.some.injEq] at hs
            subst s'
            have htail := pureRTailW _ _ hr
            rcases zeroAfterPushO _ htail with h | h
            · exact .pure _ h
            · obtain ⟨xs,hL⟩ := pushOneAfterZeroL n (l::Lt)
              rw [h,hL]
              exact .fPair _ _ htail

theorem bPairConsumed (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s' : Config)
    (hp : pureR R = true)
    (hs : stepMacro ⟨.mBR,L,(.O,0)::(.Z,0)::(.O,0)::R⟩ = some s') :
    RightLanguage s' := by
  simp only [stepMacro,Option.some.injEq] at hs
  subst s'
  exact .pure _ (by simpa using hp)

#print axioms aRightLanguage
#print axioms bRightLanguage
#print axioms bPairConsumed


private theorem pureROneThenZero (n : Nat) (R : List (TokR × Nat))
    (h : pureR ((.O,n)::R) = true) :
    pureR (pushZ1R (pushOR 1 ((.O,n)::R))) = true := by
  apply pureRPushZeroUnlessOne
  · exact pureRPushO 1 _ h
  · cases n <;> rfl

private theorem pureRTwoZeroAfterOne (n : Nat) (R : List (TokR × Nat))
    (h : pureR ((.O,n)::R) = true) :
    pureR (pushZ1R (pushZ1R (pushOR 1 ((.O,n)::R)))) = true := by
  apply pureRPushZeroUnlessOne
  · exact pureROneThenZero _ _ h
  · cases n with
    | succ n => rfl
    | zero =>
      rcases R with _ | ⟨⟨t,d⟩,Rt⟩
      · rfl
      · cases t <;> rfl

theorem cRightLanguage
    (L : List (TokL × Nat)) (n : Nat) (R : List (TokR × Nat)) (s' : Config)
    (hp : pureR ((.O,n)::R) = true)
    (hs : stepMacro ⟨.mCL,L,(.O,n)::R⟩ = some s') : RightLanguage s' := by
  rcases L with _ | ⟨⟨t,k⟩,Lt⟩
  · simp only [stepMacro,Option.some.injEq] at hs
    subst s'
    exact .pure _ hp
  · cases t with
    | Z =>
      simp only [stepMacro,Option.some.injEq] at hs
      subst s'
      exact .pure _ hp
    | W =>
      simp only [stepMacro,Option.some.injEq] at hs
      subst s'
      exact .pure _ hp
    | O =>
      rcases k with _ | _ | _ | k
      · simp only [stepMacro,Option.some.injEq] at hs
        subst s'
        exact .pure _ (pureRPushO 1 _ hp)
      · simp only [stepMacro,Option.some.injEq] at hs
        subst s'
        exact .pure _ (pureROneThenZero _ _ hp)
      · have hh := pureRTwoZeroAfterOne _ _ hp
        rcases Lt with _ | ⟨⟨u,e⟩,Lt'⟩
        · simp only [stepMacro,Option.some.injEq] at hs
          subst s'
          exact .pure _ (pureRPushO 1 _ hh)
        · cases u with
          | O => simp [stepMacro] at hs
          | Z =>
            cases e <;> simp only [stepMacro,Option.some.injEq] at hs <;> subst s' <;>
              exact .pure _ (pureRPushO 1 _ hh)
          | W =>
            simp only [stepMacro,Option.some.injEq] at hs
            subst s'
            exact .pure _ (pureRPushW (e+1) _ hh)
      · simp only [stepMacro,Option.some.injEq] at hs
        subst s'
        exact .pure _ (pureROneThenZero _ _ hp)

theorem eRightLanguage
    (L : List (TokL × Nat)) (n : Nat) (R : List (TokR × Nat)) (s' : Config)
    (hp : pureR ((.W,n)::R) = true)
    (hs : stepMacro ⟨.mEL,L,(.W,n)::R⟩ = some s') : RightLanguage s' := by
  have hh : pureR (pushZ1R ((.W,n)::R)) = true := pureRPushZeroUnlessOne _ hp rfl
  rcases L with _ | ⟨⟨t,k⟩,Lt⟩
  · simp only [stepMacro,Option.some.injEq] at hs
    subst s'
    exact .pure _ (pureRPushO 1 _ hp)
  · cases t with
    | Z =>
      cases k <;> simp only [stepMacro,Option.some.injEq] at hs <;> subst s' <;>
        exact .pure _ (pureRPushO 1 _ hp)
    | W =>
      simp only [stepMacro,Option.some.injEq] at hs
      subst s'
      exact .pure _ (pureRPushW (k+1) _ hp)
    | O =>
      cases k with
      | zero =>
        rcases Lt with _ | ⟨⟨u,e⟩,Lt'⟩
        · simp only [stepMacro,Option.some.injEq] at hs
          subst s'
          exact .pure _ (pureRPushO 1 _ hh)
        · cases u with
          | O => simp [stepMacro] at hs
          | Z =>
            cases e <;> simp only [stepMacro,Option.some.injEq] at hs <;> subst s' <;>
              exact .pure _ (pureRPushO 1 _ hh)
          | W =>
            simp only [stepMacro,Option.some.injEq] at hs
            subst s'
            exact .pure _ (pureRPushW (e+1) _ hh)
      | succ k =>
        simp only [stepMacro,Option.some.injEq] at hs
        subst s'
        exact .pure _ hp

private theorem fPairWrite (R : List (TokR × Nat)) (h : startsOR R = false) :
    pushOR 1 (push01PairsR 1 R) = (.O,0)::(.Z,0)::(.O,0)::R := by
  rcases R with _ | ⟨⟨t,n⟩,Rt⟩
  · rfl
  · cases t with
    | O => simp [startsOR] at h
    | Z => rfl
    | W => rfl

private theorem fRightProj (n : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (s' : Config) (hn : n % 2 = 0)
    (hs : stepMacro ⟨.mFL,(.O,n)::L,R⟩ = some s') :
    s'.mode = .mBR ∧ s'.R = pushOR 1 (push01PairsR (n/2) R) := by
  rcases L with _ | ⟨⟨t,k⟩,Lt⟩
  · simp [stepMacro,hn] at hs
    subst s'
    exact ⟨rfl,rfl⟩
  · cases t with
    | O => simp [stepMacro,hn] at hs
    | Z =>
      simp [stepMacro,hn] at hs
      subst s'
      exact ⟨rfl,rfl⟩
    | W =>
      simp [stepMacro,hn] at hs
      subst s'
      exact ⟨rfl,rfl⟩

private theorem bPairOf (s' : Config) (R : List (TokR × Nat))
    (hm : s'.mode = .mBR) (hr : s'.R = (.O,0)::(.Z,0)::(.O,0)::R)
    (hp : pureR R = true) : RightLanguage s' := by
  rcases s' with ⟨mode,L,R'⟩
  cases hm
  cases hr
  exact .bPair _ _ hp

theorem fRightLanguage
    (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s' : Config)
    (hp : pureR R = true) (hn : startsOR R = false)
    (hl : ∃ n Lt, L = (.O,n)::Lt ∧ (n = 0 ∨ n = 2))
    (hs : stepMacro ⟨.mFL,L,R⟩ = some s') : RightLanguage s' := by
  obtain ⟨n,Lt,rfl,hl⟩ := hl
  rcases hl with rfl | rfl
  · obtain ⟨_,hr⟩ := fRightProj 0 Lt R s' rfl hs
    exact .pure _ (by rw [hr]; exact pureRPushO 1 _ hp)
  · obtain ⟨hm,hr⟩ := fRightProj 2 Lt R s' rfl hs
    apply bPairOf s' R hm _ hp
    rw [hr]
    exact fPairWrite _ hn

theorem fPairCarried (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s' : Config)
    (hp : pureR R = true)
    (hs : stepMacro ⟨.mFL,(.O,0)::L,(.Z,0)::(.O,0)::R⟩ = some s') :
    RightLanguage s' := by
  obtain ⟨hm,hr⟩ := fRightProj 0 L _ s' rfl hs
  exact bPairOf s' R hm hr hp

#print axioms cRightLanguage
#print axioms eRightLanguage
#print axioms fRightLanguage
#print axioms fPairCarried


/-- The arithmetic head restriction needed for the A/F right-language
argument. Multiplicities are one greater than the stored fields. -/
def ShortLeftHead (s : Config) : Prop :=
  ∃ n L, s.L = (.O,n)::L ∧ (n = 0 ∨ n = 2)

def RightLanguageContext (s : Config) : Prop :=
    validSideR s.R = true ∧
    accMode s.mode (dfaL s.L) (dfaR s.R) = true ∧
    ((s.mode = .mAR ∨ s.mode = .mFL) → ShortLeftHead s) ∧
    (s.mode = .mEL → ∃ n R, s.R = (.W,n)::R)

theorem rightLanguageStep (s s' : Config)
    (h : RightLanguage s) (hc : RightLanguageContext s)
    (hs : stepMacro s = some s') : RightLanguage s' := by
  rcases hc with ⟨hv,ha,hl,he⟩
  cases h with
  | pure s hp =>
    rcases s with ⟨m,L,R⟩
    cases m with
    | mAR => exact aRightLanguage L R s' hp hv (hl (Or.inl rfl)) ha hs
    | mBR => exact bRightLanguage L R s' hp hs
    | mCL =>
      obtain ⟨n,Rt,rfl⟩ := cGuardRightO L R ha
      exact cRightLanguage L n Rt s' hp hs
    | mEL =>
      obtain ⟨n,Rt,rfl⟩ := he rfl
      exact eRightLanguage L n Rt s' hp hs
    | mFL =>
      have hn : startsOR R = false := by
        rcases R with _ | ⟨⟨t,n⟩,Rt⟩
        · rfl
        · cases t with
          | O => exact (fGuardNoRightO L n Rt ha).elim
          | Z => rfl
          | W => rfl
      exact fRightLanguage L R s' hp hn (hl (Or.inr rfl)) hs
  | bPair L R hp => exact bPairConsumed L R s' hp hs
  | fPair L R hp => exact fPairCarried L R s' hp hs

theorem rightLanguageRun (n : Nat) (s t : Config)
    (h0 : RightLanguage s)
    (hc : ∀ i < n, ∀ u, runMacro i s = some u → RightLanguageContext u)
    (hs : runMacro n s = some t) : RightLanguage t := by
  induction n generalizing s t with
  | zero =>
    simp only [runMacro, Option.some.injEq] at hs
    cases hs
    exact h0
  | succ n ih =>
    cases hstep : stepMacro s with
    | none => simp [runMacro,hstep] at hs
    | some u =>
      have hcu := hc 0 (Nat.zero_lt_succ n) s rfl
      have hlang := rightLanguageStep s u h0 hcu hstep
      apply ih u t hlang
      · intro i hi v hv
        apply hc (i+1) (Nat.succ_lt_succ hi) v
        simpa [runMacro,hstep] using hv
      · simpa [runMacro,hstep] using hs

#print axioms rightLanguageStep
#print axioms rightLanguageRun

/-- Exact guarded macro root: B after the initial literal A0 transition. -/
def macroRoot : Config := ⟨.mBR, [(.O,0)], []⟩

inductive MacroReach : Config → Prop
  | root : MacroReach macroRoot
  | next {s t : Config} : MacroReach s → stepMacro s = some t → MacroReach t

def WTop (R : List (TokR × Nat)) : Prop := ∃ n Rt, R = (.W,n)::Rt
def OTop (L : List (TokL × Nat)) : Prop := ∃ n Lt, L = (.O,n)::Lt

private theorem wPushPositive (n : Nat) (R : List (TokR × Nat)) :
    WTop (pushWR (n+1) R) := by
  rcases R with _ | ⟨⟨t,k⟩,Rt⟩
  · exact ⟨n,[],rfl⟩
  · cases t <;> exact ⟨_,_,rfl⟩

private theorem oPushPositive (n : Nat) (L : List (TokL × Nat)) :
    OTop (pushOL (n+1) L) := by
  rcases L with _ | ⟨⟨t,k⟩,Lt⟩
  · exact ⟨n,[],rfl⟩
  · cases t <;> exact ⟨_,_,rfl⟩

private theorem cSingleZeroAddsWord (n : Nat) (R : List (TokR × Nat)) :
    WTop (pushZ1R (pushOR 1 ((.O,n)::R))) := by
  cases n with
  | zero => exact wPushPositive 0 R
  | succ n => exact ⟨0,(.O,n)::R,rfl⟩

private theorem cIncomingRight (L : List (TokL × Nat)) (n : Nat)
    (R : List (TokR × Nat)) (t : Config)
    (hm : t.mode = .mEL) (hs : stepMacro ⟨.mCL,L,(.O,n)::R⟩ = some t) :
    WTop t.R := by
  rcases L with _ | ⟨⟨tag,k⟩,Lt⟩
  · simp [stepMacro] at hs
    subst t
    cases hm
  · cases tag with
    | Z =>
      simp only [stepMacro,Option.some.injEq] at hs
      subst t
      cases hm
    | W =>
      simp only [stepMacro,Option.some.injEq] at hs
      subst t
      cases hm
    | O =>
      rcases k with _ | _ | _ | k
      · simp only [stepMacro,Option.some.injEq] at hs
        subst t
        cases hm
      · simp only [stepMacro,Option.some.injEq] at hs
        subst t
        exact cSingleZeroAddsWord n R
      · rcases Lt with _ | ⟨⟨tag,k⟩,Lt'⟩
        · simp only [stepMacro,Option.some.injEq] at hs
          subst t
          cases hm
        · cases tag with
          | O => simp [stepMacro] at hs
          | W =>
            simp only [stepMacro,Option.some.injEq] at hs
            subst t
            exact wPushPositive k _
          | Z =>
            cases k <;> simp only [stepMacro,Option.some.injEq] at hs <;> subst t <;> cases hm
      · simp only [stepMacro,Option.some.injEq] at hs
        subst t
        cases hm

private theorem eIncomingRight (L : List (TokL × Nat))
    (R : List (TokR × Nat)) (t : Config)
    (hm : t.mode = .mEL) (hs : stepMacro ⟨.mEL,L,R⟩ = some t) : WTop t.R := by
  rcases L with _ | ⟨⟨tag,k⟩,Lt⟩
  · simp only [stepMacro,Option.some.injEq] at hs
    subst t
    cases hm
  · cases tag with
    | Z => cases k <;> simp only [stepMacro,Option.some.injEq] at hs <;> subst t <;> cases hm
    | W =>
      simp only [stepMacro,Option.some.injEq] at hs
      subst t
      exact wPushPositive k _
    | O =>
      cases k with
      | succ k =>
        simp only [stepMacro,Option.some.injEq] at hs
        subst t
        cases hm
      | zero =>
        rcases Lt with _ | ⟨⟨tag,k⟩,Lt'⟩
        · simp only [stepMacro,Option.some.injEq] at hs
          subst t
          cases hm
        · cases tag with
          | O => simp [stepMacro] at hs
          | Z => cases k <;> simp only [stepMacro,Option.some.injEq] at hs <;> subst t <;> cases hm
          | W =>
            simp only [stepMacro,Option.some.injEq] at hs
            subst t
            exact wPushPositive k _

-- The closed macro case split, reused for output shape and mode projections.
-- Split only the equation (not the whole goal) so assumptions on unreachable
-- branches never enter a surviving output.
macro "macro_cases" hs:Lean.Parser.Tactic.locationHyp "into" t:ident : tactic => do
  let loc : Lean.TSyntax [`Lean.Parser.Tactic.locationWildcard, `Lean.Parser.Tactic.locationHyp] := ⟨hs.raw⟩
  `(tactic| (
    simp only [stepMacro] at $loc
    repeat' split at $loc
    all_goals first | contradiction | simp only [Option.some.injEq] at $loc
    all_goals subst $t))

theorem eRightFromGuardedPredecessor (s t : Config)
    (hg : accMode s.mode (dfaL s.L) (dfaR s.R) = true)
    (hm : t.mode = .mEL) (hs : stepMacro s = some t) : WTop t.R := by
  rcases s with ⟨q,L,R⟩
  cases q with
  | mCL =>
    obtain ⟨n,Rt,rfl⟩ := cGuardRightO L R hg
    exact cIncomingRight L n Rt t hm hs
  | mEL => exact eIncomingRight L R t hm hs
  | mAR => macro_cases hs into t <;> cases hm
  | mBR => macro_cases hs into t <;> cases hm
  | mFL => macro_cases hs into t <;> cases hm

theorem aLeftFromPredecessor (s t : Config)
    (hm : t.mode = .mAR) (hs : stepMacro s = some t) : OTop t.L := by
  rcases s with ⟨q,L,R⟩
  cases q <;> macro_cases hs into t <;>
    first | exact oPushPositive 0 _ | exact oPushPositive 2 _ | exact ⟨_,_,rfl⟩ | (cases hm; done)

theorem eRightFromRoot (s : Config) (hr : MacroReach s)
    (hg : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mEL) : WTop s.R := by
  cases hr with
  | root => cases hm
  | next hu hs => exact eRightFromGuardedPredecessor _ s (hg _ hu) hm hs

theorem aLeftFromRoot (s : Config) (hr : MacroReach s)
    (hm : s.mode = .mAR) : OTop s.L := by
  cases hr with
  | root => cases hm
  | next _ hs => exact aLeftFromPredecessor _ s hm hs

/-- Only A with even multiplicity and O-headed right is a candidate for the
first dangerous F-entry. No bound on multiplicities is imposed. -/
def ATrigger (s : Config) : Prop :=
  s.mode = .mAR ∧ ∃ n L k R, s.L = (.O,n)::L ∧ s.R = (.O,k)::R ∧ n % 2 = 1

def OddOTop (L : List (TokL × Nat)) : Prop :=
  ∃ n Lt, L = (.O,n)::Lt ∧ n % 2 = 0

private theorem fKeepsSafe (s t : Config)
    (ha : s.mode = .mAR → OTop s.L)
    (htr : ¬ ATrigger s)
    (hf : s.mode = .mFL → OddOTop s.L)
    (hm : t.mode = .mFL) (hs : stepMacro s = some t) : OddOTop t.L := by
  rcases s with ⟨q,L,R⟩
  cases q with
  | mAR =>
    rcases R with _ | ⟨⟨tag,k⟩,Rt⟩
    · simp only [stepMacro,Option.some.injEq] at hs
      subst t
      cases hm
    · cases tag with
      | Z => cases k <;> simp only [stepMacro,Option.some.injEq] at hs <;> subst t <;> cases hm
      | W =>
        macro_cases hs into t <;> cases hm
      | O =>
        simp only [stepMacro,Option.some.injEq] at hs
        subst t
        obtain ⟨n,Lt,hL⟩ := ha rfl
        refine ⟨n,Lt,hL,?_⟩
        have hn : n % 2 ≠ 1 := fun hp => htr ⟨rfl,n,Lt,k,Rt,hL,rfl,hp⟩
        omega
  | mBR =>
    macro_cases hs into t <;> try contradiction
    change OddOTop (pushOL 1 (pushZL (_+1) _))
    obtain ⟨xs,hx⟩ := pushOneAfterZeroL _ _
    exact ⟨0,xs,hx,rfl⟩
  | mCL => macro_cases hs into t <;> cases hm
  | mEL => macro_cases hs into t <;> cases hm
  | mFL =>
    obtain ⟨n,Lt,hL,hp⟩ := hf rfl
    change L = _ at hL
    subst L
    simp only [stepMacro,hp,Nat.reduceBEq,Bool.false_eq_true,ite_false] at hs
    repeat' split at hs
    all_goals first | contradiction | simp only [Option.some.injEq] at hs
    all_goals subst t <;> cases hm

private theorem fOddLive (n : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (ho : n % 2 = 0) (hv : validSideL ((.O,n)::L) = true) :
    ∃ t, stepMacro ⟨.mFL,(.O,n)::L,R⟩ = some t := by
  rcases L with _ | ⟨⟨tag,k⟩,Lt⟩
  · exact ⟨⟨.mBR,[(.O,0)],pushOR 1 (push01PairsR (n/2) R)⟩,by simp [stepMacro,ho]⟩
  · cases tag with
    | O => exact (adjacentL n k Lt hv).elim
    | Z => exact ⟨⟨.mBR,pushOL 1 (tailZL k Lt),pushOR 1 (push01PairsR (n/2) R)⟩,by simp [stepMacro,ho]⟩
    | W => exact ⟨⟨.mBR,pushOL 3 (tailWL k Lt),pushOR 1 (push01PairsR (n/2) R)⟩,by simp [stepMacro,ho]⟩

theorem haltImpliesReachableATrigger
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    {t : Config} (hr : MacroReach t) (hn : stepMacro t = none) :
    ∃ u, MacroReach u ∧ ATrigger u := by
  classical
  apply Classical.byContradiction
  intro hb
  have hntr : ∀ u, MacroReach u → ¬ ATrigger u :=
    fun u hu hat => hb ⟨u,hu,hat⟩
  have hf : ∀ s, MacroReach s → s.mode = .mFL → OddOTop s.L := by
    intro s h
    induction h with
    | root => intro hm; cases hm
    | next hprev hstep ih =>
      intro hm
      exact fKeepsSafe _ _ (aLeftFromRoot _ hprev) (hntr _ hprev) ih hm hstep
  obtain ⟨hl,hh⟩ := canonical t hr
  have hm := noneOnlyF t hl hh hn
  obtain ⟨n,L,hL,hp⟩ := hf t hr hm
  rcases t with ⟨q,Lt,R⟩
  change q = _ at hm
  change Lt = _ at hL
  subst q
  subst Lt
  obtain ⟨u,hu⟩ := fOddLive n L R hp hl
  simp [hu] at hn

theorem reachableATriggerHalts
    {s : Config} (hr : MacroReach s) (h : ATrigger s) (hc : validSideL s.L = true) :
    ∃ t, MacroReach t ∧ stepMacro t = none := by
  rcases s with ⟨q,L,R⟩
  obtain ⟨hq,n,Lt,k,Rt,hL,hR,hn⟩ := h
  change q = _ at hq
  change L = _ at hL
  change R = _ at hR
  subst q
  subst L
  subst R
  have he : stepMacro (⟨.mAR,(.O,n)::Lt,(.O,k)::Rt⟩ : Config) =
      some ⟨.mFL,(.O,n)::Lt,pushZ1R (tailOR k Rt)⟩ := rfl
  have hp := evenRunPops n Lt (pushZ1R (tailOR k Rt)) hn
  have hz := evenRunStopsNext n Lt (pushZ1R (tailOR k Rt)) hn hc
  rw [hp] at hz
  exact ⟨_, .next (.next hr he) hp, hz⟩

#print axioms eRightFromRoot
#print axioms aLeftFromRoot
#print axioms haltImpliesReachableATrigger
#print axioms reachableATriggerHalts

theorem haltIffReachableATrigger
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true) :
    (∃ t, MacroReach t ∧ stepMacro t = none) ↔ (∃ u, MacroReach u ∧ ATrigger u) := by
  constructor
  · rintro ⟨t,hr,hn⟩
    exact haltImpliesReachableATrigger canonical hr hn
  · rintro ⟨u,hr,ht⟩
    exact reachableATriggerHalts hr ht (canonical u hr).1

private theorem wThenOne (k : Nat) (L : List (TokL × Nat)) :
    ∃ Lt, pushOL 1 (pushWL (k+1) L) = (.O,0)::Lt := by
  rcases L with _ | ⟨⟨t,n⟩,Lt⟩
  · exact ⟨_,rfl⟩
  · cases t <;> exact ⟨_,rfl⟩

private theorem aToAOne (L : List (TokL × Nat)) (R : List (TokR × Nat)) (t : Config)
    (hm : t.mode = .mAR) (hs : stepMacro ⟨.mAR,L,R⟩ = some t) :
    ∃ Lt, t.L = (.O,0)::Lt := by
  macro_cases hs into t <;> try contradiction
  exact wThenOne _ _

private theorem bToAOne (L : List (TokL × Nat)) (R : List (TokR × Nat)) (t : Config)
    (hm : t.mode = .mAR) (hs : stepMacro ⟨.mBR,L,R⟩ = some t) :
    ∃ Lt, t.L = (.O,0)::Lt := by
  macro_cases hs into t <;> try contradiction
  all_goals first
    | change ∃ Lt, pushOL 1 (pushZL (_+1) _) = (.O,0)::Lt
      exact pushOneAfterZeroL _ _
    | change ∃ Lt, ((TokL.O,0)::_) = (TokL.O,0)::Lt
      exact ⟨_,rfl⟩

private theorem aTriggerNotLeftOne (t : Config) (h : ATrigger t)
    (ho : ∃ Lt, t.L = (.O,0)::Lt) : False := by
  obtain ⟨_,n,L,_,_,hp,_,hn⟩ := h
  obtain ⟨Lt,hL⟩ := ho
  rw [hL] at hp
  have hh : n = 0 := by
    have hc := (List.cons.inj hp).1
    exact (Prod.mk.inj hc).2.symm
  simp [hh] at hn

theorem aTriggerOnlyFromCE (s t : Config) (ha : ATrigger t)
    (hs : stepMacro s = some t) : s.mode = .mCL ∨ s.mode = .mEL := by
  have hm := ha.1
  rcases s with ⟨q,L,R⟩
  cases q with
  | mAR => exact (aTriggerNotLeftOne t ha (aToAOne L R t hm hs)).elim
  | mBR => exact (aTriggerNotLeftOne t ha (bToAOne L R t hm hs)).elim
  | mCL => exact Or.inl rfl
  | mEL => exact Or.inr rfl
  | mFL => macro_cases hs into t <;> contradiction

theorem haltIffReachableCEPrecursor
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true) :
    (∃ t, MacroReach t ∧ stepMacro t = none) ↔
      (∃ s t, MacroReach s ∧ (s.mode = .mCL ∨ s.mode = .mEL) ∧
        stepMacro s = some t ∧ ATrigger t) := by
  rw [haltIffReachableATrigger canonical]
  constructor
  · rintro ⟨t,hr,hat⟩
    cases hr with
    | root => cases hat.1
    | next hprev hstep => exact ⟨_,_,hprev,aTriggerOnlyFromCE _ _ hat hstep,hstep,hat⟩
  · rintro ⟨s,t,hr,_,hs,hat⟩
    exact ⟨t,.next hr hs,hat⟩

#print axioms haltIffReachableATrigger
#print axioms aTriggerOnlyFromCE
#print axioms haltIffReachableCEPrecursor

/-- The five possible input prefixes for an exact terminal A-entry.
The word branch stores an even field, i.e. an odd actual multiplicity. -/
inductive CEHazard : Config → Prop
  | cZ (L R) : CEHazard ⟨.mCL,(.Z,0)::(.O,0)::L,R⟩
  | cW (n : Nat) (L R) : n % 2 = 0 → CEHazard ⟨.mCL,(.W,0)::(.O,n)::L,R⟩
  | cO (L R) : CEHazard ⟨.mCL,(.O,2)::(.Z,1)::(.O,0)::L,R⟩
  | eZ (L R) : CEHazard ⟨.mEL,(.Z,1)::(.O,0)::L,R⟩
  | eO (L R) : CEHazard ⟨.mEL,(.O,0)::(.Z,1)::(.O,0)::L,R⟩

private def EvenHead (L : List (TokL × Nat)) : Prop :=
  ∃ n Lt, L = (.O,n)::Lt ∧ n % 2 = 1

private theorem triggerEven (s : Config) (h : ATrigger s) : EvenHead s.L := by
  obtain ⟨_,n,L,_,_,hp,_,hn⟩ := h
  exact ⟨n,L,hp,hn⟩

private theorem noEvenOnOdd (u : Nat) (L : List (TokL × Nat)) (hu : u % 2 = 0)
    (h : EvenHead ((.O,u)::L)) : False := by
  obtain ⟨n,L',hL,hn⟩ := h
  have he := (Prod.mk.inj (List.cons.inj hL).1).2
  omega

private theorem noEvenAfterZero (L : List (TokL × Nat))
    (h : EvenHead (pushOL 1 (pushZ1L L))) : False := by
  obtain ⟨Lt,hp⟩ := pushOneAfterZeroL 0 L
  change pushOL 1 (pushZ1L L) = _ at hp
  rw [hp] at h
  exact noEvenOnOdd 0 Lt rfl h

private theorem evenAfterTailZ (z k : Nat) (L : List (TokL × Nat))
    (hc : validSideL ((.Z,k)::L) = true)
    (h : EvenHead (pushOL 1 (tailZL z L))) :
    z = 0 ∧ ∃ Lt, L = (.O,0)::Lt := by
  cases z with
  | succ z => exact (noEvenOnOdd 0 _ rfl h).elim
  | zero =>
    rcases L with _ | ⟨⟨tag,n⟩,Lt⟩
    · exact (noEvenOnOdd 0 _ rfl h).elim
    · cases tag with
      | Z => exact (noEvenOnOdd 0 _ rfl h).elim
      | W => exact (noEvenOnOdd 0 _ rfl h).elim
      | O =>
        cases n with
        | zero => exact ⟨rfl,Lt,rfl⟩
        | succ n => simp [validSideL] at hc

private theorem evenAfterTailW (w : Nat) (L : List (TokL × Nat))
    (h : EvenHead (pushOL 3 (tailWL w L))) :
    w = 0 ∧ ∃ n Lt, L = (.O,n)::Lt ∧ n % 2 = 0 := by
  cases w with
  | succ w => exact (noEvenOnOdd 2 _ rfl h).elim
  | zero =>
    rcases L with _ | ⟨⟨tag,n⟩,Lt⟩
    · exact (noEvenOnOdd 2 _ rfl h).elim
    · cases tag with
      | Z => exact (noEvenOnOdd 2 _ rfl h).elim
      | W => exact (noEvenOnOdd 2 _ rfl h).elim
      | O =>
        obtain ⟨d,X,hX,hd⟩ := h
        have h' : (TokL.O,n+3)::Lt = (.O,d)::X := hX
        have he := (Prod.mk.inj (List.cons.inj h').1).2
        exact ⟨rfl,n,Lt,rfl,by omega⟩

private theorem validAfterO (k : Nat) (L : List (TokL × Nat))
    (hv : validSideL ((.O,k)::L) = true) : validSideL L = true := by
  rcases L with _ | ⟨⟨tag,n⟩,Lt⟩
  · rfl
  · cases tag with
    | O => exact (adjacentL k n Lt hv).elim
    | Z => simpa [validSideL] using hv
    | W => simpa [validSideL] using hv

private theorem cHazardNec (L : List (TokL × Nat)) (R : List (TokR × Nat)) (t : Config)
    (hc : validSideL L = true) (ht : ATrigger t)
    (hs : stepMacro ⟨.mCL,L,R⟩ = some t) : CEHazard ⟨.mCL,L,R⟩ := by
  rcases L with _ | ⟨⟨tag,d⟩,Lt⟩
  · simp only [stepMacro,Option.some.injEq] at hs
    subst t
    exact (noEvenOnOdd 0 [] rfl (triggerEven _ ht)).elim
  · cases tag with
    | Z =>
      simp only [stepMacro,Option.some.injEq] at hs
      subst t
      obtain ⟨rfl,X,rfl⟩ := evenAfterTailZ d d Lt hc (triggerEven _ ht)
      exact .cZ X R
    | W =>
      simp only [stepMacro,Option.some.injEq] at hs
      subst t
      obtain ⟨rfl,n,X,rfl,hn⟩ := evenAfterTailW d Lt (triggerEven _ ht)
      exact .cW n X R hn
    | O =>
      rcases d with _ | _ | _ | d
      · simp only [stepMacro,Option.some.injEq] at hs
        subst t
        cases ht.1
      · simp only [stepMacro,Option.some.injEq] at hs
        subst t
        cases ht.1
      · have hv := validAfterO 2 Lt hc
        rcases Lt with _ | ⟨⟨tag,d⟩,L⟩
        · simp only [stepMacro,Option.some.injEq] at hs
          subst t
          cases ht.1
        · cases tag with
          | O => simp [stepMacro] at hs
          | W =>
            simp only [stepMacro,Option.some.injEq] at hs
            subst t
            cases ht.1
          | Z =>
            cases d with
            | zero =>
              simp only [stepMacro,Option.some.injEq] at hs
              subst t
              cases ht.1
            | succ d =>
              simp only [stepMacro,Option.some.injEq] at hs
              subst t
              obtain ⟨rfl,X,rfl⟩ := evenAfterTailZ d (d+1) L hv (triggerEven _ ht)
              exact .cO X R
      · simp only [stepMacro,Option.some.injEq] at hs
        subst t
        exact (noEvenAfterZero _ (triggerEven _ ht)).elim

private theorem eHazardNec (L : List (TokL × Nat)) (R : List (TokR × Nat)) (t : Config)
    (hc : validSideL L = true) (ht : ATrigger t)
    (hs : stepMacro ⟨.mEL,L,R⟩ = some t) : CEHazard ⟨.mEL,L,R⟩ := by
  rcases L with _ | ⟨⟨tag,d⟩,Lt⟩
  · simp only [stepMacro,Option.some.injEq] at hs
    subst t
    cases ht.1
  · cases tag with
    | W =>
      simp only [stepMacro,Option.some.injEq] at hs
      subst t
      cases ht.1
    | Z =>
      cases d with
      | zero =>
        simp only [stepMacro,Option.some.injEq] at hs
        subst t
        cases ht.1
      | succ d =>
        simp only [stepMacro,Option.some.injEq] at hs
        subst t
        obtain ⟨rfl,X,rfl⟩ := evenAfterTailZ d (d+1) Lt hc (triggerEven _ ht)
        exact .eZ X R
    | O =>
      cases d with
      | succ d =>
        simp only [stepMacro,Option.some.injEq] at hs
        subst t
        exact (noEvenAfterZero _ (triggerEven _ ht)).elim
      | zero =>
        have hv := validAfterO 0 Lt hc
        rcases Lt with _ | ⟨⟨tag,d⟩,L⟩
        · simp only [stepMacro,Option.some.injEq] at hs
          subst t
          cases ht.1
        · cases tag with
          | O => simp [stepMacro] at hs
          | W =>
            simp only [stepMacro,Option.some.injEq] at hs
            subst t
            cases ht.1
          | Z =>
            cases d with
            | zero =>
              simp only [stepMacro,Option.some.injEq] at hs
              subst t
              cases ht.1
            | succ d =>
              simp only [stepMacro,Option.some.injEq] at hs
              subst t
              obtain ⟨rfl,X,rfl⟩ := evenAfterTailZ d (d+1) L hv (triggerEven _ ht)
              exact .eO X R

theorem aTriggerOnlyFromFive (s t : Config) (hc : validSideL s.L = true)
    (ht : ATrigger t) (hs : stepMacro s = some t) : CEHazard s := by
  obtain hm | hm := aTriggerOnlyFromCE s t ht hs
  all_goals
    rcases s with ⟨q,L,R⟩
    change q = _ at hm
    subst q
  · exact cHazardNec L R t hc ht hs
  · exact eHazardNec L R t hc ht hs

private theorem mkATrigger (n : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hn : n % 2 = 1) (hr : StartsO R) : ATrigger ⟨.mAR,(.O,n)::L,R⟩ := by
  obtain ⟨k,Rt,rfl⟩ := hr
  exact ⟨rfl,n,L,k,Rt,rfl,rfl,hn⟩

theorem fiveYieldATrigger (s : Config) (h : CEHazard s)
    (guard : accMode s.mode (dfaL s.L) (dfaR s.R) = true) :
    ∃ t, stepMacro s = some t ∧ ATrigger t := by
  cases h with
  | cZ L R => exact ⟨_,rfl,mkATrigger 1 L R rfl (cGuardRightO _ _ guard)⟩
  | cW n L R hn => exact ⟨_,rfl,mkATrigger (n+3) L R (by omega) (cGuardRightO _ _ guard)⟩
  | cO L R => exact ⟨_,rfl,mkATrigger 1 L _ rfl (startsO_pushOne _)⟩
  | eZ L R => exact ⟨_,rfl,mkATrigger 1 L _ rfl (startsO_pushOne _)⟩
  | eO L R => exact ⟨_,rfl,mkATrigger 1 L _ rfl (startsO_pushOne _)⟩

theorem haltIffReachableFive
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    (∃ t, MacroReach t ∧ stepMacro t = none) ↔ ∃ s, MacroReach s ∧ CEHazard s := by
  rw [haltIffReachableCEPrecursor canonical]
  constructor
  · rintro ⟨s,t,hr,_,hs,hat⟩
    exact ⟨s,hr,aTriggerOnlyFromFive s t (canonical s hr).1 hat hs⟩
  · rintro ⟨s,hr,h⟩
    obtain ⟨t,hs,hat⟩ := fiveYieldATrigger s h (guarded s hr)
    exact ⟨s,t,hr,aTriggerOnlyFromCE s t hat hs,hs,hat⟩

#print axioms aTriggerOnlyFromFive
#print axioms fiveYieldATrigger
#print axioms haltIffReachableFive


/-- Joint excluded pair, not a one-sided or DFA-only fact. -/
def BadBZeroWrite (s : Config) : Prop :=
  s.mode = .mBR ∧ OTop s.L ∧ ∃ n R, s.R = (.O,n+1)::R

private theorem wPushLeftNonO (n : Nat) (L : List (TokL × Nat)) :
    ¬ OTop (pushWL (n+1) L) := by
  rcases L with _ | ⟨⟨t,k⟩,Lt⟩
  · simp [OTop,pushWL]
  · cases t <;> simp [OTop,pushWL]

private theorem aWordLeftNonO (n : Nat) (L : List (TokL × Nat)) :
    ¬ OTop (pushWL n (pushZ1L (pushOL 1 L))) := by
  cases n with
  | succ n => exact wPushLeftNonO n _
  | zero =>
    obtain ⟨k,Lt,he⟩ := oPushPositive 0 L
    change ¬ OTop (pushZ1L (pushOL 1 L))
    rw [he]
    rcases k with _ | _ | k
    · simp [pushZ1L,OTop]
    · exact wPushLeftNonO 0 _
    · simp [pushZ1L,OTop]

private theorem pushORShort (R : List (TokR × Nat)) (h : startsOR R = false) :
    ∃ Rt, pushOR 1 R = (.O,0)::Rt := by
  refine ⟨R,?_⟩
  rcases R with _ | ⟨⟨tag,k⟩,Rt⟩
  · rfl
  · cases tag <;> simp_all [startsOR,pushOR]

private theorem pairWriteNonO (q : Nat) (R : List (TokR × Nat))
    (h : startsOR R = false) : startsOR (push01PairsR q R) = false := by
  rcases q with _ | _ | q
  · exact h
  · obtain ⟨Rt,hr⟩ := pushORShort R h
    change startsOR (pushZ1R (pushOR 1 R)) = false
    rw [hr]
    rfl
  · rfl

/-- All incoming macro branches rule out a multi-zero write onto B's
O-headed left side. The exclusions use the source's canonical sides and
pinned guard, not any bound on the counters or the number of steps. -/
theorem next_not_bad_b_zero_write (s t : Config)
    (hL : validSideL s.L = true) (hR : validSideR s.R = true)
    (hg : accMode s.mode (dfaL s.L) (dfaR s.R) = true)
    (hs : stepMacro s = some t) : ¬ BadBZeroWrite t := by
  rintro ⟨hm,hl,n,R,hrr⟩
  rcases s with ⟨m,L,S⟩
  cases m with
  | mAR =>
    rcases S with _ | ⟨⟨tag,k⟩,Rt⟩
    · simp [stepMacro] at hs
      subst t
      simp at hrr
    · cases tag with
      | O => simp [stepMacro] at hs; subst t; cases hm
      | W =>
        by_cases hp : k % 2 == 0 <;> simp [stepMacro,hp] at hs <;> subst t
        · exact aWordLeftNonO _ _ hl
        · cases hm
      | Z =>
        cases k with
        | succ k => simp [stepMacro] at hs; subst t; cases hm
        | zero =>
          simp [stepMacro] at hs
          subst t
          change Rt = (.O,n+1)::R at hrr
          subst Rt
          simp [validSideR] at hR
  | mBR =>
    rcases S with _ | ⟨⟨tag,k⟩,Rt⟩
    · simp [stepMacro] at hs; subst t; cases hm
    · cases tag with
      | Z => simp [stepMacro] at hs; subst t; cases hm
      | W => simp [stepMacro] at hs; subst t; cases hm
      | O =>
        rcases Rt with _ | ⟨⟨tag,e⟩,Rt⟩
        · simp [stepMacro] at hs; subst t; cases hm
        · cases tag with
          | O => simp [stepMacro] at hs
          | Z =>
            rcases e with _ | _ | e
            · simp [stepMacro] at hs; subst t; cases hm
            · simp [stepMacro] at hs
              subst t
              change Rt = (.O,n+1)::R at hrr
              subst Rt
              simp [validSideR] at hR
            · simp [stepMacro] at hs; subst t; cases hm
          | W =>
            cases L with
            | nil =>
              by_cases hp : e % 2 == 0 <;> simp [stepMacro,hp] at hs <;> subst t
              · cases hm
              · simp [OTop] at hl
            | cons _ _ => simp [stepMacro] at hs; subst t; cases hm
  | mCL =>
    rcases L with _ | ⟨⟨tag,k⟩,Lt⟩
    · simp [stepMacro] at hs; subst t; cases hm
    · cases tag with
      | Z => simp [stepMacro] at hs; subst t; cases hm
      | W => simp [stepMacro] at hs; subst t; cases hm
      | O =>
        rcases k with _ | _ | _ | k
        · simp [stepMacro] at hs
          subst t
          obtain ⟨j,L',hh⟩ := hl
          change Lt = (.O,j)::L' at hh
          subst Lt
          simp [validSideL] at hL
        · simp [stepMacro] at hs; subst t; cases hm
        · rcases Lt with _ | ⟨⟨tag,j⟩,Lt⟩
          · simp [stepMacro] at hs; subst t; cases hm
          · cases tag <;> cases j <;> simp [stepMacro] at hs <;> subst t <;> cases hm
        · simp [stepMacro] at hs; subst t; cases hm
  | mEL =>
    rcases L with _ | ⟨⟨tag,k⟩,Lt⟩
    · simp [stepMacro] at hs; subst t; cases hm
    · cases tag with
      | Z => cases k <;> simp [stepMacro] at hs <;> subst t <;> cases hm
      | W => simp [stepMacro] at hs; subst t; cases hm
      | O =>
        cases k with
        | succ k => simp [stepMacro] at hs; subst t; cases hm
        | zero =>
          rcases Lt with _ | ⟨⟨tag,j⟩,Lt⟩
          · simp [stepMacro] at hs; subst t; cases hm
          · cases tag <;> cases j <;> simp [stepMacro] at hs <;> subst t <;> cases hm
  | mFL =>
    rcases L with _ | ⟨⟨tag,k⟩,Lt⟩
    · simp [stepMacro] at hs
    · cases tag with
      | Z => simp [stepMacro] at hs
      | W => simp [stepMacro] at hs
      | O =>
        by_cases hk : k % 2 = 1
        · simp [stepMacro,hk] at hs; subst t; cases hm
        · have h0 : k % 2 = 0 := by omega
          have hr0 : startsOR S = false := by
            rcases S with _ | ⟨⟨tag,j⟩,Rt⟩
            · rfl
            · cases tag with
              | Z => rfl
              | W => rfl
              | O => exact (fGuardNoRightO _ _ _ hg).elim
          have hh := pushORShort _ (pairWriteNonO (k/2) _ hr0)
          obtain ⟨Rt,he⟩ := hh
          obtain ⟨_,hr⟩ := fRightProj k Lt S t h0 hs
          rw [hr,he] at hrr
          simp at hrr

#print axioms next_not_bad_b_zero_write

theorem root_not_bad_b_zero_write (s : Config) (hr : MacroReach s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    ¬ BadBZeroWrite s := by
  cases hr with
  | root => simp [BadBZeroWrite,macroRoot]
  | next hu hs =>
    exact next_not_bad_b_zero_write _ _ (canonical _ hu).1 (canonical _ hu).2 (guarded _ hu) hs

theorem aTwoHasRightOFromPredecessor (s t : Config) (Lt : List (TokL × Nat))
    (hg : accMode s.mode (dfaL s.L) (dfaR s.R) = true)
    (hs : stepMacro s = some t) (hm : t.mode = .mAR)
    (hl : t.L = (.O,1)::Lt) : StartsO t.R := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    obtain ⟨xs,he⟩ := aToAOne L R t hm hs
    rw [he] at hl
    simp at hl
  | mBR =>
    obtain ⟨xs,he⟩ := bToAOne L R t hm hs
    rw [he] at hl
    simp at hl
  | mCL =>
    have hCR := cGuardRightO L R hg
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact hCR
      | exact startsO_pushOne _
      | (change pushOL 1 (pushZL (0+1) _) = (.O,1)::Lt at hl
         obtain ⟨xs,he⟩ := pushOneAfterZeroL 0 _
         rw [he] at hl
         simp at hl)
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact startsO_pushOne _
      | (change pushOL 1 (pushZL (0+1) _) = (.O,1)::Lt at hl
         obtain ⟨xs,he⟩ := pushOneAfterZeroL 0 _
         rw [he] at hl
         simp at hl)
  | mFL => macro_cases hs into t <;> contradiction

theorem aAtLeastTwoHasRightOFromRoot (s : Config) (hr : MacroReach s)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mAR) (hl : ∃ n Lt, s.L = (.O,n+1)::Lt) : StartsO s.R := by
  obtain ⟨n,Lt,he⟩ := hl
  cases n with
  | zero =>
    cases hr with
    | root => cases hm
    | next hu hs =>
      exact aTwoHasRightOFromPredecessor _ _ Lt (guarded _ hu) hs hm he
  | succ n =>
    rcases s with ⟨q,L,R⟩
    change q = .mAR at hm
    subst q
    change L = _ at he
    subst L
    obtain ⟨Rt,hr⟩ := aLongLeftForcesRightOne n Lt R (guarded _ hr)
    exact ⟨0,Rt,hr⟩

#print axioms aAtLeastTwoHasRightOFromRoot

def ThreeOrMore (L : List (TokL × Nat)) : Prop := ∃ n Lt, L = (.O,n+2)::Lt

private theorem pushOneLong (L : List (TokL × Nat)) (h : ThreeOrMore (pushOL 1 L)) :
    ∃ n Lt, L = (.O,n+1)::Lt := by
  rcases L with _ | ⟨⟨tag,k⟩,Lt⟩
  · simp [pushOL,ThreeOrMore] at h
  · cases tag with
    | Z => simp [pushOL,ThreeOrMore] at h
    | W => simp [pushOL,ThreeOrMore] at h
    | O =>
      obtain ⟨n,R,hr⟩ := h
      change ((.O,k+1)::Lt : List (TokL × Nat)) = (.O,n+2)::R at hr
      have he := (Prod.mk.inj (List.cons.inj hr).1).2
      have hk : k = n+1 := by omega
      exact ⟨n,Lt,by rw [hk]⟩

private theorem twoAfterZero (k : Nat) (L : List (TokL × Nat)) :
    ∃ Lt, pushOL 2 (pushZL (k+1) L) = (.O,1)::Lt := by
  have hn := nonOAfterPushZeroL k L
  cases he : pushZL (k+1) L with
  | nil => exact ⟨_,rfl⟩
  | cons a xs =>
    rcases a with ⟨tag,d⟩
    cases tag with
    | O => simp [he,startsOL] at hn
    | Z => exact ⟨_,rfl⟩
    | W => exact ⟨_,rfl⟩

private theorem fRightIsOne (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (t : Config) (hm : t.mode = .mBR) (hs : stepMacro ⟨.mFL,L,R⟩ = some t)
    (hg : accMode .mFL (dfaL L) (dfaR R) = true) :
    ∃ Rt, t.R = (.O,0)::Rt := by
  have hn : startsOR R = false := by
    rcases R with _ | ⟨⟨tag,j⟩,Rt⟩
    · rfl
    · cases tag with
      | Z => rfl
      | W => rfl
      | O => exact (fGuardNoRightO _ _ _ hg).elim
  macro_cases hs into t <;> try contradiction
  all_goals exact pushORShort _ (pairWriteNonO _ _ hn)

theorem bLongLeftForcesRightOneFromPredecessor (s t : Config)
    (hL : validSideL s.L = true) (hg : accMode s.mode (dfaL s.L) (dfaR s.R) = true)
    (ha : s.mode = .mAR → (∃ n Lt, s.L = (.O,n+1)::Lt) → StartsO s.R)
    (hs : stepMacro s = some t) (hm : t.mode = .mBR) (hl : ThreeOrMore t.L) :
    ∃ Rt, t.R = (.O,0)::Rt := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mFL => exact fRightIsOne L R t hm hs hg
  | mAR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (change ThreeOrMore (pushWL _ (pushZ1L (pushOL 1 _))) at hl
         exfalso
         obtain ⟨k,Rt,hh⟩ := hl
         exact aWordLeftNonO _ _ ⟨k+2,Rt,hh⟩)
      | (exfalso
         obtain ⟨n,Lt,hh⟩ := pushOneLong _ hl
         obtain ⟨_,Rt,hr⟩ := ha rfl ⟨n,Lt,hh⟩
         cases hr)
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (exfalso
         obtain ⟨k,Lt,hh⟩ := hl
         obtain ⟨Lt',he⟩ := twoAfterZero _ _
         rw [he] at hh
         simp at hh)
      | (simp [ThreeOrMore] at hl)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    obtain ⟨k,Lt,hh⟩ := hl
    simp_all [validSideL]
  | mEL => macro_cases hs into t <;> contradiction

theorem bLongLeftFromRoot (s : Config) (hr : MacroReach s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mBR) (hl : ThreeOrMore s.L) : ∃ Rt, s.R = (.O,0)::Rt := by
  cases hr with
  | root => simp [macroRoot,ThreeOrMore] at hl
  | next hu hs =>
    exact bLongLeftForcesRightOneFromPredecessor _ _ (canonical _ hu).1 (guarded _ hu)
      (aAtLeastTwoHasRightOFromRoot _ hu guarded) hs hm hl

#print axioms root_not_bad_b_zero_write
#print axioms bLongLeftFromRoot

theorem cNoLongLeftFromPredecessor (s t : Config)
    (hL : validSideL s.L = true)
    (ha : s.mode = .mAR → (∃ n Lt, s.L = (.O,n+1)::Lt) → StartsO s.R)
    (hb : s.mode = .mBR → ThreeOrMore s.L → ∃ Rt, s.R = (.O,0)::Rt)
    (hs : stepMacro s = some t) (hm : t.mode = .mCL) : ¬ ThreeOrMore t.L := by
  intro hl
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    obtain ⟨n,Lt,hh⟩ := pushOneLong _ hl
    obtain ⟨_,Rt,hr⟩ := ha rfl ⟨n,Lt,hh⟩
    cases hr
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (obtain ⟨k,Lt,hh⟩ := hl
         obtain ⟨Lt',he⟩ := twoAfterZero _ _
         rw [he] at hh
         simp at hh)
      | (obtain ⟨Rt,hh⟩ := hb rfl hl
         cases hh)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (simp [ThreeOrMore] at hl; done)
      | (obtain ⟨k,Lt,hh⟩ := hl
         simp_all [validSideL])
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (simp [ThreeOrMore] at hl; done)
      | (obtain ⟨k,Lt,hh⟩ := hl
         simp_all [validSideL])
  | mFL => macro_cases hs into t <;> contradiction

theorem cNoLongLeftFromRoot (s : Config) (hr : MacroReach s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mCL) : ¬ ThreeOrMore s.L := by
  cases hr with
  | root => cases hm
  | next hu hs =>
    exact cNoLongLeftFromPredecessor _ _ (canonical _ hu).1
      (aAtLeastTwoHasRightOFromRoot _ hu guarded) (bLongLeftFromRoot _ hu canonical guarded) hs hm

#print axioms cNoLongLeftFromRoot

def ZeroLeft (L : List (TokL × Nat)) : Prop := ∃ n Lt, L = (.Z,n)::Lt

private theorem oNotZero (L : List (TokL × Nat)) (ho : OTop L) : ¬ ZeroLeft L := by
  obtain ⟨n,Lt,rfl⟩ := ho
  simp [ZeroLeft]

private theorem wLeftPositive (n : Nat) (L : List (TokL × Nat)) :
    ∃ k Lt, pushWL (n+1) L = (.W,k)::Lt := by
  rcases L with _ | ⟨⟨t,k⟩,Lt⟩
  · exact ⟨_,_,rfl⟩
  · cases t <;> exact ⟨_,_,rfl⟩

private theorem aWordLeftNonZ (n : Nat) (L : List (TokL × Nat)) (ho : OTop L) :
    ¬ ZeroLeft (pushWL n (pushZ1L (pushOL 1 L))) := by
  cases n with
  | succ n =>
    obtain ⟨k,Lt,he⟩ := wLeftPositive n (pushZ1L (pushOL 1 L))
    rw [he]
    simp [ZeroLeft]
  | zero =>
    obtain ⟨k,Lt,rfl⟩ := ho
    cases k with
    | zero =>
      obtain ⟨j,L',he⟩ := wLeftPositive 0 Lt
      change ¬ ZeroLeft (pushWL 1 Lt)
      rw [he]
      simp [ZeroLeft]
    | succ k => simp [pushWL,pushOL,pushZ1L,ZeroLeft]

theorem bZeroLeftForcesRightLong (s t : Config)
    (ha : s.mode = .mAR → OTop s.L) (hg : accMode s.mode (dfaL s.L) (dfaR s.R) = true)
    (hs : stepMacro s = some t) (hm : t.mode = .mBR) (hz : ZeroLeft t.L) :
    ∃ n Rt, t.R = (.O,n+1)::Rt := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (oNotZero _ (oPushPositive 0 _) hz).elim
      | exact (aWordLeftNonZ _ _ (ha rfl) hz).elim
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (obtain ⟨Lt,he⟩ := twoAfterZero _ _
         change ZeroLeft (pushOL 2 (pushZL (_+1) _)) at hz
         rw [he] at hz
         simp [ZeroLeft] at hz)
      | (simp [ZeroLeft] at hz)
  | mCL =>
    obtain ⟨n,Rt,rfl⟩ := cGuardRightO L R hg
    macro_cases hs into t <;> try contradiction
    exact ⟨n,Rt,rfl⟩
  | mEL => macro_cases hs into t <;> contradiction
  | mFL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (oNotZero _ (oPushPositive 0 _) hz).elim
      | exact (oNotZero _ (oPushPositive 2 _) hz).elim
      | (simp [ZeroLeft] at hz)

theorem bZeroLeftFromRoot (s : Config) (hr : MacroReach s)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mBR) (hz : ZeroLeft s.L) : ∃ n Rt, s.R = (.O,n+1)::Rt := by
  cases hr with
  | root => simp [ZeroLeft,macroRoot] at hz
  | next hu hs =>
    exact bZeroLeftForcesRightLong _ _ (aLeftFromRoot _ hu) (guarded _ hu) hs hm hz

theorem cNoZeroLeftFromPredecessor (s t : Config)
    (hL : validSideL s.L = true)
    (hb : s.mode = .mBR → ZeroLeft s.L → ∃ n Rt, s.R = (.O,n+1)::Rt)
    (hs : stepMacro s = some t) (hm : t.mode = .mCL) : ¬ ZeroLeft t.L := by
  intro hz
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    exact oNotZero _ (oPushPositive 0 _) hz
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (obtain ⟨Lt,he⟩ := twoAfterZero _ _
         change ZeroLeft (pushOL 2 (pushZL (_+1) _)) at hz
         rw [he] at hz
         simp [ZeroLeft] at hz)
      | (obtain ⟨n,Rt,he⟩ := hb rfl hz
         cases he)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (simp [ZeroLeft] at hz; done)
      | (obtain ⟨k,Lt,hh⟩ := hz
         simp_all [validSideL])
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (simp [ZeroLeft] at hz; done)
      | (obtain ⟨k,Lt,hh⟩ := hz
         simp_all [validSideL])
  | mFL => macro_cases hs into t <;> contradiction

theorem cNoZeroLeftFromRoot (s : Config) (hr : MacroReach s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mCL) : ¬ ZeroLeft s.L := by
  cases hr with
  | root => cases hm
  | next hu hs =>
    exact cNoZeroLeftFromPredecessor _ _ (canonical _ hu).1
      (bZeroLeftFromRoot _ hu guarded) hs hm

#print axioms cNoZeroLeftFromRoot

def WordLeft (L : List (TokL × Nat)) : Prop := ∃ n Lt, L = (.W,n)::Lt

private theorem oNotWord (L : List (TokL × Nat)) (ho : OTop L) : ¬ WordLeft L := by
  obtain ⟨n,Lt,rfl⟩ := ho
  simp [WordLeft]

theorem bWordLeftForcesRightOFromPredecessor (s t : Config)
    (hs : stepMacro s = some t) (hm : t.mode = .mBR) (hw : WordLeft t.L) : StartsO t.R := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact startsO_pushOne _
      | exact (oNotWord _ (oPushPositive 0 _) hw).elim
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact startsO_pushOne _
      | (exfalso
         obtain ⟨Lt,he⟩ := twoAfterZero _ _
         change WordLeft (pushOL 2 (pushZL (_+1) _)) at hw
         rw [he] at hw
         simp [WordLeft] at hw)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    exact startsO_pushOne _
  | mEL => macro_cases hs into t <;> contradiction
  | mFL =>
    macro_cases hs into t <;> try contradiction
    all_goals exact startsO_pushOne _

theorem bWordLeftFromRoot (s : Config) (hr : MacroReach s)
    (hm : s.mode = .mBR) (hw : WordLeft s.L) : StartsO s.R := by
  cases hr with
  | root => simp [WordLeft,macroRoot] at hw
  | next _ hs => exact bWordLeftForcesRightOFromPredecessor _ _ hs hm hw

/-- All four remaining halting precursors are in mode E.
(The count fields are zero-based.) -/
inductive EOnlyHazard : Config → Prop
  | longZero (L R) : EOnlyHazard ⟨.mEL,(.Z,1)::(.O,0)::L,R⟩
  | oneLongZero (L R) : EOnlyHazard ⟨.mEL,(.O,0)::(.Z,1)::(.O,0)::L,R⟩
  | word (n : Nat) (L R) : n % 2 = 0 →
      EOnlyHazard ⟨.mEL,(.Z,0)::(.W,0)::(.O,n)::L,R⟩
  | oneWord (n : Nat) (L R) : n % 2 = 0 →
      EOnlyHazard ⟨.mEL,(.O,0)::(.Z,0)::(.W,0)::(.O,n)::L,R⟩

private theorem cWordHazardHasEPredecessor (s t : Config) (n : Nat) (Lt : List (TokL × Nat))
    (hf : s.mode = .mCL → ¬ ThreeOrMore s.L)
    (hb : s.mode = .mBR → WordLeft s.L → StartsO s.R)
    (hs : stepMacro s = some t) (hm : t.mode = .mCL)
    (hl : t.L = (.W,0)::(.O,n)::Lt) (hn : n % 2 = 0) : EOnlyHazard s := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    exact (oNotWord _ (oPushPositive 0 _) ⟨0,_,hl⟩).elim
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (change pushOL 2 (pushZL (_+1) _) = _ at hl
         obtain ⟨Lt',he⟩ := twoAfterZero _ _
         rw [he] at hl
         simp at hl)
      | (obtain ⟨k,Rt,he⟩ := hb rfl ⟨0,_,hl⟩
         cases he)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals exact (hf rfl ⟨0,_,rfl⟩).elim
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (simp at hl; done)
      | (dsimp only at hl
         rw [hl]
         first | exact .word n Lt R hn | exact .oneWord n Lt R hn)
  | mFL => macro_cases hs into t <;> contradiction

theorem haltIffReachableEOnly
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    (∃ t, MacroReach t ∧ stepMacro t = none) ↔ ∃ s, MacroReach s ∧ EOnlyHazard s := by
  rw [haltIffReachableFive canonical guarded]
  constructor
  · rintro ⟨s,hr,h⟩
    cases h with
    | cZ L R => exact (cNoZeroLeftFromRoot _ hr canonical guarded rfl ⟨0,_,rfl⟩).elim
    | cO L R => exact (cNoLongLeftFromRoot _ hr canonical guarded rfl ⟨0,_,rfl⟩).elim
    | eZ L R => exact ⟨_,hr,.longZero L R⟩
    | eO L R => exact ⟨_,hr,.oneLongZero L R⟩
    | cW n L R hn =>
      cases hr with
      | next hp hs =>
        exact ⟨_,hp,cWordHazardHasEPredecessor _ _ n L
          (cNoLongLeftFromRoot _ hp canonical guarded) (bWordLeftFromRoot _ hp)
          hs rfl rfl hn⟩
  · rintro ⟨s,hr,h⟩
    cases h with
    | longZero L R => exact ⟨_,hr,.eZ L R⟩
    | oneLongZero L R => exact ⟨_,hr,.eO L R⟩
    | word n L R hn =>
      refine ⟨⟨.mCL,(.W,0)::(.O,n)::L,pushOR 1 R⟩,.next hr rfl,?_⟩
      exact .cW n L _ hn
    | oneWord n L R hn =>
      refine ⟨⟨.mCL,(.W,0)::(.O,n)::L,pushOR 1 (pushZ1R R)⟩,.next hr rfl,?_⟩
      exact .cW n L _ hn

#print axioms haltIffReachableEOnly

private theorem eHazardChangeRight {L : List (TokL × Nat)} {R R' : List (TokR × Nat)}
    (h : EOnlyHazard ⟨.mEL,L,R⟩) : EOnlyHazard ⟨.mEL,L,R'⟩ := by
  cases h with
  | longZero L R => exact .longZero L R'
  | oneLongZero L R => exact .oneLongZero L R'
  | word n L R hn => exact .word n L R' hn
  | oneWord n L R hn => exact .oneWord n L R' hn

/-- Left stacks which an E sweep will expose as a halting precursor.
E consumes a whole W token, optionally with one O immediately before it. -/
inductive EDangerStack : List (TokL × Nat) → Prop
  | now {L} : EOnlyHazard ⟨.mEL,L,[]⟩ → EDangerStack L
  | stripW {L} (j : Nat) : EDangerStack L → EDangerStack ((.W,j)::L)
  | stripOneW {L} (j : Nat) : EDangerStack L → EDangerStack ((.O,0)::(.W,j)::L)

def CSweepHazard (s : Config) : Prop :=
  s.mode = .mCL ∧ ∃ L, s.L = (.O,1)::L ∧ EDangerStack L

private theorem eDangerExposesHazard {L : List (TokL × Nat)} (h : EDangerStack L)
    (R : List (TokR × Nat)) (hr : MacroReach ⟨.mEL,L,R⟩) :
    ∃ t, MacroReach t ∧ EOnlyHazard t := by
  induction h generalizing R with
  | now h => exact ⟨_,hr,eHazardChangeRight h⟩
  | stripW j _ ih =>
    exact ih (pushWR (j+1) R) (.next hr rfl)
  | stripOneW j _ ih =>
    exact ih (pushWR (j+1) (pushZ1R R)) (.next hr rfl)

private theorem cSweepReachesHazard (s : Config) (hr : MacroReach s)
    (h : CSweepHazard s) : ∃ t, MacroReach t ∧ EOnlyHazard t := by
  rcases s with ⟨mode,L,R⟩
  rcases h with ⟨hm,Lt,hl,hd⟩
  cases hm
  change L = _ at hl
  subst L
  exact eDangerExposesHazard hd _ (.next hr rfl)

private theorem eHasEarlierCSweep (s : Config) (hr : MacroReach s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mEL) (hd : EDangerStack s.L) :
    ∃ u, MacroReach u ∧ CSweepHazard u := by
  induction hr with
  | root => cases hm
  | @next s t hp hs ih =>
    have hn := cNoLongLeftFromRoot s hp canonical guarded
    rcases s with ⟨m,L,R⟩
    cases m with
    | mAR => macro_cases hs into t <;> contradiction
    | mBR => macro_cases hs into t <;> contradiction
    | mCL =>
      macro_cases hs into t <;> try contradiction
      all_goals first
        | exact ⟨_,hp,rfl,_,rfl,hd⟩
        | exact (hn rfl ⟨0,_,rfl⟩).elim
    | mEL =>
      macro_cases hs into t <;> try contradiction
      all_goals first
        | exact ih rfl (.stripW _ hd)
        | exact ih rfl (.stripOneW _ hd)
    | mFL => macro_cases hs into t <;> contradiction

theorem haltIffReachableCSweep
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    (∃ t, MacroReach t ∧ stepMacro t = none) ↔ ∃ s, MacroReach s ∧ CSweepHazard s := by
  rw [haltIffReachableEOnly canonical guarded]
  constructor
  · rintro ⟨⟨mode,L,R⟩,hr,h⟩
    have hm : mode = .mEL := by cases h <;> rfl
    subst mode
    exact eHasEarlierCSweep _ hr canonical guarded rfl (.now (eHazardChangeRight h))
  · rintro ⟨s,hr,h⟩
    exact cSweepReachesHazard s hr h

#print axioms haltIffReachableCSweep
/-- The guarded B pair assembled from authentic half tapes at ordinary ticks
42 and 4 passes the original DFA. The new joint rule, not the DFA, excludes it. -/
theorem guarded_spliced_b_has_bad_zero_write :
    let s : Config := ⟨.mBR,[(.O,2)],[(.O,1)]⟩
    validSideL s.L = true ∧ validSideR s.R = true ∧
      accMode s.mode (dfaL s.L) (dfaR s.R) = true ∧ BadBZeroWrite s := by
  refine ⟨rfl,rfl,by decide,?_⟩
  exact ⟨rfl,⟨2,[],rfl⟩,0,[],rfl⟩

#print axioms guarded_spliced_b_has_bad_zero_write

/-- A W=1 word followed by an O run selected by an arbitrary count predicate. -/
def WordOneMatch (P : Nat → Prop) : List (TokL × Nat) → Prop
  | (.W,0)::(.O,n)::_ => P n
  | _ => False

def ZeroWordTopMatch (P : Nat → Prop) : List (TokL × Nat) → Prop
  | (.Z,_)::L => WordOneMatch P L
  | _ => False

/-- Some left suffix starts with Z of any count, W1, then a selected O run. -/
def HasZeroWordMatch (P : Nat → Prop) : List (TokL × Nat) → Prop
  | [] => False
  | a::L => ZeroWordTopMatch P (a::L) ∨ HasZeroWordMatch P L

/-- Sufficient (not necessary for all halts) earlier targets for the W1 branch. -/
inductive EWordBirthFor (P : Nat → Prop) : Config → Prop
  | two (L R) : WordOneMatch P L → EWordBirthFor P ⟨.mEL,(.O,1)::L,R⟩
  | zeroOne (L R) : WordOneMatch P L → EWordBirthFor P ⟨.mEL,(.Z,0)::(.O,0)::L,R⟩
  | oneZeroOne (L R) : WordOneMatch P L → EWordBirthFor P ⟨.mEL,(.O,0)::(.Z,0)::(.O,0)::L,R⟩

section WordCount
variable {P : Nat → Prop}

private theorem oHasZeroWord (n : Nat) (L : List (TokL × Nat)) :
    HasZeroWordMatch P ((.O,n)::L) ↔ HasZeroWordMatch P L := by
  change (False ∨ HasZeroWordMatch P L) ↔ HasZeroWordMatch P L
  simp
private theorem wHasZeroWord (n : Nat) (L : List (TokL × Nat)) :
    HasZeroWordMatch P ((.W,n)::L) ↔ HasZeroWordMatch P L := by
  change (False ∨ HasZeroWordMatch P L) ↔ HasZeroWordMatch P L
  simp
private theorem zHasZeroWord (n : Nat) (L : List (TokL × Nat)) :
    HasZeroWordMatch P ((.Z,n)::L) ↔ WordOneMatch P L ∨ HasZeroWordMatch P L := Iff.rfl

private theorem wordInTail (a : TokL × Nat) (L : List (TokL × Nat)) :
    HasZeroWordMatch P L → HasZeroWordMatch P (a::L) := Or.inr

private theorem pushOHasZeroWord (k : Nat) (L : List (TokL × Nat)) :
    HasZeroWordMatch P (pushOL k L) → HasZeroWordMatch P L := by
  cases k with
  | zero => exact id
  | succ k =>
    rcases L with _ | ⟨⟨t,n⟩,Lt⟩
    · simp [pushOL,HasZeroWordMatch,ZeroWordTopMatch]
    · cases t <;> simp [pushOL,oHasZeroWord]

private theorem pushWHasZeroWord (k : Nat) (L : List (TokL × Nat)) :
    HasZeroWordMatch P (pushWL k L) → HasZeroWordMatch P L := by
  cases k with
  | zero => exact id
  | succ k =>
    rcases L with _ | ⟨⟨t,n⟩,Lt⟩
    · simp [pushWL,HasZeroWordMatch,ZeroWordTopMatch]
    · cases t <;> simp [pushWL,wHasZeroWord]

private theorem pushZOneWordBirth (L : List (TokL × Nat)) :
    HasZeroWordMatch P (pushZ1L L) → HasZeroWordMatch P L ∨ WordOneMatch P L := by
  rcases L with _ | ⟨⟨t,n⟩,Lt⟩
  · simp [pushZ1L,HasZeroWordMatch]
  · cases t with
    | Z => simp [pushZ1L,zHasZeroWord,WordOneMatch]
    | W => simp [pushZ1L,zHasZeroWord,wHasZeroWord,or_comm]
    | O =>
      rcases n with _ | _ | n
      · simp [pushZ1L,zHasZeroWord,oHasZeroWord,WordOneMatch]
      · intro h
        exact Or.inl (wordInTail _ _ (pushWHasZeroWord 1 Lt h))
      · simp [pushZ1L,wHasZeroWord,oHasZeroWord,WordOneMatch]

private theorem pushZWordBirth (n : Nat) (L : List (TokL × Nat))
    (hB : n = 0 ∨ ¬ OTop L) :
    HasZeroWordMatch P (pushZL (n+1) L) → HasZeroWordMatch P L ∨ WordOneMatch P L := by
  cases n with
  | zero => exact pushZOneWordBirth L
  | succ n =>
    have hn : ¬ OTop L := hB.resolve_left (by omega)
    rcases L with _ | ⟨⟨t,k⟩,Lt⟩
    · simp [pushZL,pushZ1L,HasZeroWordMatch]
    · cases t with
      | O => exact (hn ⟨k,Lt,rfl⟩).elim
      | Z => simp [pushZL,pushZ1L,zHasZeroWord,WordOneMatch]
      | W => simp [pushZL,pushZ1L,zHasZeroWord,wHasZeroWord,or_comm]

private theorem shorterZHasZeroWord (n k : Nat) (L : List (TokL × Nat)) :
    HasZeroWordMatch P (tailZL n L) → HasZeroWordMatch P ((.Z,k)::L) := by
  cases n <;> simp [tailZL,zHasZeroWord] <;> exact Or.inr

private theorem shorterWHasZeroWord (n k : Nat) (L : List (TokL × Nat)) :
    HasZeroWordMatch P (tailWL n L) → HasZeroWordMatch P ((.W,k)::L) := by
  cases n <;> simp [tailWL,wHasZeroWord]

private theorem shorterOHasZeroWord (n k : Nat) (L : List (TokL × Nat)) :
    HasZeroWordMatch P (tailOL n L) → HasZeroWordMatch P ((.O,k)::L) := by
  cases n <;> simp [tailOL,oHasZeroWord]

private theorem onePushNeverWordOneOdd (L : List (TokL × Nat)) :
    ¬ WordOneMatch P (pushOL 1 L) := by
  obtain ⟨n,Lt,he⟩ := oPushPositive 0 L
  rw [he]
  simp [WordOneMatch]

private theorem pushZWordBirth' (n : Nat) (L : List (TokL × Nat))
    (ht : HasZeroWordMatch P (pushZL (n+1) L)) (hB : n = 0 ∨ ¬ OTop L) :
    HasZeroWordMatch P L ∨ WordOneMatch P L := pushZWordBirth n L hB ht

private theorem eTailWordBirth (d : Nat) (L : List (TokL × Nat))
    (h : HasZeroWordMatch P (pushOL 1 (pushZ1L (tailOL d L)))) :
    HasZeroWordMatch P ((.O,d+1)::L) ∨ (d = 0 ∧ WordOneMatch P L) := by
  rcases pushZOneWordBirth _ (pushOHasZeroWord 1 _ h) with h | h
  · exact Or.inl (shorterOHasZeroWord d _ L h)
  · cases d with
    | zero => exact Or.inr ⟨rfl,h⟩
    | succ d => simp [tailOL,WordOneMatch] at h

/-- First creation can only come from an actual zero write at B or E.
This theorem is not a finite-prefix check: the source and result have
arbitrary multiplicities and arbitrary tails. -/
theorem oneStepZeroWordBirthFor (s t : Config)
    (hc : s.mode = .mCL → ¬ ZeroLeft s.L ∧ ¬ ThreeOrMore s.L)
    (hb : ¬ BadBZeroWrite s)
    (hs : stepMacro s = some t) (ht : HasZeroWordMatch P t.L) :
    HasZeroWordMatch P s.L ∨ (s.mode = .mBR ∧ WordOneMatch P s.L) ∨
      (s.mode = .mEL ∧ ∃ L, s.L = (.O,1)::L ∧ WordOneMatch P L) := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact ht
      | exact pushOHasZeroWord 1 _ ht
      | exact ((pushZOneWordBirth _ (pushWHasZeroWord _ _ ht)).resolve_right
          (onePushNeverWordOneOdd _)) |> pushOHasZeroWord 1 _
      | exact ((pushZOneWordBirth _ (pushWHasZeroWord _ _ (pushOHasZeroWord 1 _ ht))).resolve_right
          (onePushNeverWordOneOdd _)) |> pushOHasZeroWord 1 _
  | mBR =>
    have hb' (d : Nat) (Rt : List (TokR × Nat)) (he : R = (.O,d)::Rt) :
        d = 0 ∨ ¬ OTop L := by
      cases d with
      | zero => exact Or.inl rfl
      | succ d => exact Or.inr fun ho => hb ⟨rfl,ho,_,_,he⟩
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl ht
      | (have h := pushZWordBirth' _ _ (pushOHasZeroWord 1 _ ht) (hb' _ _ rfl)
         exact h.imp_right fun h => Or.inl ⟨rfl,h⟩)
      | (have h := pushZWordBirth' _ _ (pushOHasZeroWord 2 _ ht) (hb' _ _ rfl)
         exact h.imp_right fun h => Or.inl ⟨rfl,h⟩)
      | (simp [HasZeroWordMatch,ZeroWordTopMatch,WordOneMatch] at ht; done)
  | mCL =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact ((hc rfl).1 ⟨_,_,rfl⟩).elim
      | exact ((hc rfl).2 ⟨_,_,rfl⟩).elim
      | exact wordInTail _ _ ht
      | exact wordInTail _ _ (shorterWHasZeroWord _ _ _ (pushOHasZeroWord 3 _ ht))
      | exact shorterWHasZeroWord _ _ _ (pushOHasZeroWord 3 _ ht)
      | (simp [HasZeroWordMatch,ZeroWordTopMatch,WordOneMatch] at ht; done)
  | mEL =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl ht
      | exact Or.inl (wordInTail _ _ ht)
      | exact Or.inl (wordInTail _ _ (wordInTail _ _ ht))
      | exact Or.inl (shorterZHasZeroWord _ _ _ (pushOHasZeroWord 1 _ ht))
      | exact Or.inl (wordInTail _ _ (shorterZHasZeroWord _ _ _ (pushOHasZeroWord 1 _ ht)))
      | (have h := eTailWordBirth _ _ ht
         rcases h with h | ⟨rfl,h⟩
         · exact Or.inl h
         · exact Or.inr (Or.inr ⟨rfl,_,rfl,h⟩))
      | (simp [HasZeroWordMatch,ZeroWordTopMatch,WordOneMatch] at ht; done)
  | mFL =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact wordInTail _ _ ht
      | exact wordInTail _ _ (shorterZHasZeroWord _ _ _ (pushOHasZeroWord 1 _ ht))
      | exact wordInTail _ _ (shorterWHasZeroWord _ _ _ (pushOHasZeroWord 3 _ ht))
      | (simp [HasZeroWordMatch,ZeroWordTopMatch,WordOneMatch] at ht; done)

#print axioms oneStepZeroWordBirthFor

private theorem pushWOnNonOWordOneOdd (k : Nat) (L : List (TokL × Nat))
    (h : ¬ OTop L) : ¬ WordOneMatch P (pushWL (k+1) L) := by
  rcases L with _ | ⟨⟨tag,n⟩,Lt⟩
  · cases k <;> simp [pushWL,WordOneMatch]
  · cases tag with
    | O => exact (h ⟨n,Lt,rfl⟩).elim
    | Z => cases k <;> simp [pushWL,WordOneMatch]
    | W => simp [pushWL,WordOneMatch]

private theorem aWordOneOddImpossible (k : Nat) (L : List (TokL × Nat))
    (hv : validSideL ((.O,0)::L) = true) :
    ¬ WordOneMatch P (pushWL k (pushZ1L (pushOL 1 ((.O,0)::L)))) := by
  change ¬ WordOneMatch P (pushWL k (pushWL 1 L))
  cases k with
  | zero =>
    change ¬ WordOneMatch P (pushWL 1 L)
    apply pushWOnNonOWordOneOdd 0
    rintro ⟨n,Lt,rfl⟩
    simp [validSideL] at hv
  | succ k =>
    obtain ⟨n,Lt,he⟩ := wLeftPositive 0 L
    rw [he]
    simp [pushWL,WordOneMatch]

private theorem twoAfterZeroWordImpossible (n : Nat) (L : List (TokL × Nat)) :
    ¬ WordOneMatch P (pushOL 2 (pushZL (n+1) L)) := by
  obtain ⟨Lt,he⟩ := twoAfterZero n L
  rw [he]
  simp [WordOneMatch]

private theorem twoAfterZeroNotSingle (n : Nat) (L Lt : List (TokL × Nat)) :
    pushOL 2 (pushZL (n+1) L) ≠ (.O,0)::Lt := by
  obtain ⟨Lt',he⟩ := twoAfterZero n L
  rw [he]
  simp

private theorem bWordOneOddFromC (s t : Config)
    (hv : validSideL s.L = true)
    (ha : s.mode = .mAR → OTop s.L)
    (hAO : s.mode = .mAR → (∃ n Lt, s.L = (.O,n+1)::Lt) → StartsO s.R)
    (hs : stepMacro s = some t) (hm : t.mode = .mBR) (hw : WordOneMatch P t.L) :
    s.mode = .mCL ∧ WordOneMatch P (s.L.drop 1) ∧ (∃ L, s.L = (.O,0)::L) := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    all_goals dsimp only at hw
    all_goals first
      | exact (onePushNeverWordOneOdd _ hw).elim
      | (exfalso
         obtain ⟨n,Lt,he⟩ := ha rfl
         cases n with
         | zero =>
           change L = _ at he
           subst L
           exact aWordOneOddImpossible _ _ hv hw
         | succ n =>
           obtain ⟨j,Rt,hh⟩ := hAO rfl ⟨n,Lt,he⟩
           cases hh)
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (twoAfterZeroWordImpossible _ _ hw).elim
      | (simp [WordOneMatch] at hw)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    exact ⟨rfl,hw,_,rfl⟩
  | mEL => macro_cases hs into t <;> contradiction
  | mFL =>
    macro_cases hs into t <;> try contradiction
    all_goals dsimp only at hw
    all_goals first
      | exact (onePushNeverWordOneOdd _ hw).elim
      | (obtain ⟨n,Lt,he⟩ := oPushPositive 2 _
         rw [he] at hw
         simp [WordOneMatch] at hw)
      | (simp [WordOneMatch] at hw)

private theorem pushOneOnO_count (L : List (TokL × Nat))
    (ho : OTop L) : ∃ n Lt, pushOL 1 L = (.O,n+1)::Lt := by
  obtain ⟨n,Lt,rfl⟩ := ho
  exact ⟨n,Lt,rfl⟩

private theorem bOneWithTailFromF (s t : Config) (Lt : List (TokL × Nat))
    (hv : validSideL s.L = true) (ha : s.mode = .mAR → OTop s.L)
    (hs : stepMacro s = some t) (hm : t.mode = .mBR)
    (hl : t.L = (.O,0)::Lt) : StartsO t.R := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    all_goals dsimp only at hl
    all_goals first
      | (obtain ⟨n,Lt,he⟩ := pushOneOnO_count _ (ha rfl)
         rw [he] at hl
         simp at hl)
      | exact (aWordLeftNonO _ _ ⟨0,Lt,hl⟩).elim
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (twoAfterZeroNotSingle _ _ _ hl).elim
      | (simp at hl)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    exact startsO_pushOne _
  | mEL => macro_cases hs into t <;> contradiction
  | mFL =>
    macro_cases hs into t <;> try contradiction
    all_goals exact startsO_pushOne _

private theorem bOneWithTailFromRoot (s : Config) (Lt : List (TokL × Nat)) (hr : MacroReach s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (hm : s.mode = .mBR) (hl : s.L = (.O,0)::Lt) (hne : Lt ≠ []) : StartsO s.R := by
  cases hr with
  | root => simp [macroRoot] at hl; contradiction
  | next hp hs => exact bOneWithTailFromF _ _ _ (canonical _ hp).1 (aLeftFromRoot _ hp) hs hm hl


private theorem wordOneOddNonempty (L : List (TokL × Nat)) (hw : WordOneMatch P L) : L ≠ [] := by
  intro h; subst L; exact hw

private theorem cWordBirthFromE (s t : Config) (L : List (TokL × Nat))
    (hw : WordOneMatch P L)
    (ha : s.mode = .mAR → OTop s.L)
    (hb : s.mode = .mBR → s.L = (.O,0)::L → StartsO s.R)
    (hc : s.mode = .mCL → ¬ ThreeOrMore s.L)
    (hs : stepMacro s = some t) (hm : t.mode = .mCL) (hl : t.L = (.O,0)::L) :
    EWordBirthFor P s := by
  rcases s with ⟨m,S,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    dsimp only at hl
    obtain ⟨n,Lt,he⟩ := pushOneOnO_count _ (ha rfl)
    rw [he] at hl
    simp at hl
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (twoAfterZeroNotSingle _ _ _ hl).elim
      | (obtain ⟨n,Rt,he⟩ := hb rfl hl
         cases he)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals exact (hc rfl ⟨0,_,rfl⟩).elim
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (simp at hl; done)
      | (dsimp only at hl
         rw [hl]
         first | exact .zeroOne L R hw | exact .oneZeroOne L R hw)
  | mFL => macro_cases hs into t <;> contradiction

private theorem bWordBirthAntedated (s : Config) (hr : MacroReach s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mBR) (hw : WordOneMatch P s.L) :
    ∃ u, MacroReach u ∧ EWordBirthFor P u := by
  cases hr with
  | root => exact hw.elim
  | @next p t hp hs =>
    have hh := bWordOneOddFromC p _ (canonical _ hp).1 (aLeftFromRoot _ hp)
      (aAtLeastTwoHasRightOFromRoot _ hp guarded) hs hm hw
    obtain ⟨hmode,hW,L,he⟩ := hh
    have hhW : WordOneMatch P L := by simpa [he] using hW
    cases hp with
    | root => cases hmode
    | @next u p hu hp =>
      exact ⟨_,hu,cWordBirthFromE u p L hhW (aLeftFromRoot _ hu)
        (fun hm hl => bOneWithTailFromRoot u L hu canonical hm hl (wordOneOddNonempty L hhW))
        (cNoLongLeftFromRoot _ hu canonical guarded) hp hmode he⟩

theorem reachableZeroWordHasEarlierBirthFor (s : Config) (hr : MacroReach s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hw : HasZeroWordMatch P s.L) : ∃ u, MacroReach u ∧ EWordBirthFor P u := by
  induction hr with
  | root => simp [macroRoot,oHasZeroWord,HasZeroWordMatch] at hw
  | @next p t hp hs ih =>
    have hh := oneStepZeroWordBirthFor p t
      (fun hm => ⟨cNoZeroLeftFromRoot _ hp canonical guarded hm,
        cNoLongLeftFromRoot _ hp canonical guarded hm⟩)
      (root_not_bad_b_zero_write _ hp canonical guarded) hs hw
    rcases hh with h | ⟨hm,h⟩ | ⟨hm,L,hl,h⟩
    · exact ih h
    · exact bWordBirthAntedated p hp canonical guarded hm h
    · rcases p with ⟨m,S,R⟩
      cases hm
      change S = _ at hl
      subst S
      exact ⟨_,hp,.two L R h⟩

#print axioms reachableZeroWordHasEarlierBirthFor

private theorem wordOddStartsW1 (L : List (TokL × Nat)) (hw : WordOneMatch P L) :
    ∃ Lt, L = (.W,0)::Lt := by
  rcases L with _ | ⟨⟨tag,k⟩,Lt⟩
  · exact hw.elim
  · cases tag with
    | O => exact hw.elim
    | Z => exact hw.elim
    | W =>
      cases k
      · exact ⟨_,rfl⟩
      · exact hw.elim

private theorem pushOHasZeroWordForward (n : Nat) (L : List (TokL × Nat)) :
    HasZeroWordMatch P L → HasZeroWordMatch P (pushOL n L) := by
  cases n with
  | zero => exact id
  | succ n =>
    rcases L with _ | ⟨⟨t,k⟩,Lt⟩
    · exact False.elim
    · cases t <;> simp [pushOL,oHasZeroWord]

private theorem pushZOnWordOneCreates (n : Nat) (L : List (TokL × Nat))
    (hw : WordOneMatch P L) : HasZeroWordMatch P (pushZL (n+1) L) := by
  obtain ⟨Lt,rfl⟩ := wordOddStartsW1 L hw
  cases n <;> exact Or.inl hw

private theorem bWritesZeroIntoW1FromO (L : List (TokL × Nat)) (d : Nat)
    (R : List (TokR × Nat)) (hw : WordOneMatch P L)
    (hv : validSideR ((.O,d)::R) = true) :
    ∃ t, stepMacro ⟨.mBR,L,(.O,d)::R⟩ = some t ∧ HasZeroWordMatch P t.L := by
  have h (k : Nat) := pushOHasZeroWordForward k _ (pushZOnWordOneCreates d L hw)
  rcases R with _ | ⟨⟨tag,n⟩,Rt⟩
  · exact ⟨_,rfl,h 1⟩
  · cases tag with
    | O => exact (adjacentR _ _ _ hv).elim
    | Z =>
      rcases n with _ | _ | n
      · exact ⟨_,rfl,h 1⟩
      · exact ⟨_,rfl,h 2⟩
      · exact ⟨_,rfl,h 2⟩
    | W =>
      obtain ⟨Lt,rfl⟩ := wordOddStartsW1 L hw
      exact ⟨_,rfl,h 1⟩

private theorem cWordOneOddCreates (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hw : WordOneMatch P L) (hr : MacroReach ⟨.mCL,(.O,0)::L,R⟩)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true) :
    ∃ t, MacroReach t ∧ HasZeroWordMatch P t.L := by
  let b : Config := ⟨.mBR,L,pushOR 1 R⟩
  have hb : MacroReach b := .next hr rfl
  obtain ⟨d,Rt,hbR⟩ := startsO_pushOne R
  change b.R = _ at hbR
  have hcan := (canonical b hb).2
  rw [hbR] at hcan
  obtain ⟨t,hs,hh⟩ := bWritesZeroIntoW1FromO L d Rt hw hcan
  have hstep : stepMacro b = some t := by
    change stepMacro ⟨.mBR,L,pushOR 1 R⟩ = some t
    change pushOR 1 R = _ at hbR
    rwa [hbR]
  exact ⟨t,.next hb hstep,hh⟩

/-- Exact for the broader occurrence anywhere on the left; that occurrence
is not itself equivalent to halting, which needs the correct E alignment. -/
theorem reachableZeroWordIffBirthFor
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    (∃ s, MacroReach s ∧ HasZeroWordMatch P s.L) ↔ (∃ s, MacroReach s ∧ EWordBirthFor P s) := by
  constructor
  · rintro ⟨s,hr,hw⟩
    exact reachableZeroWordHasEarlierBirthFor s hr canonical guarded hw
  · rintro ⟨s,hr,h⟩
    cases h with
    | two L R hw =>
      refine ⟨⟨.mAR,pushOL 1 (pushZ1L L),R⟩,.next hr rfl,?_⟩
      exact pushOHasZeroWordForward 1 _ (pushZOnWordOneCreates 0 L hw)
    | zeroOne L R hw =>
      exact cWordOneOddCreates L (pushOR 1 R) hw (.next hr rfl) canonical
    | oneZeroOne L R hw =>
      exact cWordOneOddCreates L (pushOR 1 (pushZ1R R)) hw (.next hr rfl) canonical

#print axioms reachableZeroWordIffBirthFor
end WordCount

abbrev WordOneOdd := WordOneMatch (fun n => n % 2 = 0)
abbrev HasZeroWord := HasZeroWordMatch (fun n => n % 2 = 0)
abbrev EWordBirth := EWordBirthFor (fun n => n % 2 = 0)

theorem reachableZeroWordIffBirth
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    (∃ s, MacroReach s ∧ HasZeroWord s.L) ↔ (∃ s, MacroReach s ∧ EWordBirth s) :=
  reachableZeroWordIffBirthFor canonical guarded



/-- X is exactly Z1 O1 in actual counts. -/
def XTop : List (TokL × Nat) → Prop
  | (.Z,0)::(.O,0)::_ => True
  | _ => False

def PairTop : List (TokL × Nat) → Prop
  | (.Z,z)::(.O,0)::L => 0 < z ∨ XTop L
  | _ => False

/-- A long Z/O1 adjacency, or two consecutive copies of X, anywhere. -/
def HasPairObstruction : List (TokL × Nat) → Prop
  | [] => False
  | a::L => PairTop (a::L) ∨ HasPairObstruction L

private theorem oHasPair (n : Nat) (L : List (TokL × Nat)) :
    HasPairObstruction ((.O,n)::L) ↔ HasPairObstruction L := by
  change (False ∨ HasPairObstruction L) ↔ HasPairObstruction L
  simp
private theorem wHasPair (n : Nat) (L : List (TokL × Nat)) :
    HasPairObstruction ((.W,n)::L) ↔ HasPairObstruction L := by
  change (False ∨ HasPairObstruction L) ↔ HasPairObstruction L
  simp

private theorem pairInTail (a : TokL × Nat) (L : List (TokL × Nat)) :
    HasPairObstruction L → HasPairObstruction (a::L) := Or.inr

private theorem pushOPair (n : Nat) (L : List (TokL × Nat)) :
    HasPairObstruction (pushOL n L) ↔ HasPairObstruction L := by
  cases n with
  | zero => rfl
  | succ n =>
    rcases L with _ | ⟨⟨t,k⟩,Lt⟩
    · simp [pushOL,HasPairObstruction,PairTop]
    · cases t <;> simp [pushOL,oHasPair]

private theorem pushWPair (n : Nat) (L : List (TokL × Nat)) :
    HasPairObstruction (pushWL n L) ↔ HasPairObstruction L := by
  cases n with
  | zero => rfl
  | succ n =>
    rcases L with _ | ⟨⟨t,k⟩,Lt⟩
    · simp [pushWL,HasPairObstruction,PairTop]
    · cases t <;> simp [pushWL,wHasPair]

def OneX (L : List (TokL × Nat)) : Prop := ∃ Lt, L = (.O,0)::Lt ∧ XTop Lt

private theorem pushZOverZPair (k n : Nat) (L : List (TokL × Nat)) :
    HasPairObstruction ((.Z,n+k+1)::L) →
      HasPairObstruction ((.Z,n)::L) ∨ XTop ((.Z,n)::L) := by
  intro h
  rcases h with hp | ht
  · rcases L with _ | ⟨⟨t,j⟩,Lt⟩
    · exact hp.elim
    · cases t with
      | Z => exact hp.elim
      | W => exact hp.elim
      | O =>
        cases j with
        | succ j => exact hp.elim
        | zero =>
          cases n with
          | zero => exact Or.inr trivial
          | succ n => exact Or.inl (Or.inl (Or.inl (by omega)))
  · exact Or.inl (Or.inr ht)

private theorem pushZOnePair (L : List (TokL × Nat)) :
    HasPairObstruction (pushZ1L L) → HasPairObstruction L ∨ XTop L ∨ OneX L := by
  rcases L with _ | ⟨⟨t,n⟩,Lt⟩
  · exact False.elim
  · cases t with
    | Z =>
      intro h
      exact (pushZOverZPair 0 n Lt h).imp_right Or.inl
    | W =>
      intro h
      exact Or.inl (Or.resolve_left h (by simp [PairTop]))
    | O =>
      rcases n with _ | _ | n
      · intro h
        rcases h with hp | ht
        · rcases hp with hz | hx
          · omega
          · exact Or.inr (Or.inr ⟨Lt,rfl,hx⟩)
        · exact Or.inl ht
      · intro h
        exact Or.inl (pairInTail _ _ ((pushWPair 1 Lt).mp h))
      · intro h
        exact Or.inl (by simpa only [pushZ1L,wHasPair,oHasPair] using h)

private theorem pushZPair (n : Nat) (L : List (TokL × Nat))
    (ht : HasPairObstruction (pushZL (n+1) L)) (h : n = 0 ∨ ¬ OTop L) :
    HasPairObstruction L ∨ XTop L ∨ OneX L := by
  cases n with
  | zero => exact pushZOnePair L ht
  | succ n =>
    rcases L with _ | ⟨⟨t,j⟩,Lt⟩
    · exact ht.elim
    · cases t with
      | O => exact ((h.resolve_left (by omega)) ⟨j,Lt,rfl⟩).elim
      | Z =>
        have he : j+1+n+1 = j+(n+1)+1 := by omega
        change HasPairObstruction ((.Z,j+1+n+1)::Lt) at ht
        rw [he] at ht
        exact (pushZOverZPair (n+1) j Lt ht).imp_right Or.inl
      | W =>
        change HasPairObstruction ((.Z,n+1)::(.W,j)::Lt) at ht
        exact Or.inl (ht.resolve_left (by simp [PairTop]))

private theorem shorterZPair (n : Nat) (L : List (TokL × Nat)) :
    HasPairObstruction (tailZL n L) → HasPairObstruction ((.Z,n)::L) := by
  intro h
  cases n with
  | zero => exact Or.inr h
  | succ n =>
    rcases h with hp | ht
    · rcases L with _ | ⟨⟨t,k⟩,Lt⟩
      · exact hp.elim
      · cases t with
        | W => exact hp.elim
        | Z => exact hp.elim
        | O =>
          cases k with
          | succ k => exact hp.elim
          | zero => exact Or.inl (Or.inl (by omega))
    · exact Or.inr ht

private theorem pushOShorterZPair (n : Nat) (L : List (TokL × Nat))
    (h : HasPairObstruction (pushOL 1 (tailZL n L))) :
    HasPairObstruction ((.Z,n+1)::L) := by
  have hh := shorterZPair n L ((pushOPair 1 _).mp h)
  rcases hh with hr | hr
  · rcases L with _ | ⟨⟨t,k⟩,Lt⟩
    · exact hr.elim
    · cases t with
      | Z => exact hr.elim
      | W => exact hr.elim
      | O =>
        cases k with
        | succ k => exact hr.elim
        | zero => exact Or.inl (Or.inl (by omega))
  · exact Or.inr hr

private theorem shorterWPair (n : Nat) (L : List (TokL × Nat)) :
    HasPairObstruction (tailWL n L) → HasPairObstruction ((.W,n)::L) := by
  cases n <;> simp [tailWL,wHasPair]

private theorem shorterOPair (n : Nat) (L : List (TokL × Nat)) :
    HasPairObstruction (tailOL n L) → HasPairObstruction ((.O,n+1)::L) := by
  cases n <;> simp [tailOL,oHasPair]

/-- Earlier witnesses for the long-Z/O or double-X branch. -/
inductive EPairBirth : Config → Prop
  | two (L R) : XTop L → EPairBirth ⟨.mEL,(.O,1)::L,R⟩
  | three (L R) : XTop L → EPairBirth ⟨.mEL,(.O,2)::L,R⟩

private theorem eTailPairBirth (n : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hv : validSideL ((.O,n+1)::L) = true)
    (ht : HasPairObstruction (pushOL 1 (pushZ1L (tailOL n L)))) :
    HasPairObstruction ((.O,n+1)::L) ∨ EPairBirth ⟨.mEL,(.O,n+1)::L,R⟩ := by
  rcases pushZOnePair _ ((pushOPair 1 _).mp ht) with hh | hh | hh
  · exact Or.inl (shorterOPair n L hh)
  · cases n with
    | zero => exact Or.inr (.two L R hh)
    | succ n => exact hh.elim
  · obtain ⟨Lt,he,hx⟩ := hh
    rcases n with _ | _ | n
    · change L = _ at he
      subst L
      simp [validSideL] at hv
    · change ((.O,0)::L : List (TokL × Nat)) = (.O,0)::Lt at he
      have hh := (List.cons.inj he).2
      subst Lt
      exact Or.inr (.three L R hx)
    · simp [tailOL] at he

private theorem aWordCannotMakePair (L : List (TokL × Nat)) (ho : OTop L)
    (ht : HasPairObstruction (pushZ1L (pushOL 1 L))) : HasPairObstruction L := by
  rcases pushZOnePair _ ht with h | h | h
  · exact (pushOPair 1 _).mp h
  · obtain ⟨n,Lt,he⟩ := pushOneOnO_count L ho
    rw [he] at h
    exact h.elim
  · obtain ⟨n,Lt,he⟩ := pushOneOnO_count L ho
    obtain ⟨S,hs,_⟩ := h
    rw [he] at hs
    simp at hs

theorem oneStepPairBirth (s t : Config)
    (hv : validSideL s.L = true)
    (ha : s.mode = .mAR → OTop s.L)
    (hc : s.mode = .mCL → ¬ ZeroLeft s.L ∧ ¬ ThreeOrMore s.L)
    (hb : ¬ BadBZeroWrite s)
    (hs : stepMacro s = some t) (ht : HasPairObstruction t.L) :
    HasPairObstruction s.L ∨ (s.mode = .mBR ∧ (XTop s.L ∨ OneX s.L)) ∨ EPairBirth s := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact ht
      | exact (pushOPair 1 _).mp ht
      | exact aWordCannotMakePair _ (ha rfl) ((pushWPair _ _).mp ht)
      | exact aWordCannotMakePair _ (ha rfl) ((pushWPair _ _).mp ((pushOPair 1 _).mp ht))
  | mBR =>
    have hb' (d : Nat) (Rt : List (TokR × Nat)) (he : R = (.O,d)::Rt) :
        d = 0 ∨ ¬ OTop L := by
      cases d with
      | zero => exact Or.inl rfl
      | succ d => exact Or.inr fun ho => hb ⟨rfl,ho,_,_,he⟩
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl ht
      | (have h := pushZPair _ _ ((pushOPair 1 _).mp ht) (hb' _ _ rfl)
         exact h.imp_right fun h => Or.inl ⟨rfl,h⟩)
      | (have h := pushZPair _ _ ((pushOPair 2 _).mp ht) (hb' _ _ rfl)
         exact h.imp_right fun h => Or.inl ⟨rfl,h⟩)
      | (simp [HasPairObstruction,PairTop] at ht; done)
  | mCL =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact ((hc rfl).1 ⟨_,_,rfl⟩).elim
      | exact ((hc rfl).2 ⟨_,_,rfl⟩).elim
      | exact pairInTail _ _ ht
      | exact shorterWPair _ _ ((pushOPair 3 _).mp ht)
      | (simp [HasPairObstruction,PairTop] at ht; done)
  | mEL =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl (pairInTail _ _ ht)
      | exact Or.inl (pairInTail _ _ (pairInTail _ _ ht))
      | exact Or.inl (pushOShorterZPair _ _ ht)
      | exact Or.inl (pairInTail _ _ (pushOShorterZPair _ _ ht))
      | exact (eTailPairBirth _ _ R hv ht).imp_right Or.inr
      | (simp [HasPairObstruction,PairTop] at ht; done)
  | mFL =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact pairInTail _ _ ht
      | exact pairInTail _ _ (shorterZPair _ _ ((pushOPair 1 _).mp ht))
      | exact pairInTail _ _ (shorterWPair _ _ ((pushOPair 3 _).mp ht))
      | (simp [HasPairObstruction,PairTop] at ht; done)

#print axioms oneStepPairBirth

private theorem xTopShape (L : List (TokL × Nat)) (hx : XTop L) :
    ∃ Lt, L = (.Z,0)::(.O,0)::Lt := by
  rcases L with _ | ⟨⟨t,n⟩,Lt⟩
  · exact hx.elim
  · cases t with
    | O => exact hx.elim
    | W => exact hx.elim
    | Z =>
      cases n with
      | succ n => exact hx.elim
      | zero =>
        rcases Lt with _ | ⟨⟨t,k⟩,Lt⟩
        · exact hx.elim
        · cases t with
          | Z => exact hx.elim
          | W => exact hx.elim
          | O => cases k with
            | zero => exact ⟨_,rfl⟩
            | succ n => exact hx.elim

private theorem pushOL1SingleExposes (L Lt : List (TokL × Nat))
    (h : pushOL 1 L = (.O,0)::Lt) : L = Lt := by
  rcases L with _ | ⟨⟨tag,n⟩,L⟩
  · exact (List.cons.inj h).2
  · cases tag with
    | Z => exact (List.cons.inj h).2
    | W => exact (List.cons.inj h).2
    | O => simp [pushOL] at h

private theorem cSingleXFromPair (s t : Config) (L : List (TokL × Nat))
    (hx : XTop L)
    (ha : s.mode = .mAR → OTop s.L)
    (hb : s.mode = .mBR → s.L = (.O,0)::L → StartsO s.R)
    (hc : s.mode = .mCL → ¬ ThreeOrMore s.L)
    (hs : stepMacro s = some t) (hm : t.mode = .mCL) (hl : t.L = (.O,0)::L) :
    HasPairObstruction s.L := by
  rcases s with ⟨m,S,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    dsimp only at hl
    obtain ⟨n,Lt,he⟩ := pushOneOnO_count _ (ha rfl)
    rw [he] at hl
    simp at hl
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (twoAfterZeroNotSingle _ _ _ hl).elim
      | (obtain ⟨n,Rt,he⟩ := hb rfl hl
         cases he)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals exact (hc rfl ⟨0,_,rfl⟩).elim
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (simp at hl; done)
      | (dsimp only at hl
         rw [hl]
         first
         | exact Or.inl (Or.inr hx)
         | exact Or.inr (Or.inl (Or.inr hx)))
  | mFL => macro_cases hs into t <;> contradiction

private theorem bXComesFromC (s t : Config)
    (ha : s.mode = .mAR → OTop s.L)
    (hs : stepMacro s = some t) (hm : t.mode = .mBR) (hx : XTop t.L) :
    s.mode = .mCL ∧ OneX s.L := by
  have hz : ZeroLeft t.L := by
    obtain ⟨L,hL⟩ := xTopShape _ hx
    exact ⟨0,(.O,0)::L,hL⟩
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (oNotZero _ (oPushPositive 0 _) hz).elim
      | exact (aWordLeftNonZ _ _ (ha rfl) hz).elim
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (obtain ⟨Lt,he⟩ := twoAfterZero _ _
         change ZeroLeft (pushOL 2 (pushZL (_+1) _)) at hz
         rw [he] at hz
         simp [ZeroLeft] at hz)
      | (simp [ZeroLeft] at hz)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    exact ⟨rfl,_,rfl,hx⟩
  | mEL => macro_cases hs into t <;> contradiction
  | mFL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (oNotZero _ (oPushPositive 0 _) hz).elim
      | exact (oNotZero _ (oPushPositive 2 _) hz).elim
      | (simp [ZeroLeft] at hz)

private theorem fTailZForcesPrePair (n : Nat) (L : List (TokL × Nat))
    (h : XTop (tailZL n L)) (hv : validSideL ((.Z,n)::L) = true) :
    HasPairObstruction ((.Z,n)::L) := by
  obtain ⟨Lt,he⟩ := xTopShape _ h
  rcases n with _ | _ | n
  · change L = _ at he
    subst L
    simp [validSideL] at hv
  · change ((.Z,0)::L : List (TokL × Nat)) = (.Z,0)::(.O,0)::Lt at he
    have hh := (List.cons.inj he).2
    subst L
    exact Or.inl (Or.inl (by decide))
  · simp [tailZL] at he

private theorem pushOL3NotSingle (L Lt : List (TokL × Nat)) :
    pushOL 3 L ≠ (.O,0)::Lt := by
  intro h
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · simp [pushOL] at h
  · cases t <;> simp [pushOL] at h

private theorem canonicalOZTail (d n : Nat) (L : List (TokL × Nat))
    (h : validSideL ((.O,d)::(.Z,n)::L) = true) :
    validSideL ((.Z,n)::L) = true := by
  simpa [validSideL] using h

private theorem bOneXComesFromPair (s t : Config)
    (ha : s.mode = .mAR → OTop s.L)
    (hv : validSideL s.L = true)
    (hs : stepMacro s = some t) (hm : t.mode = .mBR) (hx : OneX t.L) :
    HasPairObstruction s.L := by
  obtain ⟨Lt,hl,hx⟩ := hx
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (obtain ⟨n,Lt,he⟩ := pushOneOnO_count _ (ha rfl)
         dsimp only at hl
         rw [he] at hl
         simp at hl)
      | exact (aWordLeftNonO _ _ ⟨0,Lt,hl⟩).elim
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (twoAfterZeroNotSingle _ _ _ hl).elim
      | (simp at hl)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    dsimp only at hl
    rw [hl] at hv
    simp [validSideL] at hv
  | mEL => macro_cases hs into t <;> contradiction
  | mFL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (dsimp only at hl
         simp at hl
         subst Lt
         exact hx.elim)
      | exact (pushOL3NotSingle _ _ hl).elim
      | (dsimp only at hl
         have hh := pushOL1SingleExposes _ _ hl
         apply pairInTail
         apply fTailZForcesPrePair
         · rwa [hh]
         · exact canonicalOZTail _ _ _ hv)


private theorem noPairInvariant (s : Config) (hr : MacroReach s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (noBirth : ∀ u, MacroReach u → ¬ EPairBirth u) :
    ¬ HasPairObstruction s.L ∧
      (s.mode = .mCL → ¬ OneX s.L) ∧
      (s.mode = .mBR → ¬ (XTop s.L ∨ OneX s.L)) := by
  induction hr with
  | root =>
    refine ⟨?_,?_,?_⟩
    · simp [macroRoot,HasPairObstruction,PairTop]
    · intro h; cases h
    · rintro _ (h | ⟨L,he,hx⟩)
      · exact h.elim
      · simp [macroRoot] at he
        subst L
        exact hx.elim
  | @next p t hp hs ih =>
    refine ⟨?_,?_,?_⟩
    · intro h
      have hh := oneStepPairBirth p t (canonical _ hp).1 (aLeftFromRoot _ hp)
        (fun hm => ⟨cNoZeroLeftFromRoot _ hp canonical guarded hm,
          cNoLongLeftFromRoot _ hp canonical guarded hm⟩)
        (root_not_bad_b_zero_write _ hp canonical guarded) hs h
      rcases hh with h | ⟨hm,h⟩ | h
      · exact ih.1 h
      · exact ih.2.2 hm h
      · exact noBirth p hp h
    · rintro hm ⟨L,hl,hx⟩
      have hn : L ≠ [] := by intro he; subst L; exact hx.elim
      exact ih.1 (cSingleXFromPair _ _ L hx (aLeftFromRoot _ hp)
        (fun hm hl => bOneWithTailFromRoot _ L hp canonical hm hl hn)
        (cNoLongLeftFromRoot _ hp canonical guarded) hs hm hl)
    · rintro hm (hx | hx)
      · obtain ⟨hc,hy⟩ := bXComesFromC _ _ (aLeftFromRoot _ hp) hs hm hx
        exact ih.2.1 hc hy
      · exact ih.1 (bOneXComesFromPair _ _ (aLeftFromRoot _ hp) (canonical _ hp).1 hs hm hx)

theorem reachablePairIffBirth
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    (∃ s, MacroReach s ∧ HasPairObstruction s.L) ↔ (∃ s, MacroReach s ∧ EPairBirth s) := by
  constructor
  · rintro ⟨s,hr,h⟩
    apply Classical.byContradiction
    intro hn
    have hno : ∀ u, MacroReach u → ¬ EPairBirth u := fun u hu hx => hn ⟨u,hu,hx⟩
    exact (noPairInvariant s hr canonical guarded hno).1 h
  · rintro ⟨s,hr,h⟩
    cases h with
    | two L R hx =>
      obtain ⟨Lt,rfl⟩ := xTopShape L hx
      refine ⟨_,.next hr (show stepMacro _ = some ⟨.mAR,
        (.O,0)::(.Z,1)::(.O,0)::Lt,R⟩ from rfl),?_⟩
      exact Or.inr (Or.inl (Or.inl (by decide)))
    | three L R hx =>
      obtain ⟨Lt,rfl⟩ := xTopShape L hx
      refine ⟨_,.next hr (show stepMacro _ = some ⟨.mAR,
        (.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.O,0)::Lt,R⟩ from rfl),?_⟩
      exact Or.inr (Or.inl (Or.inr trivial))

/-- The five earlier targets jointly account for every possible halt. Their
reachability is equivalent to broad left factor occurrence, not to halting. -/
theorem haltImpliesReachableBirth
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (h : ∃ t, MacroReach t ∧ stepMacro t = none) :
    ∃ s, MacroReach s ∧ (EPairBirth s ∨ EWordBirth s) := by
  obtain ⟨s,hr,he⟩ := (haltIffReachableEOnly canonical guarded).mp h
  have hp (s : Config) (hr : MacroReach s) (h : HasPairObstruction s.L) :
      ∃ s, MacroReach s ∧ (EPairBirth s ∨ EWordBirth s) := by
    obtain ⟨u,hu,hh⟩ := (reachablePairIffBirth canonical guarded).mp ⟨s,hr,h⟩
    exact ⟨u,hu,Or.inl hh⟩
  have hw (s : Config) (hr : MacroReach s) (h : HasZeroWord s.L) :
      ∃ s, MacroReach s ∧ (EPairBirth s ∨ EWordBirth s) := by
    obtain ⟨u,hu,hh⟩ := (reachableZeroWordIffBirth canonical guarded).mp ⟨s,hr,h⟩
    exact ⟨u,hu,Or.inr hh⟩
  cases he with
  | longZero L R => exact hp _ hr (Or.inl (Or.inl (by decide)))
  | oneLongZero L R => exact hp _ hr (Or.inr (Or.inl (Or.inl (by decide))))
  | word n L R hn => exact hw _ hr (Or.inl hn)
  | oneWord n L R hn => exact hw _ hr (Or.inr (Or.inl hn))

#print axioms reachablePairIffBirth
#print axioms haltImpliesReachableBirth

def EBirthPayload (L : List (TokL × Nat)) : Prop :=
  EPairBirth ⟨.mEL,L,[]⟩ ∨ EWordBirth ⟨.mEL,L,[]⟩

private theorem eBirthPayloadRight (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    EBirthPayload L ↔ EPairBirth ⟨.mEL,L,R⟩ ∨ EWordBirth ⟨.mEL,L,R⟩ := by
  constructor
  · intro h
    rcases h with hp | hw
    · cases hp with
      | two L _ h => exact Or.inl (.two L R h)
      | three L _ h => exact Or.inl (.three L R h)
    · cases hw with
      | two L _ h => exact Or.inr (.two L R h)
      | zeroOne L _ h => exact Or.inr (.zeroOne L R h)
      | oneZeroOne L _ h => exact Or.inr (.oneZeroOne L R h)
  · rintro (hp | hw)
    · cases hp with
      | two L _ h => exact Or.inl (.two L [] h)
      | three L _ h => exact Or.inl (.three L [] h)
    · cases hw with
      | two L _ h => exact Or.inr (.two L [] h)
      | zeroOne L _ h => exact Or.inr (.zeroOne L [] h)
      | oneZeroOne L _ h => exact Or.inr (.oneZeroOne L [] h)

inductive EStripsToBirth : List (TokL × Nat) → Prop
  | now {L} : EBirthPayload L → EStripsToBirth L
  | stripW {L} (j : Nat) : EStripsToBirth L → EStripsToBirth ((.W,j)::L)
  | stripOneW {L} (j : Nat) : EStripsToBirth L → EStripsToBirth ((.O,0)::(.W,j)::L)

def CSweepBirth (s : Config) : Prop :=
  s.mode = .mCL ∧ ∃ L, s.L = (.O,1)::L ∧ EStripsToBirth L

private theorem eStripExposesBirth {L : List (TokL × Nat)} (h : EStripsToBirth L)
    (R : List (TokR × Nat)) (hr : MacroReach ⟨.mEL,L,R⟩) :
    ∃ t, MacroReach t ∧ (EPairBirth t ∨ EWordBirth t) := by
  induction h generalizing R with
  | now h => exact ⟨_,hr,(eBirthPayloadRight _ _).mp h⟩
  | stripW j _ ih =>
    exact ih (pushWR (j+1) R) (.next hr rfl)
  | stripOneW j _ ih =>
    exact ih (pushWR (j+1) (pushZ1R R)) (.next hr rfl)

private theorem eBirthHasEarlierCSweep (s : Config) (hr : MacroReach s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mEL) (hd : EStripsToBirth s.L) :
    ∃ u, MacroReach u ∧ CSweepBirth u := by
  induction hr with
  | root => cases hm
  | @next s t hp hs ih =>
    have hn := cNoLongLeftFromRoot s hp canonical guarded
    rcases s with ⟨m,L,R⟩
    cases m with
    | mAR => macro_cases hs into t <;> contradiction
    | mBR => macro_cases hs into t <;> contradiction
    | mCL =>
      macro_cases hs into t <;> try contradiction
      all_goals first
        | exact ⟨_,hp,rfl,_,rfl,hd⟩
        | exact (hn rfl ⟨0,_,rfl⟩).elim
    | mEL =>
      macro_cases hs into t <;> try contradiction
      all_goals first
        | exact ih rfl (.stripW _ hd)
        | exact ih rfl (.stripOneW _ hd)
    | mFL => macro_cases hs into t <;> contradiction

theorem reachableBirthIffCSweepBirth
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    (∃ s, MacroReach s ∧ (EPairBirth s ∨ EWordBirth s)) ↔
      (∃ s, MacroReach s ∧ CSweepBirth s) := by
  constructor
  · rintro ⟨⟨mode,L,R⟩,hr,h⟩
    have hm : mode = .mEL := by rcases h with h | h <;> cases h <;> rfl
    subst mode
    exact eBirthHasEarlierCSweep _ hr canonical guarded rfl (.now ((eBirthPayloadRight _ _).mpr h))
  · rintro ⟨⟨mode,L,R⟩,hr,hm,Lt,hl,hd⟩
    cases hm
    change L = _ at hl
    subst L
    exact eStripExposesBirth hd _ (.next hr rfl)

theorem haltImpliesReachableCSweepBirth
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (h : ∃ t, MacroReach t ∧ stepMacro t = none) :
    ∃ s, MacroReach s ∧ CSweepBirth s :=
  (reachableBirthIffCSweepBirth canonical guarded).mp (haltImpliesReachableBirth canonical guarded h)

#print axioms reachableBirthIffCSweepBirth
#print axioms haltImpliesReachableCSweepBirth

private theorem aPureRightOfLanguage (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : RightLanguage ⟨.mAR,L,R⟩) : pureR R = true := by
  cases h with | pure _ hp => exact hp

private theorem pureZTailNoO (n : Nat) (R : List (TokR × Nat))
    (h : pureR ((.Z,n)::R) = true) : ¬ StartsO R := by
  rintro ⟨k,Rt,rfl⟩
  simp [startsOR] at h

private theorem bZ2TailNoO (L : List (TokL × Nat)) (n : Nat) (R : List (TokR × Nat))
    (h : RightLanguage ⟨.mBR,L,(.O,n)::(.Z,1)::R⟩) : ¬ StartsO R := by
  cases h with
  | pure _ hp => exact pureZTailNoO 1 _ (pureRTail _ _ hp)

private theorem pushOL1TwoExposes (L Lt : List (TokL × Nat))
    (h : pushOL 1 L = (.O,1)::Lt) : L = (.O,0)::Lt := by
  rcases L with _ | ⟨⟨t,n⟩,L⟩
  · simp [pushOL] at h
  · cases t with
    | W => simp [pushOL] at h
    | Z => simp [pushOL] at h
    | O =>
      have hh := List.cons.inj h
      have hk := (Prod.mk.inj hh.1).2
      have hn : n = 0 := by omega
      subst n
      rw [hh.2]

private theorem pushOL3NotTwo (L Lt : List (TokL × Nat)) :
    pushOL 3 L ≠ (.O,1)::Lt := by
  intro h
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · simp [pushOL] at h
  · cases t <;> simp [pushOL] at h

private theorem fTwoAboveXNeedsPair (n : Nat) (L Lt : List (TokL × Nat))
    (hx : XTop Lt) (he : pushOL 1 (tailZL n L) = (.O,1)::Lt) :
    HasPairObstruction ((.Z,n)::L) := by
  have hh := pushOL1TwoExposes _ _ he
  cases n with
  | zero =>
    change L = _ at hh
    subst L
    exact Or.inl (Or.inr hx)
  | succ n => simp [tailZL] at hh

/-- The authentic head O2 X on B cannot be buried by a B O-right write
while the preceding pair obstruction is absent and the right language holds. -/
theorem bTwoXNeedsNonORight (s t : Config) (Lt : List (TokL × Nat))
    (hc : validSideL s.L = true) (hr : RightLanguage s) (hn : ¬ HasPairObstruction s.L)
    (hs : stepMacro s = some t) (hm : t.mode = .mBR)
    (hl : t.L = (.O,1)::Lt) (hx : XTop Lt) : ¬ StartsO t.R := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (simp [StartsO]; done)
      | exact pureZTailNoO 0 _ (aPureRightOfLanguage _ _ hr)
      | exact (aWordLeftNonO _ _ ⟨1,Lt,hl⟩).elim
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact bZ2TailNoO _ _ _ hr
      | (simp at hl)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    dsimp only at hl
    rw [hl] at hc
    simp [validSideL] at hc
  | mEL => macro_cases hs into t <;> contradiction
  | mFL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (pushOL3NotTwo _ _ hl).elim
      | exact (hn (pairInTail _ _ (fTwoAboveXNeedsPair _ _ _ hx hl))).elim
      | (simp at hl)

#print axioms bTwoXNeedsNonORight
theorem bRootTwoXNonO (s : Config) (Lt : List (TokL × Nat)) (hr : MacroReach s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (right : ∀ u, MacroReach u → RightLanguage u)
    (noPair : ∀ u, MacroReach u → ¬ HasPairObstruction u.L)
    (hm : s.mode = .mBR) (hl : s.L = (.O,1)::Lt) (hx : XTop Lt) :
    ¬ StartsO s.R := by
  cases hr with
  | root => simp [macroRoot] at hl
  | next hp hs =>
    exact bTwoXNeedsNonORight _ _ Lt (canonical _ hp).1 (right _ hp) (noPair _ hp)
      hs hm hl hx

#print axioms bRootTwoXNonO

/-- The only sources of an A run other than O1 or O3. The word case
now allows any positive O count; even count does not itself imply halting. -/
inductive AShortObstruction : Config → Prop
  | pairZ (L R) : AShortObstruction ⟨.mEL,(.Z,1)::(.O,0)::L,R⟩
  | pairO (L R) : AShortObstruction ⟨.mEL,(.O,0)::(.Z,1)::(.O,0)::L,R⟩
  | wordZ (n : Nat) (L R) : AShortObstruction ⟨.mEL,(.Z,0)::(.W,0)::(.O,n)::L,R⟩
  | wordO (n : Nat) (L R) : AShortObstruction ⟨.mEL,(.O,0)::(.Z,0)::(.W,0)::(.O,n)::L,R⟩

private def CWordOneO (s : Config) : Prop :=
  s.mode = .mCL ∧ ∃ n L, s.L = (.W,0)::(.O,n)::L

private theorem cWordOneHasEarlierAObstacle (s t : Config) (n : Nat) (Lt : List (TokL × Nat))
    (hf : s.mode = .mCL → ¬ ThreeOrMore s.L)
    (hb : s.mode = .mBR → WordLeft s.L → StartsO s.R)
    (hs : stepMacro s = some t) (hm : t.mode = .mCL)
    (hl : t.L = (.W,0)::(.O,n)::Lt) : AShortObstruction s := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    exact (oNotWord _ (oPushPositive 0 _) ⟨0,_,hl⟩).elim
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (change pushOL 2 (pushZL (_+1) _) = _ at hl
         obtain ⟨Lt',he⟩ := twoAfterZero _ _
         rw [he] at hl
         simp at hl)
      | (obtain ⟨k,Rt,he⟩ := hb rfl ⟨0,_,hl⟩
         cases he)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals exact (hf rfl ⟨0,_,rfl⟩).elim
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (simp at hl; done)
      | (dsimp only at hl
         rw [hl]
         first | exact .wordZ n Lt R | exact .wordO n Lt R)
  | mFL => macro_cases hs into t <;> contradiction

private theorem aShortFromCount (s : Config) (n : Nat) (L : List (TokL × Nat))
    (hl : s.L = (.O,n)::L) (hn : n = 0 ∨ n = 2) : ShortLeftHead s := ⟨n,L,hl,hn⟩

private theorem cWordToAShortOrWide (n : Nat) (L : List (TokL × Nat)) :
    (∃ Lt, pushOL 3 (tailWL n L) = (.O,2)::Lt) ∨ ∃ j Lt, n=0 ∧ L=(.O,j)::Lt := by
  cases n with
  | succ n => exact Or.inl ⟨_,rfl⟩
  | zero =>
    rcases L with _ | ⟨⟨t,j⟩,Lt⟩
    · exact Or.inl ⟨_,rfl⟩
    · cases t with
      | O => exact Or.inr ⟨j,Lt,rfl,rfl⟩
      | Z => exact Or.inl ⟨_,rfl⟩
      | W => exact Or.inl ⟨_,rfl⟩

private theorem eTailZToAShortOrPair (n : Nat) (L : List (TokL × Nat))
    (hv : validSideL ((.Z,n+1)::L) = true) :
    (∃ Lt, pushOL 1 (tailZL n L) = (.O,0)::Lt) ∨ (∃ Lt, n=0 ∧ L=(.O,0)::Lt) := by
  cases n with
  | succ n => exact Or.inl ⟨_,rfl⟩
  | zero =>
    rcases L with _ | ⟨⟨t,j⟩,Lt⟩
    · exact Or.inl ⟨_,rfl⟩
    · cases t with
      | Z => exact Or.inl ⟨_,rfl⟩
      | W => exact Or.inl ⟨_,rfl⟩
      | O =>
        cases j with
        | zero => exact Or.inr ⟨Lt,rfl,rfl⟩
        | succ j => simp [validSideL] at hv

private theorem validAfterOZ (j n : Nat) (L : List (TokL × Nat))
    (hv : validSideL ((.O,j)::(.Z,n)::L) = true) : validSideL ((.Z,n)::L) = true := by
  simpa [validSideL] using hv

private theorem notShortAFromPred (s t : Config)
    (hv : validSideL s.L = true)
    (hc : s.mode = .mCL → ¬ ZeroLeft s.L ∧ ¬ ThreeOrMore s.L)
    (hs : stepMacro s = some t) (hm : t.mode = .mAR)
    (hn : ¬ShortLeftHead t) :
    CWordOneO s ∨ AShortObstruction s := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    obtain ⟨Lt,he⟩ := aToAOne L R t hm hs
    exact (hn (aShortFromCount _ 0 Lt he (Or.inl rfl))).elim
  | mBR =>
    obtain ⟨Lt,he⟩ := bToAOne L R t hm hs
    exact (hn (aShortFromCount _ 0 Lt he (Or.inl rfl))).elim
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact ((hc rfl).1 ⟨_,_,rfl⟩).elim
      | exact ((hc rfl).2 ⟨_,_,rfl⟩).elim
      | exact (hn (aShortFromCount _ 0 [] rfl (Or.inl rfl))).elim
      | (exfalso
         apply hn
         change ShortLeftHead ⟨.mAR,pushOL 1 (pushZ1L _),_⟩
         obtain ⟨Lt,he⟩ := pushOneAfterZeroL 0 _
         exact aShortFromCount _ 0 Lt he (Or.inl rfl))
      | (rename_i _ k Lt
         rcases cWordToAShortOrWide k Lt with ⟨L',he⟩ | ⟨j,L',rfl,rfl⟩
         · exact (hn (aShortFromCount _ 2 L' he (Or.inr rfl))).elim
         · exact Or.inl ⟨rfl,j,L',rfl⟩)
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (exfalso
         apply hn
         change ShortLeftHead ⟨.mAR,pushOL 1 (pushZ1L _),_⟩
         obtain ⟨Lt,he⟩ := pushOneAfterZeroL 0 _
         exact aShortFromCount _ 0 Lt he (Or.inl rfl))
      | (rename_i _ k Lt
         rcases eTailZToAShortOrPair k Lt hv with ⟨L',he⟩ | ⟨L',rfl,rfl⟩
         · exact (hn (aShortFromCount _ 0 L' he (Or.inl rfl))).elim
         · exact Or.inr (.pairZ L' R))
      | (rename_i _ _ k Lt
         rcases eTailZToAShortOrPair k Lt (validAfterOZ _ _ _ hv) with ⟨L',he⟩ | ⟨L',rfl,rfl⟩
         · exact (hn (aShortFromCount _ 0 L' he (Or.inl rfl))).elim
         · exact Or.inr (.pairO L' R))
  | mFL => macro_cases hs into t <;> contradiction

theorem aShortObstructionIff
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    (∃ s, MacroReach s ∧ s.mode = .mAR ∧ ¬ ShortLeftHead s) ↔
      (∃ t, MacroReach t ∧ AShortObstruction t) := by
  constructor
  · rintro ⟨s,hr,hm,hn⟩
    cases hr with
    | root => cases hm
    | @next p t hp hs =>
      rcases notShortAFromPred p _ (canonical _ hp).1
        (fun hm => ⟨cNoZeroLeftFromRoot _ hp canonical guarded hm,
          cNoLongLeftFromRoot _ hp canonical guarded hm⟩) hs hm hn with h | h
      · obtain ⟨hmode,k,L,he⟩ := h
        cases hp with
        | root => cases hmode
        | @next u _ hu hp =>
          exact ⟨_,hu,cWordOneHasEarlierAObstacle _ _ k L
            (cNoLongLeftFromRoot _ hu canonical guarded) (bWordLeftFromRoot _ hu)
            hp hmode he⟩
      · exact ⟨_,hp,h⟩
  · rintro ⟨s,hr,hh⟩
    have nonshort (n : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
        (h : n ≠ 0 ∧ n ≠ 2) : ¬ ShortLeftHead ⟨.mAR,(.O,n)::L,R⟩ := by
      rintro ⟨d,Lt,he,hd⟩
      have hh := (Prod.mk.inj (List.cons.inj he).1).2
      rcases hd with rfl | rfl
      · exact h.1 hh
      · exact h.2 hh
    cases hh with
    | pairZ L R =>
      exact ⟨⟨.mAR,(.O,1)::L,pushOR 1 R⟩,.next hr rfl,rfl,nonshort 1 L _ (by decide)⟩
    | pairO L R =>
      exact ⟨⟨.mAR,(.O,1)::L,pushOR 1 (pushZ1R R)⟩,.next hr rfl,rfl,
        nonshort 1 L _ (by decide)⟩
    | wordZ n L R =>
      exact ⟨⟨.mAR,(.O,n+3)::L,pushOR 1 R⟩,.next (.next hr rfl) rfl,rfl,
        nonshort (n+3) L _ (by omega)⟩
    | wordO n L R =>
      exact ⟨⟨.mAR,(.O,n+3)::L,pushOR 1 (pushZ1R R)⟩,.next (.next hr rfl) rfl,rfl,
        nonshort (n+3) L _ (by omega)⟩

#print axioms aShortObstructionIff

private theorem fShortFromPred (s t : Config)
    (hasA : s.mode = .mAR → ShortLeftHead s)
    (hasF : s.mode = .mFL → ShortLeftHead s)
    (hs : stepMacro s = some t) (hm : t.mode = .mFL) :
    ShortLeftHead t := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    exact hasA rfl
  | mBR =>
    macro_cases hs into t <;> try contradiction
    change ShortLeftHead ⟨.mFL,pushOL 1 (pushZL (_+1) _),_⟩
    obtain ⟨Lt,he⟩ := pushOneAfterZeroL _ _
    exact aShortFromCount _ 0 Lt he (Or.inl rfl)
  | mCL => macro_cases hs into t <;> contradiction
  | mEL => macro_cases hs into t <;> contradiction
  | mFL =>
    obtain ⟨k,Lt,he,hk⟩ := hasF rfl
    change L = _ at he
    subst L
    rcases hk with rfl | rfl <;> macro_cases hs into t <;> contradiction

theorem shortAFOfNoAShortObstruction
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : ∀ u, MacroReach u → ¬ AShortObstruction u)
    (s : Config) (hr : MacroReach s) :
    (s.mode = .mAR ∨ s.mode = .mFL) → ShortLeftHead s := by
  have ha (u : Config) (hu : MacroReach u) (hm : u.mode = .mAR) :
      ShortLeftHead u := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨w,hw,hh⟩ := (aShortObstructionIff canonical guarded).mp ⟨u,hu,hm,hn⟩
    exact ho w hw hh
  intro m
  rcases m with hm | hm
  · exact ha s hr hm
  · induction hr with
    | root => cases hm
    | next hp hs ih => exact fShortFromPred _ _ (ha _ hp) ih hs hm

theorem rightLanguageOfNoAShortObstruction
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : ∀ u, MacroReach u → ¬ AShortObstruction u)
    (s : Config) (hr : MacroReach s) : RightLanguage s := by
  induction hr with
  | root => exact .pure _ rfl
  | next hp hs ih =>
    exact rightLanguageStep _ _ ih ⟨(canonical _ hp).2,guarded _ hp,
      shortAFOfNoAShortObstruction canonical guarded ho _ hp,
      eRightFromRoot _ hp guarded⟩ hs

private theorem aObstacleChangeRight (L : List (TokL × Nat)) (R R' : List (TokR × Nat)) :
    AShortObstruction ⟨.mEL,L,R⟩ → AShortObstruction ⟨.mEL,L,R'⟩ := by
  intro h
  cases h with
  | pairZ L R => exact .pairZ L R'
  | pairO L R => exact .pairO L R'
  | wordZ n L R => exact .wordZ n L R'
  | wordO n L R => exact .wordO n L R'

/-- The neutral (parity-free) version of the exact terminal sweep. -/
inductive EStripsToAShortObstruction : List (TokL × Nat) → Prop
  | now {L} : AShortObstruction ⟨.mEL,L,[]⟩ → EStripsToAShortObstruction L
  | stripW {L} (j : Nat) : EStripsToAShortObstruction L → EStripsToAShortObstruction ((.W,j)::L)
  | stripOneW {L} (j : Nat) : EStripsToAShortObstruction L → EStripsToAShortObstruction ((.O,0)::(.W,j)::L)

def CSweepShortObstruction (s : Config) : Prop :=
  s.mode = .mCL ∧ ∃ L, s.L = (.O,1)::L ∧ EStripsToAShortObstruction L

private theorem eStripExposesShortObstacle {L : List (TokL × Nat)} (h : EStripsToAShortObstruction L)
    (R : List (TokR × Nat)) (hr : MacroReach ⟨.mEL,L,R⟩) :
    ∃ t, MacroReach t ∧ AShortObstruction t := by
  induction h generalizing R with
  | now h => exact ⟨_,hr,aObstacleChangeRight _ _ _ h⟩
  | stripW j _ ih =>
    exact ih (pushWR (j+1) R) (.next hr rfl)
  | stripOneW j _ ih =>
    exact ih (pushWR (j+1) (pushZ1R R)) (.next hr rfl)

private theorem eShortObstacleHasEarlierCSweep (s : Config) (hr : MacroReach s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mEL) (hd : EStripsToAShortObstruction s.L) :
    ∃ u, MacroReach u ∧ CSweepShortObstruction u := by
  induction hr with
  | root => cases hm
  | @next s t hp hs ih =>
    have hn := cNoLongLeftFromRoot s hp canonical guarded
    rcases s with ⟨m,L,R⟩
    cases m with
    | mAR => macro_cases hs into t <;> contradiction
    | mBR => macro_cases hs into t <;> contradiction
    | mCL =>
      macro_cases hs into t <;> try contradiction
      all_goals first
        | exact ⟨_,hp,rfl,_,rfl,hd⟩
        | exact (hn rfl ⟨0,_,rfl⟩).elim
    | mEL =>
      macro_cases hs into t <;> try contradiction
      all_goals first
        | exact ih rfl (.stripW _ hd)
        | exact ih rfl (.stripOneW _ hd)
    | mFL => macro_cases hs into t <;> contradiction

theorem reachableShortObstacleIffCSweep
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    (∃ s, MacroReach s ∧ AShortObstruction s) ↔
      (∃ s, MacroReach s ∧ CSweepShortObstruction s) := by
  constructor
  · rintro ⟨⟨mode,L,R⟩,hr,h⟩
    have hm : mode = .mEL := by cases h <;> rfl
    subst mode
    exact eShortObstacleHasEarlierCSweep _ hr canonical guarded rfl (.now (aObstacleChangeRight _ _ _ h))
  · rintro ⟨⟨mode,L,R⟩,hr,hm,Lt,hl,hd⟩
    cases hm
    change L = _ at hl
    subst L
    exact eStripExposesShortObstacle hd _ (.next hr rfl)

theorem shortAFIffNoCSweepObstruction
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    (∀ s, MacroReach s → (s.mode = .mAR ∨ s.mode = .mFL) → ShortLeftHead s) ↔
      ¬ ∃ s, MacroReach s ∧ CSweepShortObstruction s := by
  constructor
  · intro hs h
    obtain ⟨u,hu,hm,hn⟩ := (aShortObstructionIff canonical guarded).mpr
      ((reachableShortObstacleIffCSweep canonical guarded).mpr h)
    exact hn (hs _ hu (Or.inl hm))
  · intro h
    apply shortAFOfNoAShortObstruction canonical guarded
    intro s hs ho
    exact h ((reachableShortObstacleIffCSweep canonical guarded).mp ⟨s,hs,ho⟩)

theorem rightLanguageOfNoCSweepObstruction
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (h : ¬ ∃ s, MacroReach s ∧ CSweepShortObstruction s)
    (s : Config) (hr : MacroReach s) : RightLanguage s := by
  apply rightLanguageOfNoAShortObstruction canonical guarded _ s hr
  intro t ht ho
  exact h ((reachableShortObstacleIffCSweep canonical guarded).mp ⟨t,ht,ho⟩)

#print axioms shortAFIffNoCSweepObstruction
#print axioms rightLanguageOfNoCSweepObstruction

/-- The guarded macro path indexed by its exact number of transitions. -/
inductive MacroAt : Nat → Config → Prop
  | root : MacroAt 0 macroRoot
  | next {n : Nat} {s t : Config} : MacroAt n s → stepMacro s = some t → MacroAt (n+1) t

theorem macroAtReach {n : Nat} {s : Config} (h : MacroAt n s) : MacroReach s := by
  induction h with
  | root => exact .root
  | next _ hs ih => exact .next ih hs

theorem macroReachAt {s : Config} (h : MacroReach s) : ∃ n, MacroAt n s := by
  induction h with
  | root => exact ⟨0,.root⟩
  | next _ hs ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1,.next h hs⟩

theorem macroAtUnique {n : Nat} {s t : Config} (h : MacroAt n s) (h' : MacroAt n t) : s=t := by
  induction h generalizing t with
  | root => cases h'; rfl
  | next hp hs ih =>
    cases h' with
    | next h'p h's =>
      have he := ih h'p
      simp_all

theorem nonshortAHasStrictlyEarlierObstruction {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mAR) (hn : ¬ ShortLeftHead s) :
    ∃ i < n, ∃ t, MacroAt i t ∧ AShortObstruction t := by
  cases h with
  | root => cases hm
  | @next k p t hp hs =>
    have hr := macroAtReach hp
    rcases notShortAFromPred p _ (canonical _ hr).1
      (fun hm => ⟨cNoZeroLeftFromRoot _ hr canonical guarded hm,
        cNoLongLeftFromRoot _ hr canonical guarded hm⟩) hs hm hn with h | h
    · obtain ⟨hmode,k',L,he⟩ := h
      cases hp with
      | root => cases hmode
      | @next j u _ hu hp =>
        have hru := macroAtReach hu
        exact ⟨j,by omega,_,hu,cWordOneHasEarlierAObstacle _ _ k' L
            (cNoLongLeftFromRoot _ hru canonical guarded) (bWordLeftFromRoot _ hru)
            hp hmode he⟩
    · exact ⟨k,by omega,_,hp,h⟩

def NoAShortObstructionBefore (n : Nat) : Prop :=
  ∀ i < n, ∀ s, MacroAt i s → ¬ AShortObstruction s

theorem shortAFBeforeObstruction {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode = .mAR ∨ s.mode = .mFL) : ShortLeftHead s := by
  have ha (m : Nat) (u : Config) (hu : MacroAt m u) (hm : u.mode = .mAR)
      (hcut : NoAShortObstructionBefore m) : ShortLeftHead u := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,hi,t,ht,hb⟩ := nonshortAHasStrictlyEarlierObstruction hu canonical guarded hm hn
    exact hcut i hi t ht hb
  induction h with
  | root => rcases hm with hm | hm <;> cases hm
  | @next k p t hp hs ih =>
    have hc : NoAShortObstructionBefore k := fun i hi w hw => ho i (by omega) w hw
    rcases hm with hm | hm
    · exact ha _ _ (.next hp hs) hm ho
    · exact fShortFromPred _ _ (fun h => ha k p hp h hc) (fun h => ih hc (Or.inr h)) hs hm

/-- At the first possible wide sweep endpoint (or any earlier index), the
existing joint DFA remains valid. No blanket all-time safety assumption. -/
theorem rightLanguageBeforeObstruction {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n) : RightLanguage s := by
  induction h with
  | root => exact .pure _ rfl
  | @next k p t hp hs ih =>
    have hc : NoAShortObstructionBefore k := fun i hi w hw => ho i (by omega) w hw
    have hr := macroAtReach hp
    exact rightLanguageStep _ _ (ih hc) ⟨(canonical _ hr).2,guarded _ hr,
      shortAFBeforeObstruction hp canonical guarded hc,
      eRightFromRoot _ hr guarded⟩ hs

/-- For the first wide-word or long-zero attempt, permitting no pair
obstruction on earlier indices suffices to rule out the O2 X / O-right
combination. This is a joint statement about both tapes. -/
theorem bTwoXNonOBeforeObstruction {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hpair : ∀ i < n, ∀ u, MacroAt i u → ¬ HasPairObstruction u.L)
    (hm : s.mode = .mBR) (Lt : List (TokL × Nat)) (hl : s.L = (.O,1)::Lt)
    (hx : XTop Lt) : ¬ StartsO s.R := by
  cases h with
  | root => simp [macroRoot] at hl
  | @next k p _ hp hs =>
    have hc : NoAShortObstructionBefore k := fun i hi w hw => ho i (by omega) w hw
    exact bTwoXNeedsNonORight _ _ Lt (canonical _ (macroAtReach hp)).1
      (rightLanguageBeforeObstruction hp canonical guarded hc)
      (hpair k (by omega) p hp) hs hm hl hx

#print axioms macroAtUnique
#print axioms rightLanguageBeforeObstruction
#print axioms bTwoXNonOBeforeObstruction

abbrev HasWideZeroWord := HasZeroWordMatch (fun _ => True)
abbrev EWideWordBirth := EWordBirthFor (fun _ => True)

theorem aShortObstructionImpliesWideBirth
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (h : ∃ s, MacroReach s ∧ AShortObstruction s) :
    ∃ t, MacroReach t ∧ (EPairBirth t ∨ EWideWordBirth t) := by
  obtain ⟨s,hr,he⟩ := h
  have hp (s : Config) (hr : MacroReach s) (h : HasPairObstruction s.L) :
      ∃ s, MacroReach s ∧ (EPairBirth s ∨ EWideWordBirth s) := by
    obtain ⟨u,hu,hh⟩ := (reachablePairIffBirth canonical guarded).mp ⟨s,hr,h⟩
    exact ⟨u,hu,Or.inl hh⟩
  have hw (s : Config) (hr : MacroReach s) (h : HasWideZeroWord s.L) :
      ∃ s, MacroReach s ∧ (EPairBirth s ∨ EWideWordBirth s) := by
    obtain ⟨u,hu,hh⟩ := (reachableZeroWordIffBirthFor (P:=fun _ => True) canonical guarded).mp
      ⟨s,hr,h⟩
    exact ⟨u,hu,Or.inr hh⟩
  cases he with
  | pairZ L R => exact hp _ hr (Or.inl (Or.inl (by decide)))
  | pairO L R => exact hp _ hr (Or.inr (Or.inl (Or.inl (by decide))))
  | wordZ n L R => exact hw _ hr (Or.inl trivial)
  | wordO n L R => exact hw _ hr (Or.inr (Or.inl trivial))

/-- Absence of the expanded five birth templates establishes nonhalting
and discharges the original right-language premise. The actual avoidance
problem is not discharged here. -/
theorem nonhaltAndRightLanguageOfNoWideBirth
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (h : ¬ ∃ s, MacroReach s ∧ (EPairBirth s ∨ EWideWordBirth s)) :
    (¬ ∃ t, MacroReach t ∧ stepMacro t = none) ∧ (∀ s, MacroReach s → RightLanguage s) := by
  have noShort : ∀ s, MacroReach s → ¬ AShortObstruction s := fun s hs ho =>
    h (aShortObstructionImpliesWideBirth canonical guarded ⟨s,hs,ho⟩)
  constructor
  · intro hn
    obtain ⟨s,hr,he⟩ := (haltIffReachableEOnly canonical guarded).mp hn
    apply noShort s hr
    cases he with
    | longZero L R => exact .pairZ L R
    | oneLongZero L R => exact .pairO L R
    | word n L R _ => exact .wordZ n L R
    | oneWord n L R _ => exact .wordO n L R
  · exact rightLanguageOfNoAShortObstruction canonical guarded noShort

#print axioms aShortObstructionImpliesWideBirth
#print axioms nonhaltAndRightLanguageOfNoWideBirth

abbrev WordOneAny := WordOneMatch (fun _ => True)

private theorem fTailCannotExposeOneWord (n : Nat) (L Lt : List (TokL × Nat))
    (hw : WordOneAny Lt) (he : pushOL 1 (tailZL n L) = (.O,0)::Lt) :
    HasWideZeroWord ((.Z,n)::L) := by
  have hh := pushOL1SingleExposes _ _ he
  cases n with
  | zero =>
    change L = _ at hh
    subst L
    exact Or.inl hw
  | succ n =>
    rw [← hh] at hw
    exact hw.elim

theorem bSingleWordRequiresWide (s t : Config) (Lt : List (TokL × Nat))
    (ha : s.mode = .mAR → OTop s.L) (hv : validSideL s.L = true)
    (hs : stepMacro s = some t) (hm : t.mode = .mBR)
    (hl : t.L = (.O,0)::Lt) (hw : WordOneAny Lt) :
    HasWideZeroWord s.L := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (obtain ⟨n,Lt,he⟩ := pushOneOnO_count _ (ha rfl)
         dsimp only at hl
         rw [he] at hl
         simp at hl)
      | exact (aWordLeftNonO _ _ ⟨0,Lt,hl⟩).elim
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (twoAfterZeroNotSingle _ _ _ hl).elim
      | (simp at hl)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    dsimp only at hl
    rw [hl] at hv
    simp [validSideL] at hv
  | mEL => macro_cases hs into t <;> contradiction
  | mFL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (dsimp only at hl
         simp at hl
         subst Lt
         exact hw.elim)
      | exact (pushOL3NotSingle _ _ hl).elim
      | exact wordInTail _ _ (fTailCannotExposeOneWord _ _ Lt hw hl)

theorem noBOneWordBeforeWide {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (hword : ∀ i < n, ∀ u, MacroAt i u → ¬ HasWideZeroWord u.L)
    (hm : s.mode = .mBR) (Lt : List (TokL × Nat))
    (hl : s.L = (.O,0)::Lt) (hw : WordOneAny Lt) : False := by
  cases h with
  | root =>
    simp [macroRoot] at hl
    subst Lt
    exact hw.elim
  | @next k p _ hp hs =>
    have hr := macroAtReach hp
    exact hword k (by omega) p hp
      (bSingleWordRequiresWide _ _ Lt (aLeftFromRoot _ hr) (canonical _ hr).1 hs hm hl hw)

private theorem pushZOneXInverse (L Lt : List (TokL × Nat))
    (h : pushZ1L L = (.Z,0)::(.O,0)::Lt) : L = (.O,0)::Lt := by
  rcases L with _ | ⟨⟨t,n⟩,L⟩
  · simp [pushZ1L] at h
  · cases t with
    | Z => simp [pushZ1L] at h
    | W => simp [pushZ1L] at h
    | O =>
      rcases n with _ | _ | n
      · exact (List.cons.inj h).2
      · obtain ⟨k,La,he⟩ := wLeftPositive 0 L
        change pushWL 1 L = _ at h
        rw [he] at h
        simp at h
      · simp [pushZ1L] at h

private theorem pushZManyNotX (n : Nat) (L Lt : List (TokL × Nat))
    (hL : ¬ OTop L) : pushZL (n+2) L ≠ (.Z,0)::(.O,0)::Lt := by
  intro h
  rcases L with _ | ⟨⟨t,j⟩,L⟩
  · simp [pushZL,pushZ1L] at h
  · cases t with
    | O => exact hL ⟨j,L,rfl⟩
    | Z => simp [pushZL,pushZ1L] at h
    | W => simp [pushZL,pushZ1L] at h

private theorem pushZLXInverse (n : Nat) (L Lt : List (TokL × Nat))
    (hb : n=0 ∨ ¬ OTop L) (h : pushZL (n+1) L = (.Z,0)::(.O,0)::Lt) :
    L = (.O,0)::Lt := by
  cases n with
  | zero => exact pushZOneXInverse _ _ h
  | succ n => exact (pushZManyNotX _ _ _ (hb.resolve_left (by omega)) h).elim

private theorem longZCannotRevealX (n : Nat) (L Lt : List (TokL × Nat))
    (hv : validSideL ((.Z,n+1)::L) = true)
    (hp : ¬ HasPairObstruction ((.Z,n+1)::L))
    (hh : pushOL 1 (tailZL n L) = (.O,0)::(.Z,0)::(.O,0)::Lt) : False := by
  have he := pushOL1SingleExposes _ _ hh
  rcases n with _ | _ | n
  · change L = _ at he
    subst L
    simp [validSideL] at hv
  · change ((.Z,0)::L : List (TokL × Nat)) = (.Z,0)::(.O,0)::Lt at he
    have hh := (List.cons.inj he).2
    subst L
    exact hp (Or.inl (Or.inl (by decide)))
  · simp [tailZL] at he

private theorem aWordLoopNotX (k : Nat) (L Lt : List (TokL × Nat)) :
    pushOL 1 (pushWL (2*k+1) L) ≠ (.O,0)::(.Z,0)::(.O,0)::Lt := by
  intro h
  obtain ⟨j,S,he⟩ := wLeftPositive (2*k) L
  rw [he] at h
  simp [pushOL] at h

private theorem aOneXWordPred (s t : Config) (Lt : List (TokL × Nat))
    (hc : s.mode = .mCL → ¬ ZeroLeft s.L ∧ ¬ ThreeOrMore s.L)
    (hv : validSideL s.L = true) (hp : ¬ HasPairObstruction s.L)
    (hb : ¬ BadBZeroWrite s)
    (hword : s.mode = .mBR → s.L ≠ (.O,0)::Lt)
    (hs : stepMacro s = some t) (hm : t.mode = .mAR)
    (hl : t.L = (.O,0)::(.Z,0)::(.O,0)::Lt) :
    s.mode = .mEL ∧ s.L = (.O,2)::Lt ∧ t.R=s.R := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    exact (aWordLoopNotX _ _ _ hl).elim
  | mBR =>
    have hb' (d : Nat) (Rt : List (TokR × Nat)) (he : R = (.O,d)::Rt) :
        d=0 ∨ ¬ OTop L := by
      cases d with
      | zero => exact Or.inl rfl
      | succ d => exact Or.inr fun ho => hb ⟨rfl,ho,_,_,he⟩
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (hword rfl (pushZLXInverse _ _ _ (hb' _ _ rfl)
          (pushOL1SingleExposes _ _ hl))).elim
      | (simp at hl)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact ((hc rfl).1 ⟨_,_,rfl⟩).elim
      | exact ((hc rfl).2 ⟨_,_,rfl⟩).elim
      | exact (pushOL3NotSingle _ _ hl).elim
      | (simp at hl)
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (longZCannotRevealX _ _ _ hv hp hl).elim
      | exact (longZCannotRevealX _ _ _ (validAfterOZ _ _ _ hv)
          (fun h => hp (pairInTail _ _ h)) hl).elim
      | (rename_i _ n L
         have hh := pushZOneXInverse _ _ (pushOL1SingleExposes _ _ hl)
         rcases n with _ | _ | n
         · change L = _ at hh
           subst L
           simp [validSideL] at hv
         · change ((.O,0)::L : List (TokL × Nat)) = (.O,0)::Lt at hh
           have he := (List.cons.inj hh).2
           subst L
           exact ⟨rfl,rfl,rfl⟩
         · simp [tailOL] at hh)
  | mFL => macro_cases hs into t <;> contradiction

theorem aOneXWordHasWRightBeforePairAndWide {n : Nat} {s : Config}
    (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hpair : ∀ i < n, ∀ u, MacroAt i u → ¬ HasPairObstruction u.L)
    (hword : ∀ i < n, ∀ u, MacroAt i u → ¬ HasWideZeroWord u.L)
    (hm : s.mode = .mAR) (Lt : List (TokL × Nat))
    (hl : s.L = (.O,0)::(.Z,0)::(.O,0)::Lt) (hw : WordOneAny Lt) :
    WTop s.R := by
  cases h with
  | root => cases hm
  | @next k p _ hp hs =>
    have hr := macroAtReach hp
    obtain ⟨hmode,_,he⟩ := aOneXWordPred p _ Lt
      (fun hm => ⟨cNoZeroLeftFromRoot _ hr canonical guarded hm,
        cNoLongLeftFromRoot _ hr canonical guarded hm⟩)
      (canonical _ hr).1 (hpair k (by omega) p hp)
      (root_not_bad_b_zero_write _ hr canonical guarded)
      (fun hm hl => noBOneWordBeforeWide hp canonical (fun i hi u hu => hword i (by omega) u hu) hm Lt hl hw)
      hs hm hl
    rw [he]
    exact eRightFromRoot _ hr guarded hmode

#print axioms aOneXWordHasWRightBeforePairAndWide

theorem noFOneXWordBeforePairAndWide {n : Nat} {s : Config}
    (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hpair : ∀ i < n, ∀ u, MacroAt i u → ¬ HasPairObstruction u.L)
    (hword : ∀ i < n, ∀ u, MacroAt i u → ¬ HasWideZeroWord u.L)
    (hm : s.mode = .mFL) (Lt : List (TokL × Nat))
    (hl : s.L = (.O,0)::(.Z,0)::(.O,0)::Lt) (hw : WordOneAny Lt) : False := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hr := macroAtReach hp
    have hc : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hp' : ∀ i < k, ∀ u, MacroAt i u → ¬ HasPairObstruction u.L :=
      fun i hi u hu => hpair i (by omega) u hu
    have hw' : ∀ i < k, ∀ u, MacroAt i u → ¬ HasWideZeroWord u.L :=
      fun i hi u hu => hword i (by omega) u hu
    rcases p with ⟨m,L,R⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨j,Rt,he⟩ := aOneXWordHasWRightBeforePairAndWide hp canonical guarded hp' hw'
        rfl Lt hl hw
      cases he
    | mBR =>
      have hb := root_not_bad_b_zero_write _ hr canonical guarded
      have hb' (d : Nat) (Rt : List (TokR × Nat)) (he : R = (.O,d)::Rt) :
          d=0 ∨ ¬ OTop L := by
        cases d with
        | zero => exact Or.inl rfl
        | succ d => exact Or.inr fun ho => hb ⟨rfl,ho,_,_,he⟩
      macro_cases hs into s <;> try contradiction
      exact noBOneWordBeforeWide hp canonical hw' rfl Lt
        (pushZLXInverse _ _ _ (hb' _ _ rfl) (pushOL1SingleExposes _ _ hl)) hw
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨k',S,he,hk⟩ := shortAFBeforeObstruction hp canonical guarded hc (Or.inr rfl)
      change L = _ at he
      subst L
      rcases hk with rfl | rfl <;> macro_cases hs into s <;> contradiction

private theorem fTwoAboveTailProvenance (s t : Config) (Lt : List (TokL × Nat))
    (hs : stepMacro s = some t) (hm : t.mode = .mBR) (hF : s.mode=.mFL)
    (hl : t.L = (.O,1)::Lt) :
    ∃ n, s.L = (.O,n)::(.Z,0)::(.O,0)::Lt := by
  rcases s with ⟨m,L,R⟩
  change m = .mFL at hF
  subst m
  macro_cases hs into t <;> try contradiction
  all_goals first
    | exact (pushOL3NotTwo _ _ hl).elim
    | (simp at hl; done)
    | (have he := pushOL1TwoExposes _ _ hl
       rename_i k Lt' h Lt'' n L
       cases n with
       | zero =>
         change L = _ at he
         subst L
         exact ⟨_,rfl⟩
       | succ n => simp [tailZL] at he)

/-- A possible O-right exception after B-left O2 must come from the stated
F pop. The prior right-language lemma rules out the other incoming modes. -/
theorem bTwoORightHasFProvenance (s t : Config) (Lt : List (TokL × Nat))
    (hc : validSideL s.L = true) (hr : RightLanguage s)
    (hs : stepMacro s = some t) (hm : t.mode = .mBR)
    (hl : t.L = (.O,1)::Lt) (hO : StartsO t.R) :
    s.mode = .mFL ∧ ∃ n, s.L = (.O,n)::(.Z,0)::(.O,0)::Lt := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (simp [StartsO] at hO; done)
      | exact (pureZTailNoO 0 _ (aPureRightOfLanguage _ _ hr) hO).elim
      | exact (aWordLeftNonO _ _ ⟨1,Lt,hl⟩).elim
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (bZ2TailNoO _ _ _ hr hO).elim
      | (simp at hl)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    dsimp only at hl
    rw [hl] at hc
    simp [validSideL] at hc
  | mEL => macro_cases hs into t <;> contradiction
  | mFL => exact ⟨rfl,fTwoAboveTailProvenance _ _ Lt hs hm rfl hl⟩

/-- If B ever has O2 U and an O-headed right before the obstructions,
the preceding F has the specific long eligible prefix O3 X U. -/
theorem bTwoWordORightRequiresFThree {n : Nat} {s : Config}
    (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hpair : ∀ i < n, ∀ u, MacroAt i u → ¬ HasPairObstruction u.L)
    (hword : ∀ i < n, ∀ u, MacroAt i u → ¬ HasWideZeroWord u.L)
    (hm : s.mode = .mBR) (Lt : List (TokL × Nat))
    (hl : s.L = (.O,1)::Lt) (hw : WordOneAny Lt) (hO : StartsO s.R) :
    ∃ i < n, ∃ t, MacroAt i t ∧ stepMacro t = some s ∧ t.mode = .mFL ∧ t.L = (.O,2)::(.Z,0)::(.O,0)::Lt := by
  cases h with
  | root => simp [macroRoot] at hl
  | @next k p _ hp hs =>
    have hr := macroAtReach hp
    have hc : NoAShortObstructionBefore k := fun i hi w hw => ho i (by omega) w hw
    obtain ⟨hf,j,hj⟩ := bTwoORightHasFProvenance _ _ Lt (canonical _ hr).1
      (rightLanguageBeforeObstruction hp canonical guarded hc) hs hm hl hO
    obtain ⟨j',L',hh,hd⟩ := shortAFBeforeObstruction hp canonical guarded hc (Or.inr hf)
    rw [hj] at hh
    have he := (Prod.mk.inj (List.cons.inj hh).1).2
    subst j'
    rcases hd with rfl | rfl
    · exact (noFOneXWordBeforePairAndWide hp canonical guarded hc
        (fun i hi u hu => hpair i (by omega) u hu) (fun i hi u hu => hword i (by omega) u hu)
        hf Lt hj hw).elim
    · exact ⟨k,by omega,p,hp,hs,hf,hj⟩

#print axioms noFOneXWordBeforePairAndWide
#print axioms bTwoWordORightRequiresFThree

/-- The extra word exposure needed for the only remaining B O2/U
case with O-headed right under the joint prefix conditions. -/
inductive EWordBeforeXWordFor (P : Nat → Prop) : Config → Prop
  | zero (L R) : WordOneMatch P L →
      EWordBeforeXWordFor P ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::L,R⟩
  | oneZero (L R) : WordOneMatch P L →
      EWordBeforeXWordFor P ⟨.mEL,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::L,R⟩

abbrev EWordBeforeXWord := EWordBeforeXWordFor (fun _ => True)

private theorem cWordXHasDeepE {P : Nat → Prop} (s t : Config) (Lt : List (TokL × Nat))
    (hf : s.mode = .mCL → ¬ ThreeOrMore s.L)
    (hb : s.mode = .mBR → WordLeft s.L → StartsO s.R)
    (hs : stepMacro s = some t) (hm : t.mode = .mCL)
    (hl : t.L = (.W,0)::(.Z,0)::(.O,0)::Lt) (hw : WordOneMatch P Lt) :
    EWordBeforeXWordFor P s := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    exact (oNotWord _ (oPushPositive 0 _) ⟨0,_,hl⟩).elim
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (change pushOL 2 (pushZL (_+1) _) = _ at hl
         obtain ⟨Lt',he⟩ := twoAfterZero _ _
         rw [he] at hl
         simp at hl)
      | (obtain ⟨k,Rt,he⟩ := hb rfl ⟨0,_,hl⟩
         cases he)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals exact (hf rfl ⟨0,_,rfl⟩).elim
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (simp at hl; done)
      | (dsimp only at hl
         rw [hl]
         first | exact .zero Lt R hw | exact .oneZero Lt R hw)
  | mFL => macro_cases hs into t <;> contradiction

private theorem pushOL3ThreeExposes (L Lt : List (TokL × Nat))
    (h : pushOL 3 L = (.O,2)::Lt) : L = Lt := by
  rcases L with _ | ⟨⟨t,n⟩,L⟩
  · exact (List.cons.inj h).2
  · cases t with
    | Z => exact (List.cons.inj h).2
    | W => exact (List.cons.inj h).2
    | O => simp [pushOL] at h

private theorem cWordToThreeX (n : Nat) (L Lt : List (TokL × Nat))
    (h : pushOL 3 (tailWL n L) = (.O,2)::(.Z,0)::(.O,0)::Lt) :
    (.W,n)::L = (.W,0)::(.Z,0)::(.O,0)::Lt := by
  have he := pushOL3ThreeExposes _ _ h
  cases n with
  | zero =>
    change L = _ at he
    rw [he]
  | succ n => simp [tailWL] at he

private theorem eTailZCannotThree (n : Nat) (L Lt : List (TokL × Nat))
    (hv : validSideL ((.Z,n+1)::L) = true)
    (h : pushOL 1 (tailZL n L) = (.O,2)::Lt) : False := by
  rcases eTailZToAShortOrPair n L hv with ⟨S,he⟩ | ⟨S,rfl,rfl⟩
  · rw [he] at h
    simp at h
  · simp [tailZL,pushOL] at h

private theorem pushOneAfterZNotThree (L Lt : List (TokL × Nat))
    (h : pushOL 1 (pushZ1L L) = (.O,2)::Lt) : False := by
  obtain ⟨S,he⟩ := pushOneAfterZeroL 0 L
  change pushOL 1 (pushZ1L L) = (.O,0)::S at he
  rw [he] at h
  simp at h

private theorem aThreeXWordFromC (s t : Config) (Lt : List (TokL × Nat))
    (hc : s.mode = .mCL → ¬ ZeroLeft s.L ∧ ¬ ThreeOrMore s.L)
    (hv : validSideL s.L = true)
    (hs : stepMacro s = some t) (hm : t.mode = .mAR)
    (hl : t.L = (.O,2)::(.Z,0)::(.O,0)::Lt) :
    s.mode = .mCL ∧ s.L = (.W,0)::(.Z,0)::(.O,0)::Lt := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    obtain ⟨S,he⟩ := aToAOne L R t hm hs
    rw [he] at hl
    simp at hl
  | mBR =>
    obtain ⟨S,he⟩ := bToAOne L R t hm hs
    rw [he] at hl
    simp at hl
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact ((hc rfl).1 ⟨_,_,rfl⟩).elim
      | exact ((hc rfl).2 ⟨_,_,rfl⟩).elim
      | exact ⟨rfl,cWordToThreeX _ _ Lt hl⟩
      | (simp at hl)
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (eTailZCannotThree _ _ _ hv hl).elim
      | exact (eTailZCannotThree _ _ _ (validAfterOZ _ _ _ hv) hl).elim
      | exact (pushOneAfterZNotThree _ _ hl).elim
  | mFL => macro_cases hs into t <;> contradiction

private theorem fThreeXWordFromA {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode = .mFL) (Lt : List (TokL × Nat)) (hl : s.L = (.O,2)::(.Z,0)::(.O,0)::Lt) :
    ∃ i < n, ∃ t, MacroAt i t ∧ t.mode = .mAR ∧ t.L = (.O,2)::(.Z,0)::(.O,0)::Lt := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hc : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    rcases p with ⟨m,L,R⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      exact ⟨k,by omega,_,hp,rfl,hl⟩
    | mBR =>
      macro_cases hs into s <;> try contradiction
      change pushOL 1 (pushZL (_+1) _) = _ at hl
      obtain ⟨S,he⟩ := pushOneAfterZeroL _ _
      rw [he] at hl
      simp at hl
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨k',S,he,hk⟩ := shortAFBeforeObstruction hp canonical guarded hc (Or.inr rfl)
      change L = _ at he
      subst L
      rcases hk with rfl | rfl <;> macro_cases hs into s <;> contradiction

theorem bTwoWordORightRequiresEarlierDeepEFor {P : Nat → Prop} {n : Nat} {s : Config}
    (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hpair : ∀ i < n, ∀ u, MacroAt i u → ¬ HasPairObstruction u.L)
    (hword : ∀ i < n, ∀ u, MacroAt i u → ¬ HasWideZeroWord u.L)
    (hm : s.mode = .mBR) (Lt : List (TokL × Nat))
    (hl : s.L = (.O,1)::Lt) (hw : WordOneMatch P Lt) (hwa : WordOneAny Lt) (hO : StartsO s.R) :
    ∃ i < n, ∃ t, MacroAt i t ∧ EWordBeforeXWordFor P t := by
  obtain ⟨i,hi,f,hf,_,hmode,hfL⟩ :=
    bTwoWordORightRequiresFThree h canonical guarded ho hpair hword hm Lt hl hwa hO
  have hc : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
  obtain ⟨j,hj,a,ha,haMode,haL⟩ := fThreeXWordFromA hf canonical guarded hc hmode Lt hfL
  cases ha with
  | root => cases haMode
  | @next k p _ hp hs =>
    have hr := macroAtReach hp
    obtain ⟨hmode,hL⟩ := aThreeXWordFromC _ _ Lt
      (fun hm => ⟨cNoZeroLeftFromRoot _ hr canonical guarded hm,
        cNoLongLeftFromRoot _ hr canonical guarded hm⟩)
      (canonical _ hr).1 hs haMode haL
    cases hp with
    | root => cases hmode
    | @next l u _ hu hp =>
      have hru := macroAtReach hu
      exact ⟨l,by omega,_,hu,cWordXHasDeepE _ _ Lt
          (cNoLongLeftFromRoot _ hru canonical guarded) (bWordLeftFromRoot _ hru)
          hp hmode hL hw⟩

#print axioms bTwoWordORightRequiresEarlierDeepEFor

private theorem eDeepWordReachesB (i : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hw : WordOneAny L)
    (hc : MacroAt (i+1) ⟨.mCL,(.W,0)::(.Z,0)::(.O,0)::L,pushOR 1 R⟩) :
    ∃ t, MacroAt (i+4) t ∧ t.mode = .mBR ∧
      (∃ Lt, t.L = (.O,1)::Lt ∧ WordOneAny Lt) ∧ StartsO t.R := by
  let a : Config := ⟨.mAR,(.O,2)::(.Z,0)::(.O,0)::L,pushOR 1 R⟩
  have ha : MacroAt (i+2) a := .next hc rfl
  obtain ⟨k,Rt,he⟩ := startsO_pushOne R
  let f : Config := ⟨.mFL,(.O,2)::(.Z,0)::(.O,0)::L,pushZ1R (tailOR k Rt)⟩
  have hstep : stepMacro a = some f := by
    change stepMacro ⟨.mAR,(.O,2)::(.Z,0)::(.O,0)::L,pushOR 1 R⟩ = some f
    rw [he]
    rfl
  have hf : MacroAt (i+3) f := .next ha hstep
  obtain ⟨L',hh⟩ := wordOddStartsW1 L hw
  -- The word selector ignores the count here; its leading W1 prevents merging.
  subst L
  let r := pushOR 1 (push01PairsR 1 (pushZ1R (tailOR k Rt)))
  let b : Config := ⟨.mBR,(.O,1)::(.W,0)::L',r⟩
  have hb : MacroAt (i+4) b := .next hf rfl
  exact ⟨b,hb,rfl,⟨_,rfl,hw⟩,startsO_pushOne _⟩

theorem eWordBeforeXWordReachesB {n : Nat} {s : Config}
    (h : MacroAt n s) (he : EWordBeforeXWord s) :
    ∃ t, MacroAt (n+4) t ∧ t.mode = .mBR ∧
      (∃ Lt, t.L = (.O,1)::Lt ∧ WordOneAny Lt) ∧ StartsO t.R := by
  cases he with
  | zero L R hw => exact eDeepWordReachesB n L R hw (.next h rfl)
  | oneZero L R hw => exact eDeepWordReachesB n L (pushZ1R R) hw (.next h rfl)

#print axioms eWordBeforeXWordReachesB

/-- The sole O-right return of a lead O2/U consumes it rather than burying it.
It passes through the one-pair F transport, then folds O2 into W1 to get W2. -/
theorem bTwoWordORightConsumesPayload {n : Nat} {s : Config}
    (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hpair : ∀ i < n, ∀ u, MacroAt i u → ¬ HasPairObstruction u.L)
    (hword : ∀ i < n, ∀ u, MacroAt i u → ¬ HasWideZeroWord u.L)
    (hm : s.mode = .mBR) (Lt : List (TokL × Nat))
    (hl : s.L = (.O,1)::Lt) (hw : WordOneAny Lt) (hO : StartsO s.R) :
    ∃ T Rt, Lt=(.W,0)::T ∧ s.R=(.O,0)::(.Z,0)::(.O,0)::Rt ∧
      stepMacro s = some ⟨.mAR,(.O,0)::(.W,1)::T,(.O,0)::Rt⟩ := by
  obtain ⟨i,_,f,hf,hs,hmf,hfl⟩ :=
    bTwoWordORightRequiresFThree h canonical guarded ho hpair hword hm Lt hl hw hO
  have hgood := guarded f (macroAtReach hf)
  rcases f with ⟨m,L,R⟩
  change m = .mFL at hmf
  subst m
  change L = _ at hfl
  subst L
  have hno : startsOR R = false := by
    rcases R with _ | ⟨⟨t,k⟩,Rt⟩
    · rfl
    · cases t with
      | Z => rfl
      | W => rfl
      | O => exact (fGuardNoRightO _ _ _ hgood).elim
  obtain ⟨_,hr⟩ := fRightProj 2 ((.Z,0)::(.O,0)::Lt) R s rfl hs
  change s.R = pushOR 1 (push01PairsR 1 R) at hr
  rw [fPairWrite _ hno] at hr
  obtain ⟨T,he⟩ := wordOddStartsW1 Lt hw
  refine ⟨T,R,he,hr,?_⟩
  rcases s with ⟨m,L,S⟩
  change m = .mBR at hm
  subst m
  change L = _ at hl
  change S = _ at hr
  subst L
  subst S
  subst Lt
  rfl

#print axioms bTwoWordORightConsumesPayload

/-- Exactly the counted word that a short F pass could shorten to a one-word head. -/
def WordTwoOdd (L : List (TokL × Nat)) : Prop :=
  ∃ j Lt, j % 2 = 0 ∧ L = (.W,1)::(.O,j)::Lt

private theorem pushZOneWordTwoInv (L : List (TokL × Nat))
    (h : WordTwoOdd (pushZ1L L)) : ∃ T, L = (.O,1)::T ∧ WordOneMatch (fun j => j % 2 = 0) T := by
  obtain ⟨j,Lt,hj,he⟩ := h
  rcases L with _ | ⟨⟨t,n⟩,L⟩
  · simp [pushZ1L] at he
  cases t with
  | Z => simp [pushZ1L] at he
  | W => simp [pushZ1L] at he
  | O =>
    rcases n with _ | _ | n
    · simp [pushZ1L] at he
    · change pushWL 1 L = _ at he
      rcases L with _ | ⟨⟨t,d⟩,L⟩
      · simp [pushWL] at he
      cases t with
      | Z => simp [pushWL] at he
      | O => simp [pushWL] at he
      | W =>
        simp only [pushWL,List.cons.injEq,Prod.mk.injEq,true_and] at he
        obtain ⟨hd,hL⟩ := he
        have : d=0 := by omega
        subst d L
        exact ⟨_,rfl,by simpa [WordOneMatch] using hj⟩
    · simp [pushZ1L] at he

private theorem pushZWordTwoInv (n : Nat) (L : List (TokL × Nat))
    (h : WordTwoOdd (pushZL (n+1) L)) :
    n=0 ∧ ∃ T, L=(.O,1)::T ∧ WordOneMatch (fun j => j%2=0) T := by
  cases n with
  | zero => exact ⟨rfl,pushZOneWordTwoInv _ h⟩
  | succ n =>
    obtain ⟨j,Lt,_,he⟩ := h
    change (match pushZ1L L with | [] => [] | (TokL.Z,d)::xs => (TokL.Z,d+n+1)::xs | ys => (TokL.Z,n)::ys) = _ at he
    split at he <;> simp at he

private theorem wordOddToAny (L : List (TokL × Nat))
    (h : WordOneMatch (fun j => j % 2 = 0) L) : WordOneAny L := by
  rcases L with _ | ⟨⟨t,j⟩,L⟩
  · exact h.elim
  cases t with
  | Z => exact h.elim
  | O => exact h.elim
  | W =>
    cases j with
    | succ j => exact h.elim
    | zero =>
      rcases L with _ | ⟨⟨t,j⟩,L⟩
      · exact h.elim
      cases t with
      | Z => exact h.elim
      | W => exact h.elim
      | O => trivial

/-- A reachable short F with the shortening hazard must have carried it unchanged from A.
The only B write that could create it is forced to return to A, not F. -/
theorem fWordTwoOddNeedsA {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hpair : ∀ i < n, ∀ u, MacroAt i u → ¬ HasPairObstruction u.L)
    (hword : ∀ i < n, ∀ u, MacroAt i u → ¬ HasWideZeroWord u.L)
    (hm : s.mode = .mFL) (j : Nat) (L' : List (TokL × Nat))
    (hl : s.L = (.O,j)::L') (hw : WordTwoOdd L') :
    ∃ i < n, ∃ t, MacroAt i t ∧ t.mode = .mAR ∧ t.L = s.L := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hc : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    rcases p with ⟨m,L,R⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      exact ⟨k,by omega,_,hp,rfl,rfl⟩
    | mBR =>
      have hret (d : Nat) (Rt : List (TokR × Nat)) (he : R = (.O,d)::Rt)
          (hL : pushOL 1 (pushZL (d+1) L) = (.O,j)::L') : False := by
        obtain ⟨u,T,hu,hLt⟩ := hw
        subst L'
        have hpre : pushZL (d+1) L = (.W,1)::(.O,u)::T := by
          obtain ⟨W,hw⟩ := pushOneAfterZeroL d L
          rw [hw] at hL
          have hj := (Prod.mk.inj (List.cons.inj hL).1).2
          rw [← hj] at hL
          exact pushOL1SingleExposes _ _ (hw.trans hL)
        obtain ⟨_,T',hT',hU⟩ := pushZWordTwoInv d L ⟨u,T,hu,hpre⟩
        obtain ⟨_,_,_,_,hstep⟩ := bTwoWordORightConsumesPayload hp canonical guarded hc
          (fun i hi v hv => hpair i (by omega) v hv) (fun i hi v hv => hword i (by omega) v hv)
          rfl T' hT' (wordOddToAny T' hU) ⟨d,Rt,he⟩
        have heq := Option.some.inj (hstep.symm.trans hs)
        exact ListCounterMode.noConfusion (congrArg GLCState.mode heq |>.trans hm)
      macro_cases hs into s <;> try contradiction
      exact (hret _ _ rfl hl).elim
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨k',S,he,hk⟩ := shortAFBeforeObstruction hp canonical guarded hc (Or.inr rfl)
      change L = _ at he
      subst L
      rcases hk with rfl | rfl <;> macro_cases hs into s <;> contradiction

#print axioms fWordTwoOddNeedsA

private theorem oddAddedWordTwo (k : Nat) (L : List (TokL × Nat))
    (h : WordTwoOdd (pushWL (2*k+1) L)) :
    ∃ j T, j%2=0 ∧ L=(.W,0)::(.O,j)::T := by
  obtain ⟨j,T,hj,he⟩ := h
  rcases L with _ | ⟨⟨tag,a⟩,L⟩
  · simp [pushWL] at he
  cases tag with
  | Z => simp [pushWL] at he <;> omega
  | O => simp [pushWL] at he <;> omega
  | W =>
    simp only [pushWL,List.cons.injEq,Prod.mk.injEq,true_and] at he
    obtain ⟨ha,rfl⟩ := he
    have : a=0 := by omega
    subst a
    exact ⟨j,T,hj,rfl⟩

private theorem shortASweepCannotWordTwo (j k : Nat) (L : List (TokL × Nat)) (hj : j=0 ∨ j=2)
    (hv : validSideL ((.O,j)::L)=true) :
    ¬ WordTwoOdd (pushWL (2*k+1) (pushZ1L (pushOL 1 ((.O,j)::L)))) := by
  intro hw
  obtain ⟨t,T,ht,he⟩ := oddAddedWordTwo _ _ hw
  rcases hj with rfl | rfl
  · change pushWL 1 L = _ at he
    rcases L with _ | ⟨⟨tag,a⟩,L⟩
    · simp [pushWL] at he
    cases tag with
    | O => exact adjacentL _ _ _ hv
    | Z => simp [pushWL] at he
    | W => simp [pushWL] at he
  · change (TokL.W,0)::(TokL.O,1)::L = _ at he
    have ht' := (Prod.mk.inj (List.cons.inj (List.cons.inj he).2).1).2
    omega

private theorem tailZToWordTwo (k : Nat) (L : List (TokL × Nat))
    (h : WordTwoOdd (tailZL k L)) : k=0 ∧ WordTwoOdd L := by
  cases k with
  | zero => exact ⟨rfl,h⟩
  | succ k => obtain ⟨_,_,_,he⟩ := h; simp [tailZL] at he

private theorem tailOToTwoWord (k : Nat) (L T : List (TokL × Nat))
    (hv : validSideL ((.O,k+1)::L)=true) (hl : tailOL k L = (.O,1)::T) :
    k=2 ∧ L=T := by
  rcases k with _ | _ | k
  · change L = _ at hl
    subst L
    exact (adjacentL _ _ _ hv).elim
  · simp [tailOL] at hl
  · simp [tailOL] at hl
    obtain ⟨rfl,rfl⟩ := hl
    exact ⟨rfl,rfl⟩

/-- Predecessor types for the W2/odd-ones shortening hazard at A. -/
inductive AWordTwoSource : Config → Prop
  | cThree (j : Nat) (L R) : j%2=0 → AWordTwoSource ⟨.mCL,(.W,2)::(.O,j)::L,R⟩
  | bTwo (L R) : WordOneMatch (fun j => j%2=0) L → StartsO R →
      AWordTwoSource ⟨.mBR,(.O,1)::L,R⟩
  | eFour (L R) : WordOneMatch (fun j => j%2=0) L →
      AWordTwoSource ⟨.mEL,(.O,3)::L,R⟩
  | eZero (L R) : WordTwoOdd L → AWordTwoSource ⟨.mEL,(.Z,1)::L,R⟩
  | eOneZero (L R) : WordTwoOdd L → AWordTwoSource ⟨.mEL,(.O,0)::(.Z,1)::L,R⟩

private theorem cWordToThreeTwo (k u : Nat) (L T : List (TokL × Nat))
    (hv : validSideL ((.W,k)::L)=true)
    (hs : pushOL 3 (tailWL k L) = (.O,2)::(.W,1)::(.O,u)::T) :
    k=2 ∧ L=(.O,u)::T := by
  have he := pushOL3ThreeExposes _ _ hs
  cases k with
  | zero =>
    change L = _ at he
    subst L
    simp [validSideL] at hv
  | succ k =>
    simp [tailWL] at he
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨rfl,rfl⟩


private theorem pushOL1ZeroWordTwoInv (d j : Nat) (L S : List (TokL × Nat))
    (hl : pushOL 1 (pushZL (d+1) L) = (.O,j)::S) (hw : WordTwoOdd S) :
    ∃ T, L=(.O,1)::T ∧ WordOneMatch (fun j => j%2=0) T := by
  obtain ⟨W,he⟩ := pushOneAfterZeroL d L
  rw [he] at hl
  have hj := (Prod.mk.inj (List.cons.inj hl).1).2
  rw [← hj] at hl
  have hh := pushOL1SingleExposes _ _ (he.trans hl)
  exact (pushZWordTwoInv d L (hh.symm ▸ hw)).2

private theorem pushOL1TailZWordTwoInv (k j : Nat) (L S : List (TokL × Nat))
    (hv : validSideL ((.Z,k+1)::L)=true)
    (hl : pushOL 1 (tailZL k L) = (.O,j)::S) (hw : WordTwoOdd S) (hj : j=0 ∨ j=2) :
    k=0 ∧ WordTwoOdd L := by
  rcases eTailZToAShortOrPair k L hv with ⟨U,he⟩ | ⟨U,rfl,rfl⟩
  · rw [he] at hl
    have hj := (Prod.mk.inj (List.cons.inj hl).1).2
    rw [← hj] at hl
    exact tailZToWordTwo _ _ ((pushOL1SingleExposes _ _ (he.trans hl)).symm ▸ hw)
  · obtain ⟨u,T,_,rfl⟩ := hw
    simp [tailZL,pushOL] at hl
    omega

private theorem aWordTwoSource (s t : Config) (j : Nat) (L' : List (TokL × Nat))
    (hv : validSideL s.L = true)
    (ha : s.mode = .mAR → ShortLeftHead s)
    (hc : s.mode = .mCL → ¬ ZeroLeft s.L ∧ ¬ ThreeOrMore s.L)
    (hs : stepMacro s = some t) (hm : t.mode = .mAR)
    (hl : t.L = (.O,j)::L') (hw : WordTwoOdd L') (hshort : j=0 ∨ j=2) : AWordTwoSource s := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    obtain ⟨k,S,he,hk⟩ := ha rfl
    change L = _ at he
    subst L
    macro_cases hs into t <;> try contradiction
    exfalso
    obtain ⟨U,hu⟩ := wThenOne _ _
    change pushOL 1 (pushWL (_+1) _) = _ at hl
    have hj := (Prod.mk.inj (List.cons.inj (hu.symm.trans hl)).1).2
    rw [← hj] at hl
    exact shortASweepCannotWordTwo _ _ S hk hv ((pushOL1SingleExposes _ _ hl).symm ▸ hw)
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (obtain ⟨T,he,ht⟩ := pushOL1ZeroWordTwoInv _ _ _ _ hl hw
         rw [he]
         exact .bTwo T _ ht ⟨_,_,rfl⟩)
      | (obtain ⟨u,T,_,he⟩ := hw
         subst L'
         simp at hl <;> omega)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact ((hc rfl).1 ⟨_,_,rfl⟩).elim
      | exact ((hc rfl).2 ⟨_,_,rfl⟩).elim
      | (obtain ⟨u,T,hu,he⟩ := hw
         subst L'
         simp at hl
         done)
      | (obtain ⟨u,T,hu,he⟩ := hw
         subst L'
         rename_i _ k S
         rcases cWordToAShortOrWide k S with ⟨U,he⟩ | ⟨d,U,hk,hS⟩
         · rw [he] at hl
           have hj := (Prod.mk.inj (List.cons.inj hl).1).2
           rw [← hj] at hl
           have hres : pushOL 3 (tailWL k S) = (.O,2)::(.W,1)::(.O,u)::T := he.trans hl
           obtain ⟨rfl,rfl⟩ := cWordToThreeTwo _ _ _ _ hv hres
           exact .cThree u T R hu
         · subst k S
           simp [pushOL,tailWL] at hl
           omega)
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (rename_i _ k S
         obtain ⟨rfl,hT⟩ := pushOL1TailZWordTwoInv k j S L' hv hl hw hshort
         exact .eZero _ _ hT)
      | (rename_i _ _ k S
         obtain ⟨rfl,hT⟩ := pushOL1TailZWordTwoInv k j S L' (validAfterOZ _ _ _ hv) hl hw hshort
         exact .eOneZero _ _ hT)
      | (rename_i _ k S
         change pushOL 1 (pushZ1L (tailOL k S)) = _ at hl
         obtain ⟨U,he⟩ := pushOneAfterZeroL 0 (tailOL k S)
         change pushOL 1 (pushZ1L _) = _ at he
         rw [he] at hl
         have hj := (Prod.mk.inj (List.cons.inj hl).1).2
         rw [← hj] at hl
         obtain ⟨T,hT,hword⟩ := pushZOneWordTwoInv _ ((pushOL1SingleExposes _ _ (he.trans hl)).symm ▸ hw)
         obtain ⟨rfl,rfl⟩ := tailOToTwoWord _ _ _ hv hT
         exact .eFour _ _ hword)
  | mFL => macro_cases hs into t <;> contradiction

#print axioms aWordTwoSource

/-- E exposes a W3/odd suffix only by consuming a leading Z1 (optionally after O1). -/
inductive EWordThreeSource : Config → Prop
  | zero (j : Nat) (L R) : j%2=0 →
      EWordThreeSource ⟨.mEL,(.Z,0)::(.W,2)::(.O,j)::L,R⟩
  | oneZero (j : Nat) (L R) : j%2=0 →
      EWordThreeSource ⟨.mEL,(.O,0)::(.Z,0)::(.W,2)::(.O,j)::L,R⟩

private theorem cWordThreeHasE (s t : Config) (j : Nat) (L' : List (TokL × Nat))
    (hf : s.mode = .mCL → ¬ ThreeOrMore s.L)
    (hb : s.mode = .mBR → WordLeft s.L → StartsO s.R)
    (hs : stepMacro s = some t) (hm : t.mode = .mCL)
    (hl : t.L = (.W,2)::(.O,j)::L') (hw : j%2=0) :
    EWordThreeSource s := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    exact (oNotWord _ (oPushPositive 0 _) ⟨2,_,hl⟩).elim
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (change pushOL 2 (pushZL (_+1) _) = _ at hl
         obtain ⟨Lt',he⟩ := twoAfterZero _ _
         rw [he] at hl
         simp at hl)
      | (obtain ⟨k,Rt,he⟩ := hb rfl ⟨2,_,hl⟩
         cases he)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals exact (hf rfl ⟨0,_,rfl⟩).elim
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (simp at hl; done)
      | (dsimp only at hl
         rw [hl]
         first | exact .zero j L' R hw | exact .oneZero j L' R hw)
  | mFL => macro_cases hs into t <;> contradiction

/-- All remaining sources of a reachable F shortening hazard lie earlier in E.
The W3 and Z2/W2 precursors are distinct from an already buried W1. -/
theorem fWordTwoOddNeedsEarlierE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hpair : ∀ i < n, ∀ u, MacroAt i u → ¬ HasPairObstruction u.L)
    (hword : ∀ i < n, ∀ u, MacroAt i u → ¬ HasWideZeroWord u.L)
    (hm : s.mode = .mFL) (j : Nat) (L' : List (TokL × Nat))
    (hl : s.L = (.O,j)::L') (hw : WordTwoOdd L') :
    ∃ i < n, ∃ t, MacroAt i t ∧ (EWordThreeSource t ∨ EWordBeforeXWordFor (fun u => u%2=0) t ∨
      (t.mode = .mEL ∧ (∃ L, WordTwoOdd L ∧ (t.L = (.Z,1)::L ∨ t.L = (.O,0)::(.Z,1)::L))) ∨
      (t.mode = .mEL ∧ ∃ L, WordOneMatch (fun u => u%2=0) L ∧ t.L = (.O,3)::L)) := by
  obtain ⟨i,hi,t,ht,hmode,hL⟩ := fWordTwoOddNeedsA h canonical guarded ho hpair hword hm j L' hl hw
  have hci : NoAShortObstructionBefore i := fun l hl u hu => ho l (by omega) u hu
  obtain ⟨k',S,he,hj⟩ := shortAFBeforeObstruction ht canonical guarded hci (Or.inl hmode)
  have heq := (Prod.mk.inj (List.cons.inj (he.symm.trans (hL.trans hl))).1).2
  rw [heq] at hj
  cases ht with
  | root => cases hmode
  | @next k p _ hp hs =>
    have hr := macroAtReach hp
    have hc : NoAShortObstructionBefore k := fun l hl u hu => ho l (by omega) u hu
    have hh := aWordTwoSource _ _ j L' (canonical _ hr).1
      (fun hm => shortAFBeforeObstruction hp canonical guarded hc (Or.inl hm))
      (fun hm => ⟨cNoZeroLeftFromRoot _ hr canonical guarded hm,cNoLongLeftFromRoot _ hr canonical guarded hm⟩)
      hs hmode (hL.trans hl) hw hj
    cases hh with
    | cThree u L R hu =>
      cases hp with
      | @next l z _ hz hs =>
        have hzr := macroAtReach hz
        exact ⟨l,by omega,z,hz,Or.inl (cWordThreeHasE _ _ u L
          (cNoLongLeftFromRoot _ hzr canonical guarded) (bWordLeftFromRoot _ hzr)
          hs rfl rfl hu)⟩
    | bTwo L R hu hR =>
      obtain ⟨l,hlt,z,hz,he⟩ := bTwoWordORightRequiresEarlierDeepEFor hp canonical guarded hc
        (fun l hl v hv => hpair l (by omega) v hv) (fun l hl v hv => hword l (by omega) v hv)
        rfl L rfl hu (wordOddToAny _ hu) hR
      exact ⟨l,by omega,z,hz,Or.inr (Or.inl he)⟩
    | eFour L R hu => exact ⟨k,by omega,_,hp,Or.inr (Or.inr (Or.inr ⟨rfl,L,hu,rfl⟩))⟩
    | eZero L R hL => exact ⟨k,by omega,_,hp,Or.inr (Or.inr (Or.inl ⟨rfl,L,hL,Or.inl rfl⟩))⟩
    | eOneZero L R hL => exact ⟨k,by omega,_,hp,Or.inr (Or.inr (Or.inl ⟨rfl,L,hL,Or.inr rfl⟩))⟩

#print axioms fWordTwoOddNeedsEarlierE

/-- Search the counted left stack for W followed immediately by O, selecting
both stored counts. This keeps the shortening argument independent of parity. -/
def WordRunMatch (P : Nat → Nat → Prop) : List (TokL × Nat) → Prop
  | (.W,k)::(.O,j)::_ => P k j
  | _ => False

def HasWordRunMatch (P : Nat → Nat → Prop) : List (TokL × Nat) → Prop
  | [] => False
  | a::L => WordRunMatch P (a::L) ∨ HasWordRunMatch P L

private theorem oHasWordRun (P : Nat → Nat → Prop) (j : Nat) (L : List (TokL × Nat)) :
    HasWordRunMatch P ((.O,j)::L) ↔ HasWordRunMatch P L := by
  change (False ∨ HasWordRunMatch P L) ↔ _
  simp

private theorem zHasWordRun (P : Nat → Nat → Prop) (j : Nat) (L : List (TokL × Nat)) :
    HasWordRunMatch P ((.Z,j)::L) ↔ HasWordRunMatch P L := by
  change (False ∨ HasWordRunMatch P L) ↔ _
  simp

private theorem pushOHasWordRun (P : Nat → Nat → Prop) (j : Nat) (L : List (TokL × Nat)) :
    HasWordRunMatch P (pushOL j L) ↔ HasWordRunMatch P L := by
  cases j with
  | zero => rfl
  | succ j =>
    rcases L with _ | ⟨⟨t,k⟩,L⟩
    · exact oHasWordRun _ _ _
    cases t with
    | O => exact (oHasWordRun _ _ _).trans (oHasWordRun _ _ _).symm
    | W => exact oHasWordRun _ _ _
    | Z => exact oHasWordRun _ _ _

private theorem matchAfterW (P : Nat → Nat → Prop) (k : Nat) (L : List (TokL × Nat))
    (h : WordRunMatch P ((.W,k)::L)) : ∃ j T, L=(.O,j)::T ∧ P k j := by
  rcases L with _ | ⟨⟨t,j⟩,L⟩
  · exact h.elim
  cases t with
  | Z => exact h.elim
  | W => exact h.elim
  | O => exact ⟨j,L,rfl,h⟩

/-- At a short F, if the selected pattern is not already buried below the
exposed tail head, a match in the successor comes exactly from shortening its
leading W. The right tape and both run-count tests are unrestricted. -/
theorem shortFWordMatchIffShortening
    {P : Nat → Nat → Prop} (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (t : Config)
    (hd : d=0 ∨ d=2) (hs : stepMacro ⟨.mFL,(.O,d)::L,R⟩ = some t)
    (hb : ∀ a T, L=a::T → ¬ HasWordRunMatch P T) :
    HasWordRunMatch P t.L ↔ (∃ k j T, L=(.W,k+1)::(.O,j)::T ∧ P k j) := by
  rcases hd with rfl | rfl <;> macro_cases hs into t <;> dsimp only
  all_goals first
    | (constructor <;> intro H
       · exfalso
         exact ((oHasWordRun _ _ _).mp H).elim
       · obtain ⟨_,_,_,he,_⟩ := H
         cases he)
    | (rename_i _ e T
       have hno := hb _ T rfl
       constructor
       · intro H
         exfalso
         have ht := (pushOHasWordRun _ 1 _).mp H
         cases e with
         | zero => exact hno ht
         | succ e => exact hno ((zHasWordRun _ _ _).mp ht)
       · rintro ⟨k,j,S,he,h⟩
         cases he)
    | (rename_i _ e T
       have hno := hb _ T rfl
       rw [pushOHasWordRun]
       cases e with
       | zero =>
         constructor
         · exact fun H => (hno H).elim
         · rintro ⟨k,j,S,he,h⟩
           have he' := (Prod.mk.inj (List.cons.inj he).1).2
           omega
       | succ e =>
         constructor
         · rintro (H | H)
           · obtain ⟨j,S,rfl,h⟩ := matchAfterW _ e T H
             exact ⟨e,j,S,rfl,h⟩
           · exact (hno H).elim
         · rintro ⟨k,j,S,he,h⟩
           have he' := (Prod.mk.inj (List.cons.inj he).1).2
           have ht := (List.cons.inj he).2
           have hk : e=k := by omega
           subst k T
           exact Or.inl h)

theorem shortFOneWordOddIffWordTwo
    (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (t : Config)
    (hd : d=0 ∨ d=2) (hs : stepMacro ⟨.mFL,(.O,d)::L,R⟩ = some t)
    (hb : ∀ a T, L=a::T → ¬ HasWordRunMatch (fun k j => k=0 ∧ j%2=0) T) :
    HasWordRunMatch (fun k j => k=0 ∧ j%2=0) t.L ↔ WordTwoOdd L := by
  rw [shortFWordMatchIffShortening _ _ _ _ hd hs hb]
  constructor
  · rintro ⟨k,j,T,he,rfl,ho⟩
    exact ⟨j,T,ho,he⟩
  · rintro ⟨j,T,ho,he⟩
    exact ⟨0,j,T,he,rfl,ho⟩

#print axioms shortFWordMatchIffShortening
#print axioms shortFOneWordOddIffWordTwo

abbrev OneOddSelector : Nat → Nat → Prop := fun k j => k=0 ∧ j%2=0

private theorem oddWordToRun (L : List (TokL × Nat)) (h : WordOneOdd L) :
    HasWordRunMatch OneOddSelector L := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · exact h.elim
  cases t with
  | O => exact h.elim
  | Z => exact h.elim
  | W =>
    cases k with
    | succ k => exact h.elim
    | zero =>
      rcases L with _ | ⟨⟨t,j⟩,L⟩
      · exact h.elim
      cases t with
      | Z => exact h.elim
      | W => exact h.elim
      | O => exact Or.inl ⟨rfl,h⟩

private theorem hasWordUnder {P : Nat → Nat → Prop} (pre L : List (TokL × Nat))
    (h : HasWordRunMatch P L) : HasWordRunMatch P (pre ++ L) := by
  induction pre with
  | nil => exact h
  | cons a pre ih => exact Or.inr ih

/-- Under the proposed odd scope at earlier E boundaries, the short F branch
could make an out-of-scope W1/odd-ones only if a broader E exposure already
occurred: Z2/W2/odd-ones or Z1/W3/odd-ones, with optional O1 in front. -/
theorem shortFWordOneOddNeedsEarlierEvenOrThree {n : Nat} {s t : Config}
    (h : MacroAt n s) (hs : stepMacro s = some t)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hpair : ∀ i < n, ∀ u, MacroAt i u → ¬ HasPairObstruction u.L)
    (hword : ∀ i < n, ∀ u, MacroAt i u → ¬ HasWideZeroWord u.L)
    (he : ∀ i < n, ∀ u, MacroAt i u → u.mode = .mEL →
      ∀ a L, u.L = a::L → ¬ HasWordRunMatch OneOddSelector L)
    (hm : s.mode = .mFL)
    (hscope : ∀ a b L, s.L = a::b::L → ¬ HasWordRunMatch OneOddSelector L)
    (hfound : HasWordRunMatch OneOddSelector t.L) :
    ∃ i < n, ∃ u, MacroAt i u ∧ (EWordThreeSource u ∨
      (u.mode = .mEL ∧ (∃ L, WordTwoOdd L ∧ (u.L = (.Z,1)::L ∨ u.L = (.O,0)::(.Z,1)::L)))) := by
  obtain ⟨d,L,hL,hd⟩ := shortAFBeforeObstruction h canonical guarded ho (Or.inr hm)
  have hw : WordTwoOdd L := by
    rcases s with ⟨m,S,R⟩
    change m = .mFL at hm
    change S = _ at hL
    subst m S
    exact (shortFOneWordOddIffWordTwo d L R t hd hs
      (fun a T ht => hscope _ a T (congrArg (fun T => (.O,d)::T) ht))).mp hfound
  obtain ⟨i,hi,u,hu,hE⟩ :=
    fWordTwoOddNeedsEarlierE h canonical guarded ho hpair hword hm d L hL hw
  rcases hE with h3 | hdeep | h2 | h4
  · exact ⟨i,hi,u,hu,Or.inl h3⟩
  · cases hdeep with
    | zero U R hU =>
      exact (he i hi _ hu rfl _ _ rfl
        (hasWordUnder [(.W,0),(.Z,0),(.O,0)] U (oddWordToRun U hU))).elim
    | oneZero U R hU =>
      exact (he i hi _ hu rfl _ _ rfl
        (hasWordUnder [(.Z,0),(.W,0),(.Z,0),(.O,0)] U (oddWordToRun U hU))).elim
  · exact ⟨i,hi,u,hu,Or.inr h2⟩
  · obtain ⟨hm,L,hL,heq⟩ := h4
    exact (he i hi _ hu hm _ _ heq (oddWordToRun L hL)).elim

#print axioms shortFWordOneOddNeedsEarlierEvenOrThree

def LongZeroWordTop (P : Nat → Nat → Prop) : List (TokL × Nat) → Prop
  | (.Z,_+1)::L => WordRunMatch P L
  | _ => False

def HasLongZeroWord (P : Nat → Nat → Prop) : List (TokL × Nat) → Prop
  | [] => False
  | a::L => LongZeroWordTop P (a::L) ∨ HasLongZeroWord P L

section LongZeroWord
variable {P : Nat → Nat → Prop}

private theorem hasLongInTail (a : TokL × Nat) (L : List (TokL × Nat)) :
    HasLongZeroWord P L → HasLongZeroWord P (a::L) := Or.inr

private theorem oHasLong (k : Nat) (L : List (TokL × Nat)) :
    HasLongZeroWord P ((.O,k)::L) ↔ HasLongZeroWord P L := by
  change (False ∨ HasLongZeroWord P L) ↔ _
  simp

private theorem wHasLong (k : Nat) (L : List (TokL × Nat)) :
    HasLongZeroWord P ((.W,k)::L) ↔ HasLongZeroWord P L := by
  change (False ∨ HasLongZeroWord P L) ↔ _
  simp

private theorem z1HasLong (L : List (TokL × Nat)) :
    HasLongZeroWord P ((.Z,0)::L) ↔ HasLongZeroWord P L := by
  change (False ∨ HasLongZeroWord P L) ↔ _
  simp

private theorem pushOHasLong (k : Nat) (L : List (TokL × Nat)) :
    HasLongZeroWord P (pushOL k L) → HasLongZeroWord P L := by
  cases k with
  | zero => exact id
  | succ k =>
    rcases L with _ | ⟨⟨t,j⟩,L⟩
    · exact (oHasLong _ _).mp
    cases t with
    | O => exact ((oHasLong _ _).trans (oHasLong _ _).symm).mp
    | W => exact (oHasLong _ _).mp
    | Z => exact (oHasLong _ _).mp

private theorem pushWHasLong (k : Nat) (L : List (TokL × Nat)) :
    HasLongZeroWord P (pushWL k L) → HasLongZeroWord P L := by
  cases k with
  | zero => exact id
  | succ k =>
    rcases L with _ | ⟨⟨t,j⟩,L⟩
    · exact (wHasLong _ _).mp
    cases t with
    | W => exact ((wHasLong _ _).trans (wHasLong _ _).symm).mp
    | O => exact (wHasLong _ _).mp
    | Z => exact (wHasLong _ _).mp

private theorem tailWHasLong (d k : Nat) (L : List (TokL × Nat)) :
    HasLongZeroWord P (tailWL k L) → HasLongZeroWord P ((.W,d)::L) := by
  cases k <;> simp [tailWL,wHasLong]

private theorem tailOHasLong (d k : Nat) (L : List (TokL × Nat)) :
    HasLongZeroWord P (tailOL k L) → HasLongZeroWord P ((.O,d)::L) := by
  cases k <;> simp [tailOL,oHasLong]

private theorem tailZHasLong (k d : Nat) (L : List (TokL × Nat)) (hk : k≤d) :
    HasLongZeroWord P (tailZL k L) → HasLongZeroWord P ((.Z,d)::L) := by
  rcases k with _ | _ | k
  · exact Or.inr
  · exact fun h => Or.inr ((z1HasLong _).mp h)
  · cases d with
    | zero => omega
    | succ d => exact id

private theorem pushZOneLongBirth (L : List (TokL × Nat))
    (h : HasLongZeroWord P (pushZ1L L)) :
    HasLongZeroWord P L ∨ ∃ T, L=(.Z,0)::T ∧ WordRunMatch P T := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · exact h.elim
  cases t with
  | W => exact Or.inl ((z1HasLong _).mp h)
  | Z =>
    cases k with
    | zero =>
      rcases h with hit | h
      · exact Or.inr ⟨L,rfl,hit⟩
      · exact Or.inl (Or.inr h)
    | succ k => exact Or.inl h
  | O =>
    left
    rcases k with _ | _ | k
    · exact (z1HasLong _).mp h
    · exact (oHasLong _ _).mpr (pushWHasLong 1 _ h)
    · exact (oHasLong _ _).mpr ((oHasLong _ _).mp ((wHasLong _ _).mp h))

private theorem pushZManyLongBirth (d : Nat) (L : List (TokL × Nat))
    (hn : ¬ OTop L) (h : HasLongZeroWord P (pushZL (d+2) L)) :
    HasLongZeroWord P L ∨ (∃ T, L=(.Z,0)::T ∧ WordRunMatch P T) ∨ WordRunMatch P L := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · exact h.elim
  cases t with
  | O => exact (hn ⟨k,L,rfl⟩).elim
  | W =>
    change WordRunMatch P ((.W,k)::L) ∨ HasLongZeroWord P ((.W,k)::L) at h
    exact h.elim (fun h => Or.inr (Or.inr h)) Or.inl
  | Z =>
    cases k with
    | zero =>
      change WordRunMatch P L ∨ HasLongZeroWord P L at h
      exact h.elim (fun h => Or.inr (Or.inl ⟨L,rfl,h⟩)) (fun h => Or.inl (Or.inr h))
    | succ k =>
      change WordRunMatch P L ∨ HasLongZeroWord P L at h
      exact Or.inl h

/-- All the writes which may make a *new* Z≥2/W/O factor. The parameter
retains any desired count condition on the W and O parts. -/
inductive LongZeroWordBirthFor (P : Nat → Nat → Prop) : Config → Prop
  | bWord (L Rt) (n : Nat) : WordRunMatch P L →
      LongZeroWordBirthFor P ⟨.mBR,L,(.O,n+1)::Rt⟩
  | bZero (L Rt) (n : Nat) : WordRunMatch P L →
      LongZeroWordBirthFor P ⟨.mBR,(.Z,0)::L,(.O,n)::Rt⟩
  | eTwoZero (L R) : WordRunMatch P L →
      LongZeroWordBirthFor P ⟨.mEL,(.O,1)::(.Z,0)::L,R⟩

private theorem bZWriteLongSource (L : List (TokL × Nat)) (d : Nat) (Rt : List (TokR × Nat))
    (hb : ¬ BadBZeroWrite ⟨.mBR,L,(.O,d)::Rt⟩)
    (h : HasLongZeroWord P (pushZL (d+1) L)) :
    HasLongZeroWord P L ∨ LongZeroWordBirthFor P ⟨.mBR,L,(.O,d)::Rt⟩ := by
  cases d with
  | zero =>
    rcases pushZOneLongBirth L h with hprev | ⟨T,he,hmatch⟩
    · exact Or.inl hprev
    · subst L
      exact Or.inr (.bZero T Rt 0 hmatch)
  | succ d =>
    have hn : ¬ OTop L := fun ho => hb ⟨rfl,ho,_,_,rfl⟩
    rcases pushZManyLongBirth d L hn h with hprev | ⟨T,he,hmatch⟩ | h
    · exact Or.inl hprev
    · subst L
      exact Or.inr (.bZero T Rt (d+1) hmatch)
    · exact Or.inr (.bWord L Rt d h)

private theorem aShortZCannotBirth (L : List (TokL × Nat)) (ha : OTop L)
    (h : HasLongZeroWord P (pushZ1L (pushOL 1 L))) : HasLongZeroWord P L := by
  rcases pushZOneLongBirth _ h with h | ⟨T,he,h⟩
  · exact pushOHasLong _ _ h
  · obtain ⟨k,S,hs⟩ := ha
    subst L
    simp [pushOL] at he

private theorem eTailLongBirth (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : HasLongZeroWord P (pushZ1L (tailOL d L))) :
    HasLongZeroWord P ((.O,d+1)::L) ∨ LongZeroWordBirthFor P ⟨.mEL,(.O,d+1)::L,R⟩ := by
  rcases pushZOneLongBirth _ h with h | ⟨T,he,h⟩
  · exact Or.inl (tailOHasLong _ _ _ h)
  · cases d with
    | zero =>
      change L = _ at he
      subst L
      exact Or.inr (.eTwoZero T R ‹WordRunMatch P T›)
    | succ d => simp [tailOL] at he

theorem oneStepLongZeroWordBirthFor (s t : Config)
    (ha : s.mode = .mAR → OTop s.L)
    (hc : s.mode = .mCL → ¬ ZeroLeft s.L ∧ ¬ ThreeOrMore s.L)
    (hb : ¬ BadBZeroWrite s)
    (hs : stepMacro s = some t) (ht : HasLongZeroWord P t.L) :
    HasLongZeroWord P s.L ∨ LongZeroWordBirthFor P s := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact ht
      | exact pushOHasLong 1 _ ht
      | exact aShortZCannotBirth _ (ha rfl) (pushWHasLong _ _ ht)
      | exact aShortZCannotBirth _ (ha rfl) (pushWHasLong _ _ (pushOHasLong 1 _ ht))
  | mBR =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl ht
      | exact bZWriteLongSource _ _ _ hb (pushOHasLong 1 _ ht)
      | exact bZWriteLongSource _ _ _ hb (pushOHasLong 2 _ ht)
      | (simp [HasLongZeroWord,LongZeroWordTop] at ht; done)
  | mCL =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact ((hc rfl).1 ⟨_,_,rfl⟩).elim
      | exact ((hc rfl).2 ⟨_,_,rfl⟩).elim
      | exact hasLongInTail _ _ ht
      | exact tailWHasLong _ _ _ (pushOHasLong 3 _ ht)
      | (simp [HasLongZeroWord,LongZeroWordTop] at ht; done)
  | mEL =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl ht
      | exact Or.inl (hasLongInTail _ _ ht)
      | exact Or.inl (hasLongInTail _ _ (hasLongInTail _ _ ht))
      | exact Or.inl (tailZHasLong _ _ _ (by omega) (pushOHasLong 1 _ ht))
      | exact Or.inl (hasLongInTail _ _ (tailZHasLong _ _ _ (by omega) (pushOHasLong 1 _ ht)))
      | exact eTailLongBirth _ _ _ (pushOHasLong 1 _ ht)
      | (simp [HasLongZeroWord,LongZeroWordTop] at ht; done)
  | mFL =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact hasLongInTail _ _ ht
      | exact hasLongInTail _ _ (tailZHasLong _ _ _ (by omega) (pushOHasLong 1 _ ht))
      | exact hasLongInTail _ _ (tailWHasLong _ _ _ (pushOHasLong 3 _ ht))
      | (simp [HasLongZeroWord,LongZeroWordTop] at ht; done)

private theorem hasLongPushO (k : Nat) (L : List (TokL × Nat)) :
    HasLongZeroWord P L → HasLongZeroWord P (pushOL k L) := by
  cases k with
  | zero => exact id
  | succ k =>
    rcases L with _ | ⟨⟨t,j⟩,L⟩
    · exact (oHasLong _ _).mpr
    cases t with
    | O => exact ((oHasLong _ _).trans (oHasLong _ _).symm).mpr
    | W => exact (oHasLong _ _).mpr
    | Z => exact (oHasLong _ _).mpr

private theorem bZWordBirthRun (d : Nat) (Rt : List (TokR × Nat)) (L : List (TokL × Nat))
    (t : Config) (h : HasLongZeroWord P (pushZL (d+1) L))
    (hs : stepMacro ⟨.mBR,L,(.O,d)::Rt⟩ = some t) : HasLongZeroWord P t.L := by
  have hn : L ≠ [] := by rintro rfl; cases d <;> exact h.elim
  macro_cases hs into t
  all_goals first
    | exact hasLongPushO 1 _ h
    | exact hasLongPushO 2 _ h
    | exact (hn rfl).elim

theorem longZeroWordBirthMakesFactor (s t : Config) (h : LongZeroWordBirthFor P s)
    (hs : stepMacro s = some t) : HasLongZeroWord P t.L := by
  cases h with
  | bWord L Rt d hw =>
    rcases L with _ | ⟨⟨tag,k⟩,L⟩
    · exact hw.elim
    cases tag with
    | O => exact hw.elim
    | Z => exact hw.elim
    | W =>
      exact bZWordBirthRun (d+1) Rt ((.W,k)::L) t (Or.inl hw) hs
  | bZero L Rt d hw =>
    cases d with
    | zero => exact bZWordBirthRun 0 Rt ((.Z,0)::L) t (Or.inl hw) hs
    | succ d => exact bZWordBirthRun (d+1) Rt ((.Z,0)::L) t (Or.inl hw) hs
  | eTwoZero L R hw =>
    simp only [stepMacro,Option.some.injEq] at hs
    subst t
    exact hasLongPushO 1 ((.Z,1)::L) (Or.inl hw)

private theorem beforeLongWordFactor {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hf : HasLongZeroWord P s.L) :
    ∃ i < n, ∃ t, MacroAt i t ∧ LongZeroWordBirthFor P t := by
  induction h with
  | root => exact ((oHasLong _ _).mp hf).elim
  | @next k u v hu hs ih =>
    have hr := macroAtReach hu
    rcases oneStepLongZeroWordBirthFor u v (aLeftFromRoot _ hr)
      (fun hm => ⟨cNoZeroLeftFromRoot _ hr canonical guarded hm,cNoLongLeftFromRoot _ hr canonical guarded hm⟩)
      (root_not_bad_b_zero_write _ hr canonical guarded) hs hf with h | h
    · obtain ⟨i,hi,t,ht,hb⟩ := ih h
      exact ⟨i,by omega,t,ht,hb⟩
    · exact ⟨k,by omega,u,hu,h⟩

theorem longZeroWordBirthIff
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    (∃ s, MacroReach s ∧ HasLongZeroWord P s.L) ↔
      (∃ u, MacroReach u ∧ LongZeroWordBirthFor P u) := by
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨n,hn⟩ := macroReachAt hs
    obtain ⟨i,_,u,hu,hb⟩ := beforeLongWordFactor hn canonical guarded h
    exact ⟨u,macroAtReach hu,hb⟩
  · rintro ⟨u,hu,h⟩
    rcases hs : stepMacro u with _ | t
    · have hF := noneOnlyF u (canonical u hu).1 (canonical u hu).2 hs
      cases h <;> cases hF
    · exact ⟨t,.next hu hs,longZeroWordBirthMakesFactor u t h hs⟩

end LongZeroWord
#print axioms oneStepLongZeroWordBirthFor
#print axioms longZeroWordBirthIff

/-- E's stripping skeleton, parameterized by the endpoint language. -/
inductive EPeelsTo (Q : List (TokL × Nat) → Prop) : List (TokL × Nat) → Prop
  | now {L} : Q L → EPeelsTo Q L
  | stripW {L} (j : Nat) : EPeelsTo Q L → EPeelsTo Q ((.W,j)::L)
  | stripOneW {L} (j : Nat) : EPeelsTo Q L → EPeelsTo Q ((.O,0)::(.W,j)::L)

def CSweepTo (Q : List (TokL × Nat) → Prop) (s : Config) : Prop :=
  s.mode = .mCL ∧ ∃ L, s.L = (.O,1)::L ∧ EPeelsTo Q L

private theorem peelingExposes {Q : List (TokL × Nat) → Prop} {L}
    (h : EPeelsTo Q L) (R : List (TokR × Nat)) (hr : MacroReach ⟨.mEL,L,R⟩) :
    ∃ t, MacroReach t ∧ t.mode = .mEL ∧ Q t.L := by
  induction h generalizing R with
  | now h => exact ⟨_,hr,rfl,h⟩
  | stripW j _ ih => exact ih (pushWR (j+1) R) (.next hr rfl)
  | stripOneW j _ ih => exact ih (pushWR (j+1) (pushZ1R R)) (.next hr rfl)

private theorem cSweepHasEndpoint {Q : List (TokL × Nat) → Prop} (s : Config)
    (hr : MacroReach s) (h : CSweepTo Q s) :
    ∃ t, MacroReach t ∧ t.mode = .mEL ∧ Q t.L := by
  rcases s with ⟨mode,Left,R⟩
  obtain ⟨hm,L,he,hd⟩ := h
  change mode = .mCL at hm
  change Left = _ at he
  subst mode Left
  exact peelingExposes hd (pushZ1R (pushOR 1 R)) (.next hr rfl)

/-- All reachable E endpoints of a left-only language come from the C2
stripping pass. The theorem does not require the shortness or right language
invariant, and works for any left-stack property. -/
theorem eEndpointEarlierCSweep {Q : List (TokL × Nat) → Prop} {n : Nat} {s : Config}
    (h : MacroAt n s) (hm : s.mode = .mEL) (hd : EPeelsTo Q s.L)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    ∃ i < n, ∃ t, MacroAt i t ∧ CSweepTo Q t := by
  induction h with
  | root => cases hm
  | @next k s t hp hs ih =>
    have hn := cNoLongLeftFromRoot s (macroAtReach hp) canonical guarded
    rcases s with ⟨m,L,R⟩
    cases m with
    | mAR => macro_cases hs into t <;> contradiction
    | mBR => macro_cases hs into t <;> contradiction
    | mCL =>
      macro_cases hs into t <;> try contradiction
      all_goals first
        | exact ⟨k,by omega,_,hp,rfl,_,rfl,hd⟩
        | exact (hn rfl ⟨0,_,rfl⟩).elim
    | mEL =>
      macro_cases hs into t <;> try contradiction
      all_goals
        have hprev := ih rfl (by first | exact .stripW _ hd | exact .stripOneW _ hd)
        obtain ⟨i,hi,t,ht,hQ⟩ := hprev
        exact ⟨i,by omega,t,ht,hQ⟩
    | mFL => macro_cases hs into t <;> contradiction

theorem eEndpointIffCSweep {Q : List (TokL × Nat) → Prop}
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    (∃ s, MacroReach s ∧ s.mode = .mEL ∧ Q s.L) ↔
      (∃ t, MacroReach t ∧ CSweepTo Q t) := by
  constructor
  · rintro ⟨s,hs,hm,hQ⟩
    obtain ⟨n,hs⟩ := macroReachAt hs
    obtain ⟨i,_,t,ht,hT⟩ := eEndpointEarlierCSweep hs hm (.now hQ) canonical guarded
    exact ⟨t,macroAtReach ht,hT⟩
  · rintro ⟨t,ht,hT⟩
    exact cSweepHasEndpoint t ht hT

def ETwoLongWordPayload (P : Nat → Nat → Prop) : List (TokL × Nat) → Prop
  | (.O,1)::(.Z,0)::L => WordRunMatch P L
  | _ => False

theorem eTwoLongWordIffCSweep (P : Nat → Nat → Prop)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    (∃ s, MacroReach s ∧ s.mode = .mEL ∧ ETwoLongWordPayload P s.L) ↔
      (∃ t, MacroReach t ∧ CSweepTo (ETwoLongWordPayload P) t) :=
  eEndpointIffCSweep canonical guarded

#print axioms eEndpointIffCSweep
#print axioms eTwoLongWordIffCSweep

theorem bZeroHeadHasEarlierCPop {n : Nat} {s : Config} (h : MacroAt n s)
    (hm : s.mode = .mBR) (k : Nat) (L' : List (TokL × Nat)) (hl : s.L = (.Z,k)::L') :
    ∃ i < n, ∃ t, MacroAt i t ∧ t.mode = .mCL ∧ t.L = (.O,0)::(.Z,k)::L' := by
  cases h with
  | root => simp [macroRoot] at hl
  | @next i t s ht hs =>
    have hz : ZeroLeft s.L := ⟨k,L',hl⟩
    have ha := aLeftFromRoot t (macroAtReach ht)
    rcases t with ⟨m,L,R⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (oNotZero _ (oPushPositive 0 _) hz).elim
        | exact (aWordLeftNonZ _ _ (ha rfl) hz).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (obtain ⟨T,he⟩ := twoAfterZero _ _
           change ZeroLeft (pushOL 2 (pushZL (_+1) _)) at hz
           rw [he] at hz
           simp [ZeroLeft] at hz)
        | (simp [ZeroLeft] at hz)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      exact ⟨i,by omega,_,ht,rfl,congrArg (fun T => (.O,0)::T) hl⟩
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (oNotZero _ (oPushPositive 0 _) hz).elim
        | exact (oNotZero _ (oPushPositive 2 _) hz).elim
        | (simp [ZeroLeft] at hz)

abbrev EvenOddRuns : Nat → Nat → Prop := fun w j => w%2=1 ∧ j%2=0

private theorem wOddIncoming (m w j : Nat) (L T : List (TokL × Nat))
    (hv : validSideL ((.O,0)::L)=true)
    (hl : pushWL (2*m) (pushWL 1 L) = (.W,w)::(.O,j)::T) (hw : w%2=1) :
    ∃ v, v%2=0 ∧ L=(.W,v)::(.O,j)::T := by
  rcases L with _ | ⟨⟨t,a⟩,L⟩
  · change pushWL (2*m) [(TokL.W,0)] = _ at hl
    cases hm : 2*m <;> simp [hm,pushWL] at hl
  cases t with
  | O => exact (adjacentL _ _ _ hv).elim
  | Z =>
    cases m <;> simp [pushWL,Nat.mul_succ,Nat.add_assoc] at hl
  | W =>
    have he : pushWL (2*m) (pushWL 1 ((.W,a)::L)) = (.W,a+1+2*m)::L := by
      cases m with
      | zero => simp [pushWL]
      | succ m => simp [pushWL,Nat.mul_succ]; omega
    rw [he] at hl
    have hn := (Prod.mk.inj (List.cons.inj hl).1).2
    exact ⟨a,by omega,(congrArg (fun S => (.W,a)::S) (List.cons.inj hl).2)⟩

/-- Predecessor of a B head with even word count, odd ones count and long right:
either C pops O1, or both word counts were odd in the preceding A sweep. -/
inductive BLongRightEvenWordSource : Config → Prop
  | cPop (L R) : WordRunMatch EvenOddRuns L →
      BLongRightEvenWordSource ⟨.mCL,(.O,0)::L,R⟩
  | aBothOdd (v d j k : Nat) (L R) : v%2=0 → d%2=0 → j%2=0 →
      BLongRightEvenWordSource ⟨.mAR,(.O,0)::(.W,v)::(.O,j)::L,(.W,d)::(.O,k)::R⟩

theorem bLongRightEvenWordFromPredecessor (s t : Config)
    (hv : validSideL s.L = true)
    (ha : s.mode = .mAR → OTop s.L)
    (haR : s.mode = .mAR → (∃ n L, s.L = (.O,n+1)::L) → StartsO s.R)
    (hs : stepMacro s = some t) (hm : t.mode = .mBR)
    (w j n : Nat) (L' : List (TokL × Nat)) (R' : List (TokR × Nat))
    (hl : t.L = (.W,w)::(.O,j)::L') (hr : t.R = (.O,n+1)::R')
    (hw : w%2=1) (hj : j%2=0) :
    BLongRightEvenWordSource s := by
  rcases s with ⟨q,L,R⟩
  have hwL : WordLeft t.L := ⟨_,_,hl⟩
  cases q with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (oNotWord _ (oPushPositive 0 _) hwL).elim
      | (rename_i _ d Rt hh
         obtain ⟨e,T,he⟩ := ha rfl
         cases e with
         | succ e =>
           obtain ⟨k,S,hR⟩ := haR rfl ⟨e,T,he⟩
           cases hR
         | zero =>
           change L = _ at he
           subst L
           change pushWL (2*(d/2)) (pushWL 1 T) = _ at hl
           obtain ⟨v,hv',rfl⟩ := wOddIncoming _ _ _ _ _ hv hl hw
           rcases Rt with _ | ⟨⟨tag,k⟩,Rt⟩
           · simp [pushOR] at hr
           cases tag with
           | Z => simp [pushOR] at hr
           | W => simp [pushOR] at hr
           | O =>
             have hh' : d%2=0 := by simpa using hh
             exact .aBothOdd v d j k L' Rt hv' hh' hj)
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (exfalso
         obtain ⟨Lt,he⟩ := twoAfterZero _ _
         change WordLeft (pushOL 2 (pushZL (_+1) _)) at hwL
         rw [he] at hwL
         simp [WordLeft] at hwL)
      | (simp at hl)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    dsimp only at hl
    rw [hl]
    exact .cPop _ _ ⟨hw,hj⟩
  | mEL => macro_cases hs into t <;> contradiction
  | mFL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (oNotWord _ (oPushPositive 0 _) hwL).elim
      | exact (oNotWord _ (oPushPositive 2 _) hwL).elim
      | (simp [WordLeft] at hwL)

#print axioms bZeroHeadHasEarlierCPop
#print axioms bLongRightEvenWordFromPredecessor

private theorem cOneTailFromE (s t : Config) (L : List (TokL × Nat))
    (ha : s.mode = .mAR → OTop s.L)
    (hb : s.mode = .mBR → s.L = (.O,0)::L → StartsO s.R)
    (hc : s.mode = .mCL → ¬ ThreeOrMore s.L)
    (hs : stepMacro s = some t) (hm : t.mode = .mCL) (hl : t.L = (.O,0)::L) :
    s.mode = .mEL ∧ (s.L=(.Z,0)::(.O,0)::L ∨ s.L=(.O,0)::(.Z,0)::(.O,0)::L) := by
  rcases s with ⟨m,S,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    dsimp only at hl
    obtain ⟨n,Lt,he⟩ := pushOneOnO_count _ (ha rfl)
    rw [he] at hl
    simp at hl
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (twoAfterZeroNotSingle _ _ _ hl).elim
      | (obtain ⟨n,Rt,he⟩ := hb rfl hl
         cases he)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals exact (hc rfl ⟨0,_,rfl⟩).elim
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (simp at hl; done)
      | (dsimp only at hl
         rw [hl]
         first | exact ⟨rfl,Or.inl rfl⟩ | exact ⟨rfl,Or.inr rfl⟩)
  | mFL => macro_cases hs into t <;> contradiction

theorem cOneTailHasEarlierE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mCL) (L : List (TokL × Nat)) (hl : s.L = (.O,0)::L) (hne : L ≠ []) :
    ∃ i < n, ∃ t, MacroAt i t ∧ t.mode = .mEL ∧
      (t.L=(.Z,0)::(.O,0)::L ∨ t.L=(.O,0)::(.Z,0)::(.O,0)::L) := by
  cases h with
  | root => cases hm
  | @next k t s ht hs =>
    have hr := macroAtReach ht
    obtain ⟨he,hL⟩ := cOneTailFromE t s L (aLeftFromRoot _ hr)
      (fun hm hL => bOneWithTailFromRoot _ L hr canonical hm hL hne)
      (cNoLongLeftFromRoot _ hr canonical guarded) hs hm hl
    exact ⟨k,by omega,_,ht,he,hL⟩

/-- Exact E payloads that can generate a Zlong / W_even / O_odd stack factor. -/
def EEvenWordGrowth (L : List (TokL × Nat)) : Prop :=
  ETwoLongWordPayload EvenOddRuns L ∨
    ∃ T, (WordRunMatch EvenOddRuns T ∨ ∃ U, T=(.Z,0)::U ∧ WordRunMatch EvenOddRuns U) ∧
      (L=(.Z,0)::(.O,0)::T ∨ L=(.O,0)::(.Z,0)::(.O,0)::T)

inductive ABothOddSweep : Config → Prop
  | shape (v d j k : Nat) (L R) : v%2=0 → d%2=0 → j%2=0 →
      ABothOddSweep ⟨.mAR,(.O,0)::(.W,v)::(.O,j)::L,(.W,d)::(.O,k)::R⟩

theorem evenWordGrowthNeedsEarlierFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hf : HasLongZeroWord EvenOddRuns s.L) :
    ∃ i < n, ∃ t, MacroAt i t ∧ (ABothOddSweep t ∨ CSweepTo EEvenWordGrowth t) := by
  obtain ⟨j,hj,u,hu,hbirth⟩ := beforeLongWordFactor h canonical guarded hf
  have fromC : ∀ {k c}, k<n → MacroAt k c → c.mode = .mCL → ∀ T, c.L=(.O,0)::T →
      (WordRunMatch EvenOddRuns T ∨ ∃ U, T=(.Z,0)::U ∧ WordRunMatch EvenOddRuns U) →
      ∃ i < n, ∃ t, MacroAt i t ∧ (ABothOddSweep t ∨ CSweepTo EEvenWordGrowth t) := by
    intro k c hk hc hmode T hL hp
    have hne : T ≠ [] := by
      intro h; subst T
      rcases hp with hx | ⟨U,he,hx⟩ <;> contradiction
    obtain ⟨l,hl,e,he,hem,heL⟩ := cOneTailHasEarlierE hc canonical guarded hmode T hL hne
    obtain ⟨i,hi,t,ht,hT⟩ := eEndpointEarlierCSweep he hem
      (.now (show EEvenWordGrowth e.L from Or.inr ⟨T,hp,heL⟩)) canonical guarded
    exact ⟨i,by omega,t,ht,Or.inr hT⟩
  cases hbirth with
  | eTwoZero L R hw =>
    obtain ⟨i,hi,t,ht,hT⟩ := eEndpointEarlierCSweep hu rfl
      (.now (show EEvenWordGrowth _ from Or.inl (show ETwoLongWordPayload EvenOddRuns _ from hw)))
      canonical guarded
    exact ⟨i,by omega,t,ht,Or.inr hT⟩
  | bZero L Rt j' hw =>
    obtain ⟨i,hi,t,ht,hm,hl⟩ := bZeroHeadHasEarlierCPop hu rfl 0 L rfl
    exact fromC (by omega) ht hm _ hl (Or.inr ⟨L,rfl,hw⟩)
  | bWord L Rt j' hw =>
    have hshape : ∃ w j T, L=(.W,w)::(.O,j)::T ∧ EvenOddRuns w j := by
      rcases L with _ | ⟨⟨t,a⟩,L⟩
      · exact hw.elim
      cases t with
      | O => exact hw.elim
      | Z => exact hw.elim
      | W =>
        obtain ⟨j,T,rfl,hW⟩ := matchAfterW EvenOddRuns a L hw
        exact ⟨a,j,T,rfl,hW⟩
    obtain ⟨w,j,T,rfl,hW⟩ := hshape
    cases hu with
    | @next k p _ hp hs =>
      have hr := macroAtReach hp
      have hh := bLongRightEvenWordFromPredecessor p _ (canonical _ hr).1 (aLeftFromRoot _ hr)
        (aAtLeastTwoHasRightOFromRoot _ hr guarded) hs rfl _ _ j' _ Rt rfl rfl hW.1 hW.2
      cases hh with
      | cPop T R hpW => exact fromC (by omega) hp rfl T rfl (Or.inl hpW)
      | aBothOdd v d j k L R hv hd hj => exact ⟨_,by omega,_,hp,Or.inl (.shape v d j k L R hv hd hj)⟩

#print axioms evenWordGrowthNeedsEarlierFrontier

private theorem aBothOddSweepReachesGrowth (s : Config) (h : ABothOddSweep s)
    (hs : MacroReach s) : ∃ t, MacroReach t ∧ LongZeroWordBirthFor EvenOddRuns t := by
  cases h with
  | shape v d j k L R hv hd hj =>
    let b : Config := ⟨.mBR,(.W,v+1+2*(d/2))::(.O,j)::L,(.O,k+1)::R⟩
    have hstep : stepMacro ⟨.mAR,(.O,0)::(.W,v)::(.O,j)::L,(.W,d)::(.O,k)::R⟩ = some b := by
      have hh : (d%2 == 0) = true := by simpa using hd
      simp only [stepMacro,hh,ite_true]
      have hW : pushWL (2*(d/2)) (pushZ1L (pushOL 1 ((.O,0)::(.W,v)::(.O,j)::L))) =
          (.W,v+1+2*(d/2))::(.O,j)::L := by
        change pushWL (2*(d/2)) ((.W,v+1)::(.O,j)::L) = _
        generalize d/2=k'
        cases k' with
        | zero => simp [pushWL]
        | succ k' => simp [pushWL,Nat.mul_succ]; omega
      rw [hW]
      rfl
    refine ⟨b,.next hs hstep,.bWord _ R k ?_⟩
    change (v+1+2*(d/2))%2=1 ∧ j%2=0
    exact ⟨by omega,hj⟩

private theorem cPopReachesEvenGrowth (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : WordRunMatch EvenOddRuns T ∨ ∃ U, T=(.Z,0)::U ∧ WordRunMatch EvenOddRuns U)
    (hc : MacroReach ⟨.mCL,(.O,0)::T,pushOR 1 R⟩) :
    ∃ t, MacroReach t ∧ LongZeroWordBirthFor EvenOddRuns t := by
  obtain ⟨d,Rt,hR⟩ := startsO_pushOne R
  rw [hR] at hc
  let b : Config := ⟨.mBR,T,(.O,d+1)::Rt⟩
  have hb : MacroReach b := .next hc rfl
  rcases h with hw | ⟨U,rfl,hw⟩
  · exact ⟨b,hb,.bWord _ Rt d hw⟩
  · exact ⟨b,hb,.bZero U Rt (d+1) hw⟩

private theorem eEvenWordGrowthReaches (s : Config) (hr : MacroReach s)
    (hm : s.mode = .mEL) (h : EEvenWordGrowth s.L) :
    ∃ t, MacroReach t ∧ LongZeroWordBirthFor EvenOddRuns t := by
  rcases s with ⟨m,L,R⟩
  change m = .mEL at hm
  subst m
  rcases h with h | ⟨T,hw,heq⟩
  · rcases L with _ | ⟨⟨t,j⟩,L⟩
    · exact h.elim
    cases t with
    | Z => exact h.elim
    | W => exact h.elim
    | O =>
      rcases j with _ | _ | j
      · exact h.elim
      · rcases L with _ | ⟨⟨t,k⟩,L⟩
        · exact h.elim
        cases t with
        | O => exact h.elim
        | W => exact h.elim
        | Z =>
          cases k with
          | zero => exact ⟨_,hr,.eTwoZero L R h⟩
          | succ k => exact h.elim
      · exact h.elim
  · change L=(.Z,0)::(.O,0)::T ∨ L=(.O,0)::(.Z,0)::(.O,0)::T at heq
    rcases heq with rfl | rfl
    · exact cPopReachesEvenGrowth T R hw (.next hr rfl)
    · exact cPopReachesEvenGrowth T (pushZ1R R) hw (.next hr rfl)

/-- Exact coupled blank-root frontier of the even-word supporting factor.
This does not claim either frontier is unreachable. -/
theorem evenWordGrowthIffFrontier
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    (∃ s, MacroReach s ∧ HasLongZeroWord EvenOddRuns s.L) ↔
      (∃ u, MacroReach u ∧ (ABothOddSweep u ∨ CSweepTo EEvenWordGrowth u)) := by
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨n,hs⟩ := macroReachAt hs
    obtain ⟨i,_,u,hu,h⟩ := evenWordGrowthNeedsEarlierFrontier hs canonical guarded h
    exact ⟨u,macroAtReach hu,h⟩
  · rintro ⟨u,hu,h⟩
    apply (longZeroWordBirthIff canonical guarded).mpr
    rcases h with ha | hc
    · exact aBothOddSweepReachesGrowth u ha hu
    · obtain ⟨t,ht,hm,hq⟩ := cSweepHasEndpoint u hu hc
      exact eEvenWordGrowthReaches t ht hm hq

#print axioms evenWordGrowthIffFrontier

def EThreeOddPayload (L : List (TokL × Nat)) : Prop :=
  ∃ j T, j%2=0 ∧ (L=(.Z,0)::(.W,2)::(.O,j)::T ∨
    L=(.O,0)::(.Z,0)::(.W,2)::(.O,j)::T)

/-- On the scoped short prefix, an F-created W1/O_odd forces one of three
earlier aligned frontier states, rather than an arbitrary buried factor. -/
theorem shortFWordOneOddNeedsEarlierFrontier {n : Nat} {s t : Config}
    (h : MacroAt n s) (hs : stepMacro s = some t)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hpair : ∀ i < n, ∀ u, MacroAt i u → ¬ HasPairObstruction u.L)
    (hword : ∀ i < n, ∀ u, MacroAt i u → ¬ HasWideZeroWord u.L)
    (he : ∀ i < n, ∀ u, MacroAt i u → u.mode = .mEL →
      ∀ a L, u.L = a::L → ¬ HasWordRunMatch OneOddSelector L)
    (hm : s.mode = .mFL)
    (hscope : ∀ a b L, s.L = a::b::L → ¬ HasWordRunMatch OneOddSelector L)
    (hfound : HasWordRunMatch OneOddSelector t.L) :
    ∃ i < n, ∃ u, MacroAt i u ∧
      (ABothOddSweep u ∨ CSweepTo EEvenWordGrowth u ∨ CSweepTo EThreeOddPayload u) := by
  obtain ⟨i,hi,u,hu,hE⟩ :=
    shortFWordOneOddNeedsEarlierEvenOrThree h hs canonical guarded ho hpair hword he hm hscope hfound
  rcases hE with h3 | h2
  · have hm : u.mode = .mEL := by cases h3 <;> rfl
    have hp : EThreeOddPayload u.L := by
      cases h3 with
      | zero j L R hj => exact ⟨j,L,hj,Or.inl rfl⟩
      | oneZero j L R hj => exact ⟨j,L,hj,Or.inr rfl⟩
    obtain ⟨k,hk,z,hz,hz'⟩ := eEndpointEarlierCSweep hu hm (.now hp) canonical guarded
    exact ⟨k,by omega,z,hz,Or.inr (Or.inr hz')⟩
  · obtain ⟨hm,L,⟨j,T,hj,rfl⟩,hL⟩ := h2
    have hW : HasLongZeroWord EvenOddRuns ((.Z,1)::(.W,1)::(.O,j)::T) :=
      Or.inl ⟨rfl,hj⟩
    have hf : HasLongZeroWord EvenOddRuns u.L := by
      rcases hL with hL | hL
      · rwa [hL]
      · rw [hL]; exact Or.inr hW
    obtain ⟨k,hk,z,hz,hz'⟩ := evenWordGrowthNeedsEarlierFrontier hu canonical guarded hf
    exact ⟨k,by omega,z,hz,hz'.imp_right Or.inl⟩

#print axioms shortFWordOneOddNeedsEarlierFrontier

private theorem eBareWRightInverse (k w j : Nat) (R Rt : List (TokR × Nat))
    (hW : WTop R) (he : pushWR (k+1) R = (.W,w)::(.O,j)::Rt) :
    ∃ d, R=(.W,d)::(.O,j)::Rt ∧ w=d+k+1 := by
  obtain ⟨d,T,rfl⟩ := hW
  change (TokR.W,d+k+1)::T = _ at he
  exact ⟨d,congrArg (fun T => (.W,d)::T) (List.cons.inj he).2,
    ((Prod.mk.inj (List.cons.inj he).1).2).symm⟩

private theorem eResetNotWordOverOne (R Rt : List (TokR × Nat)) (k w j : Nat)
    (hW : WTop R) (he : pushWR (k+1) (pushZ1R R) = (.W,w)::(.O,j)::Rt) : False := by
  obtain ⟨d,T,rfl⟩ := hW
  simp [pushWR,pushZ1R] at he

private theorem adjacentWordL (k j : Nat) (L : List (TokL × Nat))
    (h : validSideL ((.W,k)::(.W,j)::L)=true) : False := by
  simp [validSideL] at h

/-- An E configuration with both its left head and the next right record
beginning in specified tokens. The right W/O adjacency cannot cross a reset. -/
private theorem eOneOverWordComesFromBare {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mEL) (j w v : Nat) (L : List (TokL × Nat)) (Rt : List (TokR × Nat))
    (hl : s.L=(.O,j)::L) (hr : s.R=(.W,w)::(.O,v)::Rt) :
    ∃ i k d, i+1=n ∧ w=d+k+1 ∧ MacroAt i ⟨.mEL,(.W,k)::(.O,j)::L,(.W,d)::(.O,v)::Rt⟩ := by
  cases h with
  | root => cases hm
  | @next i t s ht hs =>
    have hreach := macroAtReach ht
    have hc := cNoLongLeftFromRoot t hreach canonical guarded
    have hv := (canonical t hreach).1
    have hw := eRightFromRoot t hreach guarded
    rcases t with ⟨m,T,R⟩
    cases m with
    | mAR => macro_cases hs into s <;> contradiction
    | mBR => macro_cases hs into s <;> contradiction
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hc rfl ⟨0,_,rfl⟩).elim
        | (dsimp only at hl
           rw [hl] at hv
           exact (adjacentL _ _ _ hv).elim)
    | mEL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (eResetNotWordOverOne _ _ _ _ _ (hw rfl) hr).elim
        | (rename_i _ k T
           obtain ⟨d,he,hd⟩ := eBareWRightInverse k w v R Rt (hw rfl) hr
           change T = _ at hl
           rw [hl,he] at ht
           exact ⟨i,k,d,rfl,hd,ht⟩)
    | mFL => macro_cases hs into s <;> contradiction

private theorem eWordOverWordComesFromC {n : Nat} {k d v : Nat}
    {L : List (TokL × Nat)} {Rt : List (TokR × Nat)}
    (h : MacroAt n ⟨.mEL,(.W,k)::L,(.W,d)::(.O,v)::Rt⟩)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    ∃ i R, i+1=n ∧ MacroAt i ⟨.mCL,(.O,1)::(.W,k)::L,R⟩ ∧
      pushZ1R (pushOR 1 R) = (.W,d)::(.O,v)::Rt := by
  cases h with
  | @next i t s ht hs =>
    have hreach := macroAtReach ht
    have hc := cNoLongLeftFromRoot t hreach canonical guarded
    have hv := (canonical t hreach).1
    have hw := eRightFromRoot t hreach guarded
    let s : Config := ⟨.mEL,(.W,k)::L,(.W,d)::(.O,v)::Rt⟩
    have hm : s.mode = .mEL := rfl
    have hl : s.L = (.W,k)::L := rfl
    have hr : s.R = (.W,d)::(.O,v)::Rt := rfl
    change stepMacro t = some s at hs
    clear_value s
    rcases t with ⟨m,T,R⟩
    cases m with
    | mAR => macro_cases hs into s <;> contradiction
    | mBR => macro_cases hs into s <;> contradiction
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hc rfl ⟨0,_,rfl⟩).elim
        | (dsimp only at hl
           rw [hl] at ht
           exact ⟨i,R,rfl,ht,hr⟩)
    | mEL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (eResetNotWordOverOne _ _ _ _ _ (hw rfl) hr).elim
        | (dsimp only at hl
           rw [hl] at hv
           exact (adjacentWordL _ _ _ hv).elim)
    | mFL => macro_cases hs into s <;> contradiction

def CInitialWordRight (k : Nat) (R : List (TokR × Nat)) : Prop :=
  (∃ n Rt, R=(.O,n+1)::Rt ∧ k%2=1) ∨
    (∃ d v Rt, R=(.O,0)::(.W,d)::(.O,v)::Rt ∧ (d+k)%2=0)

private theorem cWordRightInverse (k d v : Nat) (R Rt : List (TokR × Nat))
    (ho : StartsO R) (hv : validSideR R=true)
    (hr : pushZ1R (pushOR 1 R) = (.W,d)::(.O,v)::Rt)
    (hp : (d+k+1)%2=0) :
    CInitialWordRight k R := by
  obtain ⟨n,S,rfl⟩ := ho
  cases n with
  | zero =>
    change pushWR 1 S = _ at hr
    rcases S with _ | ⟨⟨t,c⟩,S⟩
    · simp [pushWR] at hr
    cases t with
    | O => exact (adjacentR _ _ _ hv).elim
    | Z => simp [pushWR] at hr
    | W =>
      change (TokR.W,c+1)::S = _ at hr
      have hd := (Prod.mk.inj (List.cons.inj hr).1).2
      have ht := (List.cons.inj hr).2
      subst S
      exact Or.inr ⟨c,v,Rt,rfl,by omega⟩
  | succ n =>
    change (TokR.W,0)::(.O,n)::S = _ at hr
    have hd := (Prod.mk.inj (List.cons.inj hr).1).2
    exact Or.inl ⟨n,S,rfl,by omega⟩

/-- In a blank-reachable E with O-headed left and W_odd/O right,
there was exactly one bare strip since C. This uses all count values,
not a bound on the right-side sweep or a conditional short-run invariant. -/
theorem eOddWordRightNeedsOneBareStrip {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mEL) (j w v : Nat) (L : List (TokL × Nat)) (Rt : List (TokR × Nat))
    (hl : s.L=(.O,j)::L) (hr : s.R=(.W,w)::(.O,v)::Rt) (hw : w%2=0) :
    ∃ i k R, i+2=n ∧ MacroAt i ⟨.mCL,(.O,1)::(.W,k)::(.O,j)::L,R⟩ ∧
      CInitialWordRight k R := by
  obtain ⟨i,k,d,hi,hd,he⟩ := eOneOverWordComesFromBare h canonical guarded hm j w v L Rt hl hr
  obtain ⟨l,R,hl,hh,hR⟩ := eWordOverWordComesFromC he canonical guarded
  have hrch := macroAtReach hh
  have ho : StartsO R := cGuardRightO _ _ (guarded _ hrch)
  exact ⟨l,k,R,by omega,hh,cWordRightInverse k d v R Rt ho (canonical _ hrch).2 hR (by omega)⟩

#print axioms eOddWordRightNeedsOneBareStrip

inductive EWordBuildLeft : List (TokL × Nat) → Prop
  | four (L : List (TokL × Nat)) : WordRunMatch EvenOddRuns L → EWordBuildLeft ((.O,3)::L)
  | tall (j : Nat) (L : List (TokL × Nat)) : j%2=0 → EWordBuildLeft ((.O,j+4)::L)

private theorem addOneWordInverse (n w v : Nat) (L T : List (TokL × Nat))
    (hv : validSideL ((.O,n)::L)=true)
    (hl : pushWL 1 L = (.W,w)::(.O,v)::T) (hw : w%2=0) (ho : v%2=0) :
    WordRunMatch EvenOddRuns L := by
  rcases L with _ | ⟨⟨t,d⟩,L⟩
  · simp [pushWL] at hl
  cases t with
  | Z => simp [pushWL] at hl
  | O => exact (adjacentL _ _ _ hv).elim
  | W =>
    change (TokL.W,d+1)::L = _ at hl
    have hd := (Prod.mk.inj (List.cons.inj hl).1).2
    have hL := (List.cons.inj hl).2
    subst L
    exact ⟨by omega,ho⟩

private theorem eTailWordBuild (k w v : Nat) (L T : List (TokL × Nat))
    (hv : validSideL ((.O,k+1)::L)=true)
    (hl : pushOL 1 (pushZ1L (tailOL k L)) = (.O,0)::(.W,w)::(.O,v)::T)
    (hw : w%2=0) (ho : v%2=0) : EWordBuildLeft ((.O,k+1)::L) := by
  have he := pushOL1SingleExposes _ _ hl
  rcases k with _ | _ | _ | k
  · change pushZ1L L = _ at he
    rcases L with _ | ⟨⟨t,d⟩,L⟩
    · simp [pushZ1L] at he
    cases t with
    | O => exact (adjacentL _ _ _ hv).elim
    | W => simp [pushZ1L] at he
    | Z => simp [pushZ1L] at he
  · simp [pushZ1L,tailOL] at he
  · exact .four L (addOneWordInverse 3 w v L T hv he hw ho)
  · change (TokL.W,0)::(.O,k)::L = _ at he
    have h := (Prod.mk.inj (List.cons.inj (List.cons.inj he).2).1).2
    subst v
    exact .tall k L ho

private theorem eStepToBothOddSweep (s t : Config) (hm : s.mode = .mEL)
    (hv : validSideL s.L = true) (hs : stepMacro s = some t)
    (ht : ABothOddSweep t) : EWordBuildLeft s.L ∧ s.R=t.R := by
  rcases s with ⟨m,L,R⟩
  change m = .mEL at hm
  subst m
  have hA : t.mode = .mAR := by cases ht <;> rfl
  have hW : ∃ w v k d T Rt, t.L=(.O,0)::(.W,w)::(.O,v)::T ∧
      t.R=(.W,k)::(.O,d)::Rt ∧ w%2=0 ∧ v%2=0 := by
    cases ht with
    | shape w k v d T Rt hw hk hv => exact ⟨w,v,k,d,T,Rt,rfl,rfl,hw,hv⟩
  clear ht
  macro_cases hs into t <;> try contradiction
  all_goals first
    | (obtain ⟨w,v,k,d,T,Rt,hl,hr,hw,ho⟩ := hW
       obtain ⟨j,S,he⟩ := startsO_pushOne _
       dsimp only at hr
       rw [hr] at he
       cases he)
    | (obtain ⟨w,v,k,d,T,Rt,hl,hr,hw,ho⟩ := hW
       exact ⟨eTailWordBuild _ w v _ T hv hl hw ho,rfl⟩)

inductive CBuildsBothOddSweep : Config → Prop
  | fromTwo (k j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      EWordBuildLeft ((.O,j)::L) → CInitialWordRight k R →
      CBuildsBothOddSweep ⟨.mCL,(.O,1)::(.W,k)::(.O,j)::L,R⟩

/-- Exact three-macro pullback of the E route into the dangerous A sweep. -/
theorem eRouteToBothOddNeedsC {n : Nat} {s t : Config}
    (h : MacroAt n s) (hs : stepMacro s = some t)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mEL) (ht : ABothOddSweep t) :
    ∃ i u, i+2=n ∧ MacroAt i u ∧ CBuildsBothOddSweep u := by
  obtain ⟨hb,hR⟩ := eStepToBothOddSweep s t hm (canonical s (macroAtReach h)).1 hs ht
  have hr : ∃ w v Rt, s.R=(.W,w)::(.O,v)::Rt ∧ w%2=0 := by
    rw [hR]
    cases ht with
    | shape w d j k L R hh hd hj => exact ⟨d,k,R,rfl,hd⟩
  obtain ⟨w,v,Rt,hr,hw⟩ := hr
  have hl : ∃ j L, s.L=(.O,j)::L := by
    generalize he : s.L = l at hb
    cases hb with
    | four L h => exact ⟨3,L,rfl⟩
    | tall j L h => exact ⟨j+4,L,rfl⟩
  obtain ⟨j,L,hl⟩ := hl
  obtain ⟨i,k,R,hi,hC,hP⟩ := eOddWordRightNeedsOneBareStrip h canonical guarded hm j w v L Rt hl hr hw
  exact ⟨i,_,hi,hC,.fromTwo k j L R (hl ▸ hb) hP⟩

#print axioms eRouteToBothOddNeedsC

private theorem cWordRightForward (k : Nat) (R : List (TokR × Nat))
    (h : CInitialWordRight k R) :
    ∃ d v Rt, pushWR (k+1) (pushZ1R (pushOR 1 R)) = (.W,d)::(.O,v)::Rt ∧ d%2=0 := by
  rcases h with ⟨n,Rt,rfl,hk⟩ | ⟨d,v,Rt,rfl,hk⟩
  · refine ⟨k+1,n,Rt,?_,by omega⟩
    change (TokR.W,0+k+1)::(.O,n)::Rt = _
    simp
  · exact ⟨d+1+k+1,v,Rt,rfl,by omega⟩

private theorem eWordBuildGivesA (n d v : Nat) (L : List (TokL × Nat)) (Rt : List (TokR × Nat))
    (h : MacroAt n ⟨.mEL,L,(.W,d)::(.O,v)::Rt⟩) (hb : EWordBuildLeft L) (hd : d%2=0) :
    ∃ t, MacroAt (n+1) t ∧ ABothOddSweep t := by
  cases hb with
  | four L hW =>
    have hshape : ∃ w j T, L=(.W,w)::(.O,j)::T ∧ EvenOddRuns w j := by
      rcases L with _ | ⟨⟨t,a⟩,L⟩
      · exact hW.elim
      cases t with
      | O => exact hW.elim
      | Z => exact hW.elim
      | W =>
        obtain ⟨j,T,rfl,hMatch⟩ := matchAfterW EvenOddRuns a L hW
        exact ⟨a,j,T,rfl,hMatch⟩
    obtain ⟨w,j,T,rfl,hw,hj⟩ := hshape
    exact ⟨_,.next h rfl,.shape (w+1) d j v T Rt (by omega) hd hj⟩
  | tall k L hk => exact ⟨_,.next h rfl,.shape 0 d k v L Rt rfl hd hk⟩

/-- An eligible C state actually yields the dangerous A alignment after
exactly three macros; no claim that the C state is reachable is used here. -/
theorem cBuildsBothOddSweepForward {n : Nat} {s : Config} (h : MacroAt n s) (hc : CBuildsBothOddSweep s) :
    ∃ t, MacroAt (n+3) t ∧ ABothOddSweep t := by
  cases hc with
  | fromTwo k j L R hb hR =>
    obtain ⟨d,v,Rt,he,hd⟩ := cWordRightForward k R hR
    have h1 : MacroAt (n+1) ⟨.mEL,(.W,k)::(.O,j)::L,pushZ1R (pushOR 1 R)⟩ := .next h rfl
    have h2 : MacroAt (n+2) ⟨.mEL,(.O,j)::L,(.W,d)::(.O,v)::Rt⟩ := by
      rw [← he]
      exact .next h1 rfl
    exact eWordBuildGivesA (n+2) d v _ Rt h2 hb hd

#print axioms cBuildsBothOddSweepForward

inductive BWordBuildLeft : List (TokL × Nat) → Prop
  | two (L : List (TokL × Nat)) : WordRunMatch EvenOddRuns L → BWordBuildLeft ((.O,1)::L)
  | tall (j : Nat) (L : List (TokL × Nat)) : j%2=0 → BWordBuildLeft ((.O,j+2)::L)

private theorem pushZerosWordBuildLeft (d w v : Nat) (L T : List (TokL × Nat))
    (hv : validSideL L = true) (h : pushZL (d+1) L = (.W,w)::(.O,v)::T)
    (hw : w%2=0) (ho : v%2=0) : d=0 ∧ BWordBuildLeft L := by
  cases d with
  | succ d =>
    change (match pushZ1L L with | [] => [] | (TokL.Z,k)::S => (TokL.Z,k+d+1)::S | S => (TokL.Z,d)::S) = _ at h
    split at h <;> simp at h
  | zero =>
    change pushZ1L L = _ at h
    refine ⟨rfl,?_⟩
    rcases L with _ | ⟨⟨t,j⟩,L⟩
    · simp [pushZ1L] at h
    cases t with
    | Z => simp [pushZ1L] at h
    | W => simp [pushZ1L] at h
    | O =>
      rcases j with _ | _ | j
      · simp [pushZ1L] at h
      · exact .two L (addOneWordInverse 1 w v L T hv h hw ho)
      · change (TokL.W,0)::(.O,j)::L = _ at h
        have hval := (Prod.mk.inj (List.cons.inj (List.cons.inj h).2).1).2
        exact .tall j L (hval.symm ▸ ho)

inductive BBuildsBothOddSweep : Config → Prop
  | consumes (d j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      BWordBuildLeft L → d%2=0 →
      BBuildsBothOddSweep ⟨.mBR,L,(.O,0)::(.Z,0)::(.W,d)::(.O,j)::R⟩

private theorem adjacentWordR (k j : Nat) (R : List (TokR × Nat))
    (h : validSideR ((.W,k)::(.W,j)::R)=true) : False := by
  simp [validSideR] at h

theorem bothOddSweepIncoming (s t : Config)
    (hL : validSideL s.L = true) (hR : validSideR s.R = true)
    (hC : s.mode = .mCL → ¬ ZeroLeft s.L ∧ ¬ ThreeOrMore s.L)
    (hs : stepMacro s = some t) (ht : ABothOddSweep t) :
    BBuildsBothOddSweep s ∨ s.mode = .mEL := by
  rcases s with ⟨m,L,R⟩
  have hm : t.mode = .mAR := by cases ht <;> rfl
  have hW : ∃ w v k d T Rt, t.L=(.O,0)::(.W,w)::(.O,v)::T ∧
      t.R=(.W,k)::(.O,d)::Rt ∧ w%2=0 ∧ k%2=0 ∧ v%2=0 := by
    cases ht with
    | shape w k v d T Rt hw hk hv => exact ⟨w,v,k,d,T,Rt,rfl,rfl,hw,hk,hv⟩
  clear ht
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    obtain ⟨w,v,k,d,T,Rt,hl,hr,hw,hk,ho⟩ := hW
    dsimp only at hr
    rw [hr] at hR
    exact (adjacentWordR _ _ _ hR).elim
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals
      obtain ⟨w,v,k,d,T,Rt,hl,hr,hw,hk,ho⟩ := hW
    all_goals first
      | (simp at hr; done)
      | (simp at hl; done)
      | (dsimp only at hr hl
         obtain ⟨h0,hb⟩ := pushZerosWordBuildLeft _ w v L T hL
           (pushOL1SingleExposes _ _ hl) hw ho
         left
         rw [hr,h0]
         exact .consumes k d L Rt hb hk)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals
      obtain ⟨w,v,k,d,T,Rt,hl,hr,hw,hk,ho⟩ := hW
    all_goals first
      | exact ((hC rfl).1 ⟨_,_,rfl⟩).elim
      | exact ((hC rfl).2 ⟨_,_,rfl⟩).elim
      | exact (pushOL3NotSingle _ _ hl).elim
      | (simp at hl)
  | mEL => exact Or.inr rfl
  | mFL => macro_cases hs into t <;> contradiction

/-- A dangerous two-sided A sweep is preceded either by the exact B
one-zero consumption or, three macros back, by the parity-qualified C entry. -/
theorem reachableBothOddSweepNeedsBOrC {n : Nat} {s : Config} (h : MacroAt n s) (ha : ABothOddSweep s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    (∃ i t, i+1=n ∧ MacroAt i t ∧ BBuildsBothOddSweep t) ∨
    (∃ i t, i+3=n ∧ MacroAt i t ∧ CBuildsBothOddSweep t) := by
  cases h with
  | root => cases ha
  | @next k t s ht hs =>
    have hr := macroAtReach ht
    rcases bothOddSweepIncoming t s (canonical _ hr).1 (canonical _ hr).2
      (fun hm => ⟨cNoZeroLeftFromRoot _ hr canonical guarded hm,cNoLongLeftFromRoot _ hr canonical guarded hm⟩) hs ha with hb | he
    · exact Or.inl ⟨k,t,rfl,ht,hb⟩
    · obtain ⟨i,u,hi,hu,hc⟩ := eRouteToBothOddNeedsC ht hs canonical guarded he ha
      exact Or.inr ⟨i,u,by omega,hu,hc⟩

#print axioms reachableBothOddSweepNeedsBOrC

private theorem badZORightAtA (k j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : RightLanguage ⟨.mAR,L,(.Z,k)::(.O,j)::R⟩) : False := by
  cases h with
  | pure _ hp => simp [pureR] at hp

private theorem badSecondZORightAtB (k j v : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : RightLanguage ⟨.mBR,L,(.O,j)::(.Z,k+1)::(.O,v)::R⟩) : False := by
  cases h with
  | pure _ hp => simp [pureR] at hp

private theorem pushOneOnNonOInv (R Rt : List (TokR × Nat))
    (hn : startsOR R = false) (he : pushOR 1 R=(.O,0)::Rt) : R=Rt := by
  rcases R with _ | ⟨⟨t,j⟩,R⟩
  · exact (List.cons.inj he).2
  cases t with
  | O => simp [startsOR] at hn
  | Z => exact (List.cons.inj he).2
  | W => exact (List.cons.inj he).2

private theorem fOneForBuildRight (a d j : Nat) (L : List (TokL × Nat))
    (R T : List (TokR × Nat)) (s : Config)
    (hd : a=0 ∨ a=2) (hn : startsOR R=false)
    (hs : stepMacro ⟨.mFL,(.O,a)::L,R⟩ = some s)
    (hr : s.R=(.O,0)::(.Z,0)::(.W,d)::(.O,j)::T) :
    a=0 ∧ R=(.Z,0)::(.W,d)::(.O,j)::T := by
  rcases hd with rfl | rfl
  · obtain ⟨_,hR⟩ := fRightProj 0 L R s rfl hs
    exact ⟨rfl,pushOneOnNonOInv R _ hn (hR.symm.trans hr)⟩
  · obtain ⟨_,hR⟩ := fRightProj 2 L R s rfl hs
    change s.R=pushOR 1 (push01PairsR 1 R) at hR
    rw [fPairWrite _ hn,hr] at hR
    simp at hR

private theorem fTailZHasTwoOrTall (k : Nat) (L : List (TokL × Nat))
    (hv : validSideL ((.Z,k)::L)=true) (hb : BWordBuildLeft (pushOL 1 (tailZL k L))) :
    k=0 ∧ ∃ T, L=(.O,0)::T ∧ WordRunMatch EvenOddRuns T := by
  rcases k with _ | k
  · rcases L with _ | ⟨⟨t,j⟩,L⟩
    · change BWordBuildLeft [(TokL.O,0)] at hb
      cases hb
    cases t with
    | W =>
      change BWordBuildLeft ((.O,0)::(.W,j)::L) at hb
      cases hb
    | Z =>
      change BWordBuildLeft ((.O,0)::(.Z,j)::L) at hb
      cases hb
    | O =>
      cases j with
      | zero =>
        change BWordBuildLeft ((.O,1)::L) at hb
        cases hb with | two _ h => exact ⟨rfl,L,rfl,h⟩
      | succ j => simp [validSideL] at hv
  · change BWordBuildLeft ((.O,0)::(.Z,k)::L) at hb
    cases hb

def APreparesBothOddLeft (L : List (TokL × Nat)) : Prop :=
  (∃ T, L=(.O,0)::(.Z,0)::(.O,0)::T ∧ WordRunMatch EvenOddRuns T) ∨
    (∃ k T, L=(.O,0)::(.W,k)::T ∧ (k>0 ∨ ¬OddOTop T))

private theorem pushThreeTallNotOdd (L : List (TokL × Nat))
    (h : BWordBuildLeft (pushOL 3 L)) : ¬ OddOTop L := by
  rintro ⟨j,T,rfl,hj⟩
  change BWordBuildLeft ((.O,j+3)::T) at h
  cases he : j+3 with
  | zero => omega
  | succ k =>
    rw [he] at h
    cases k with
    | zero => omega
    | succ k =>
      cases h with
      | tall _ _ hk => omega

private theorem fOneMakesBuildLeft (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (s : Config) (hv : validSideL ((.O,0)::L)=true)
    (hs : stepMacro ⟨.mFL,(.O,0)::L,R⟩ = some s) (h : BWordBuildLeft s.L) :
    APreparesBothOddLeft ((.O,0)::L) := by
  cases L with
  | nil =>
    simp [stepMacro] at hs
    subst s
    cases h
  | cons a L =>
    rcases a with ⟨t,k⟩
    cases t with
    | O => simp [stepMacro] at hs
    | Z =>
      simp [stepMacro] at hs
      change { mode := .mBR, L := pushOL 1 (tailZL k L), R := pushOR 1 R } = s at hs
      subst s
      have hv' := validAfterOZ 0 k L hv
      obtain ⟨rfl,T,rfl,hW⟩ := fTailZHasTwoOrTall k L hv' h
      exact Or.inl ⟨T,rfl,hW⟩
    | W =>
      simp [stepMacro] at hs
      change { mode := .mBR, L := pushOL 3 (tailWL k L), R := pushOR 1 R } = s at hs
      subst s
      refine Or.inr ⟨k,L,rfl,?_⟩
      cases k with
      | zero => exact Or.inr (pushThreeTallNotOdd L h)
      | succ k => exact Or.inl (by omega)

private theorem bBuildNeedsFPrev (s t : Config)
    (hv : validSideL s.L = true)
    (hRL : RightLanguage s)
    (hAF : (s.mode = .mAR ∨ s.mode = .mFL) → ShortLeftHead s)
    (hg : accMode s.mode (dfaL s.L) (dfaR s.R) = true)
    (hs : stepMacro s = some t) (hb : BBuildsBothOddSweep t) :
    ∃ d v L Rt, s.mode = .mFL ∧ s.L=(.O,0)::L ∧ s.R=(.Z,0)::(.W,d)::(.O,v)::Rt ∧
      d%2=0 ∧ APreparesBothOddLeft s.L := by
  have hm : t.mode = .mBR := by cases hb <;> rfl
  have hB : ∃ d v Rt, t.R=(.O,0)::(.Z,0)::(.W,d)::(.O,v)::Rt ∧ d%2=0 ∧ BWordBuildLeft t.L := by
    cases hb with
    | consumes d v L R hL hD => exact ⟨d,v,R,rfl,hD,hL⟩
  have ho : OTop t.L := by
    obtain ⟨_,_,_,_,_,h⟩ := hB
    cases hh : t.L with
    | nil => rw [hh] at h; cases h
    | cons hd L =>
      rw [hh] at h
      cases h <;> exact ⟨_,_,rfl⟩
  clear hb
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    all_goals
      obtain ⟨d,v,Rt,hr,hd,hL⟩ := hB
    all_goals first
      | (simp at hr; done)
      | exact (aWordLeftNonO _ _ ho).elim
      | (dsimp only at hr
         rw [hr] at hRL
         exact (badZORightAtA _ _ _ _ hRL).elim)
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals
      obtain ⟨d,v,Rt,hr,hd,hL⟩ := hB
    all_goals first
      | (simp [OTop] at ho; done)
      | (dsimp only at hr
         rw [hr] at hRL
         exact (badSecondZORightAtB _ _ _ _ _ hRL).elim)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    obtain ⟨j,T,hL⟩ := ho
    dsimp only at hL
    rw [hL] at hv
    exact (adjacentL _ _ _ hv).elim
  | mEL => macro_cases hs into t <;> contradiction
  | mFL =>
    obtain ⟨a,T,hL,ha⟩ := hAF (Or.inr rfl)
    change L = _ at hL
    subst L
    have hn : startsOR R=false := by
      rcases R with _ | ⟨⟨t,j⟩,Rt⟩
      · rfl
      cases t with
      | Z => rfl
      | W => rfl
      | O => exact (fGuardNoRightO _ _ _ hg).elim
    obtain ⟨d,v,Rt,hr,hd,hB⟩ := hB
    obtain ⟨rfl,he⟩ := fOneForBuildRight a d v T R Rt t ha hn hs hr
    exact ⟨d,v,T,Rt,rfl,rfl,he,hd,fOneMakesBuildLeft T R t hv hs hB⟩

#print axioms bBuildNeedsFPrev

private theorem pushOneWNeverZ (R Rt : List (TokR × Nat)) (z : Nat)
    (h : pushWR 1 R = (.Z,z)::Rt) : False := by
  rcases R with _ | ⟨⟨t,j⟩,R⟩
  · simp [pushWR] at h
  cases t <;> simp [pushWR] at h

private theorem zeroAfterPushOneNeverZW (d v : Nat) (R Rt : List (TokR × Nat))
    (h : pushZ1R (pushOR 1 R) = (.Z,0)::(.W,d)::(.O,v)::Rt) : False := by
  rcases R with _ | ⟨⟨t,j⟩,R⟩
  · simp [pushZ1R,pushOR] at h
  cases t with
  | W => simp [pushZ1R,pushOR] at h
  | Z => simp [pushZ1R,pushOR] at h
  | O =>
    cases j with
    | zero => exact pushOneWNeverZ _ _ _ h
    | succ j => simp [pushZ1R,pushOR] at h

private theorem restoreRightOne (c d v : Nat) (R Rt : List (TokR × Nat))
    (h : pushZ1R (tailOR c R) = (.Z,0)::(.W,d)::(.O,v)::Rt) :
    c=0 ∧ R=(.W,d)::(.O,v)::Rt := by
  rcases c with _ | _ | c
  · rcases R with _ | ⟨⟨t,k⟩,R⟩
    · simp [tailOR,pushZ1R] at h
    cases t with
    | O =>
      rcases k with _ | _ | k
      · simp [tailOR,pushZ1R] at h
      · exact (pushOneWNeverZ _ _ _ h).elim
      · simp [tailOR,pushZ1R] at h
    | Z => simp [tailOR,pushZ1R] at h
    | W =>
      exact ⟨rfl,(List.cons.inj h).2⟩
  · simp [tailOR,pushZ1R] at h
  · cases c with
    | zero => exact (pushOneWNeverZ _ _ _ h).elim
    | succ c =>
      change (TokR.W,0)::(.O,c)::R = _ at h
      simp at h

inductive ABuildsBothOddSweep : Config → Prop
  | prepares (d j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      APreparesBothOddLeft L → d%2=0 →
      ABuildsBothOddSweep ⟨.mAR,L,(.O,0)::(.W,d)::(.O,j)::R⟩

private theorem fBuildNeedsAPrev (s t : Config)
    (hf : s.mode = .mFL → ShortLeftHead s)
    (hs : stepMacro s = some t)
    (hm : t.mode = .mFL) (d v : Nat) (Rt : List (TokR × Nat))
    (hr : t.R=(.Z,0)::(.W,d)::(.O,v)::Rt)
    (hd : d%2=0) (hl : APreparesBothOddLeft t.L) :
    ABuildsBothOddSweep s := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    obtain ⟨rfl,rfl⟩ := restoreRightOne _ d v _ Rt hr
    exact .prepares d v L Rt hl hd
  | mBR =>
    macro_cases hs into t <;> try contradiction
    exact (zeroAfterPushOneNeverZW _ _ _ _ hr).elim
  | mCL => macro_cases hs into t <;> contradiction
  | mEL => macro_cases hs into t <;> contradiction
  | mFL =>
    obtain ⟨k,T,hL,hk⟩ := hf rfl
    change L = _ at hL
    subst L
    rcases hk with rfl | rfl <;> macro_cases hs into t <;> contradiction

theorem bBuildEarlierA {n : Nat} {s : Config} (h : MacroAt n s) (hb : BBuildsBothOddSweep s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n) :
    ∃ i u, i+2=n ∧ MacroAt i u ∧ ABuildsBothOddSweep u := by
  cases h with
  | root => cases hb
  | @next k p s hp hs =>
    have hpk : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hr := macroAtReach hp
    obtain ⟨d,v,L,Rt,hF,hl,hr',hd,hshape⟩ := bBuildNeedsFPrev p s (canonical _ hr).1
      (rightLanguageBeforeObstruction hp canonical guarded hpk)
      (shortAFBeforeObstruction hp canonical guarded hpk) (guarded _ hr) hs hb
    cases hp with
    | root => cases hF
    | @next i u p hu hp =>
      have hui : NoAShortObstructionBefore i := fun j hj v hv => ho j (by omega) v hv
      exact ⟨i,u,rfl,hu,fBuildNeedsAPrev _ _ (fun hf =>
        shortAFBeforeObstruction hu canonical guarded hui (Or.inr hf)) hp hF d v Rt hr' hd hshape⟩

/-- On the established short prefix, the dangerous A sweep has a paired
predecessor exactly three macros earlier, in A or C. The C route itself
does not require the short-prefix hypothesis. -/
theorem reachableBothOddSweepNeedsAOrC {n : Nat} {s : Config} (h : MacroAt n s) (ha : ABothOddSweep s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n) :
    ∃ i u, i+3=n ∧ MacroAt i u ∧ (ABuildsBothOddSweep u ∨ CBuildsBothOddSweep u) := by
  rcases reachableBothOddSweepNeedsBOrC h ha canonical guarded with ⟨i,b,hi,hb,hbuild⟩ | ⟨i,c,hi,hc,hbuild⟩
  · have hoi : NoAShortObstructionBefore i := fun j hj v hv => ho j (by omega) v hv
    obtain ⟨j,a,hj,ha,hpre⟩ := bBuildEarlierA hb hbuild canonical guarded hoi
    exact ⟨j,a,by omega,ha,Or.inl hpre⟩
  · exact ⟨i,c,hi,hc,Or.inr hbuild⟩

#print axioms reachableBothOddSweepNeedsAOrC

private theorem fTwoStepFromA {n : Nat} {s : Config} (h : MacroAt n s) (ha : ABuildsBothOddSweep s) :
    ∃ b, MacroAt (n+2) b ∧ BBuildsBothOddSweep b := by
  cases ha with
  | prepares d j L R hl hd =>
    rcases hl with ⟨T,rfl,hW⟩ | ⟨k,T,rfl,hT⟩
    · let f : Config := ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::T,(.Z,0)::(.W,d)::(.O,j)::R⟩
      have hf : MacroAt (n+1) f := .next h rfl
      exact ⟨_,.next hf rfl,.consumes d j _ R (.two T hW) hd⟩
    · let f : Config := ⟨.mFL,(.O,0)::(.W,k)::T,(.Z,0)::(.W,d)::(.O,j)::R⟩
      have hf : MacroAt (n+1) f := .next h rfl
      let b : Config :=
        ⟨.mBR,pushOL 3 (tailWL k T),(.O,0)::(.Z,0)::(.W,d)::(.O,j)::R⟩
      have hb : MacroAt (n+2) b := .next hf rfl
      have hB : BWordBuildLeft (pushOL 3 (tailWL k T)) := by
        cases k with
        | succ k => exact .tall 0 _ rfl
        | zero =>
          rcases T with _ | ⟨⟨t,a⟩,T⟩
          · exact .tall 0 _ rfl
          cases t with
          | Z => exact .tall 0 _ rfl
          | W => exact .tall 0 _ rfl
          | O =>
            have hn : a%2=1 := by
              rcases hT with hP | hnot
              · omega
              · by_cases hp : a%2=0
                · exact (hnot ⟨a,T,rfl,hp⟩).elim
                · omega
            cases a with
            | zero => omega
            | succ a =>
              change BWordBuildLeft ((.O,a+4)::T)
              exact .tall (a+2) T (by omega)
      exact ⟨b,hb,.consumes d j _ R hB hd⟩

private theorem bBuildsBothOddSweepForward {n : Nat} {b : Config}
    (h : MacroAt n b) (hb : BBuildsBothOddSweep b) :
    ∃ t, MacroAt (n+1) t ∧ ABothOddSweep t := by
  cases hb with
  | consumes d v L R hl hd =>
    cases hl with
    | two L hw =>
      have hshape : ∃ w j T, L=(.W,w)::(.O,j)::T ∧ EvenOddRuns w j := by
        rcases L with _ | ⟨⟨t,a⟩,L⟩
        · exact hw.elim
        cases t with
        | O => exact hw.elim
        | Z => exact hw.elim
        | W =>
          obtain ⟨j,T,rfl,hW⟩ := matchAfterW EvenOddRuns a L hw
          exact ⟨a,j,T,rfl,hW⟩
      obtain ⟨w,j,T,rfl,hw,hj⟩ := hshape
      exact ⟨_,.next h rfl,.shape (w+1) d j v T R (by omega) hd hj⟩
    | tall j L hj => exact ⟨_,.next h rfl,.shape 0 d j v L R rfl hd hj⟩

theorem aBuildsBothOddSweepForward {n : Nat} {s : Config} (h : MacroAt n s) (ha : ABuildsBothOddSweep s) :
    ∃ t, MacroAt (n+3) t ∧ ABothOddSweep t := by
  obtain ⟨b,hb,hbuild⟩ := fTwoStepFromA h ha
  exact bBuildsBothOddSweepForward hb hbuild

#print axioms aBuildsBothOddSweepForward

/-- Time-indexed frontier for the supporting factor, with the old A case
replaced by the three-step predecessors. A failure of the short restriction
at a future index is not assumed away. -/
theorem evenWordGrowthNeedsThreeStepFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n) (hf : HasLongZeroWord EvenOddRuns s.L) :
    ∃ i u, i<n ∧ MacroAt i u ∧
      (ABuildsBothOddSweep u ∨ CBuildsBothOddSweep u ∨ CSweepTo EEvenWordGrowth u) := by
  obtain ⟨i,hi,u,hu,hfront⟩ := evenWordGrowthNeedsEarlierFrontier h canonical guarded hf
  rcases hfront with ha | hc
  · have hoi : NoAShortObstructionBefore i := fun j hj v hv => ho j (by omega) v hv
    obtain ⟨j,t,hj,ht,hprev⟩ := reachableBothOddSweepNeedsAOrC hu ha canonical guarded hoi
    exact ⟨j,t,by omega,ht,hprev.imp_right Or.inl⟩
  · exact ⟨i,u,hi,hu,Or.inr (Or.inr hc)⟩

#print axioms evenWordGrowthNeedsThreeStepFrontier

theorem bothOddInThreeIff {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore (n+3)) :
    (∃ t, MacroAt (n+3) t ∧ ABothOddSweep t) ↔
      (ABuildsBothOddSweep s ∨ CBuildsBothOddSweep s) := by
  constructor
  · rintro ⟨t,ht,ha⟩
    obtain ⟨i,u,hi,hu,hpre⟩ := reachableBothOddSweepNeedsAOrC ht ha canonical guarded ho
    have hin : i=n := by omega
    subst i
    have he := macroAtUnique hu h
    simpa [he] using hpre
  · rintro (ha | hc)
    · exact aBuildsBothOddSweepForward h ha
    · exact cBuildsBothOddSweepForward h hc

#print axioms bothOddInThreeIff

private theorem twoWordRightCore : ∀ l : Fin 8, ∀ r : Fin 22,
    ∀ a b : Bool, accMode .mAR l
      (let x := dfaStep r 1
       let w := if a then dfaStepW x else dfaStepW (dfaStepW x)
       let y := dfaStep w 1
       if b then dfaStepW y else dfaStepW (dfaStepW y)) = false := by decide

private theorem rightRunIsOne (j : Nat) (R : List (TokR × Nat)) :
    ∃ r : Fin 22, dfaR ((.O,j)::R) = dfaStep r 1 := by
  rcases j with _ | _ | j
  · exact ⟨dfaR R,rfl⟩
  · exact ⟨dfaStep (dfaR R) 1,rfl⟩
  · by_cases hp : j % 2 == 0
    · exact ⟨dfaStep (dfaStep (dfaR R) 1) 1,by simp [dfaR,dfaStepRec,hp]⟩
    · exact ⟨dfaStep (dfaStep (dfaStep (dfaR R) 1) 1) 1,by simp [dfaR,dfaStepRec,hp]⟩

/-- This right prefix is outside the actual pinned A guard, with no bound
on either word count, no parity assumption and no condition on the left. -/
theorem aGuardNoTwoWordRight (L : List (TokL × Nat)) (R : List (TokR × Nat)) (k d j : Nat) :
    accMode .mAR (dfaL L) (dfaR ((.W,k)::(.O,0)::(.W,d)::(.O,j)::R)) = false := by
  obtain ⟨r,hr⟩ := rightRunIsOne j R
  change accMode .mAR (dfaL L)
    (dfaStepRec (dfaStep (dfaStepRec (dfaR ((.O,j)::R)) .W d) 1) .W k) = false
  rw [hr]
  cases k <;> cases d
  · exact twoWordRightCore _ r true true
  · exact twoWordRightCore _ r false true
  · exact twoWordRightCore _ r true false
  · exact twoWordRightCore _ r false false

/-- A boundary with the right selector for the three-step A precursor
cannot itself have been entered by a right-word sweep from A. -/
theorem aSelectorCannotFollowA (s t : Config)
    (hg : accMode s.mode (dfaL s.L) (dfaR s.R) = true)
    (hm : s.mode = .mAR) (ht : t.mode = .mAR)
    (hs : stepMacro s = some t) (d j : Nat) (R : List (TokR × Nat))
    (hr : t.R=(.O,0)::(.W,d)::(.O,j)::R) : False := by
  rcases s with ⟨m,L,S⟩
  change m = .mAR at hm
  subst m
  macro_cases hs into t <;> try contradiction
  dsimp only at hr
  rw [hr] at hg
  rw [aGuardNoTwoWordRight] at hg
  contradiction

#print axioms aGuardNoTwoWordRight
#print axioms aSelectorCannotFollowA

private theorem cNonemptyLeftCannotBuildA (s t : Config)
    (hC : ¬ZeroLeft s.L ∧ ¬ThreeOrMore s.L) (hm : s.mode = .mCL)
    (ht : t.mode = .mAR) (hs : stepMacro s = some t)
    (L : List (TokL × Nat)) (hl : t.L=(.O,0)::L) (hne : L ≠ []) : False := by
  rcases s with ⟨m,T,R⟩
  change m = .mCL at hm
  subst m
  macro_cases hs into t <;> try contradiction
  all_goals first
    | exact (hC.1 ⟨_,_,rfl⟩).elim
    | exact (hC.2 ⟨_,_,rfl⟩).elim
    | exact (pushOL3NotSingle _ _ hl).elim
    | (simp at hl; contradiction)

theorem aBuildsBothOddFromBOrE {n : Nat} {s : Config} (h : MacroAt n s) (ha : ABuildsBothOddSweep s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true) :
    ∃ i t, i+1=n ∧ MacroAt i t ∧ stepMacro t = some s ∧ (t.mode = .mBR ∨ t.mode = .mEL) := by
  have hm : s.mode = .mAR := by cases ha <;> rfl
  have hr : ∃ d v R, s.R=(.O,0)::(.W,d)::(.O,v)::R := by cases ha <;> exact ⟨_,_,_,rfl⟩
  have hl : ∃ L, s.L=(.O,0)::L ∧ L ≠ [] := by
    cases ha with
    | prepares d v S R hS hd =>
      rcases hS with ⟨T,rfl,hW⟩ | ⟨k,T,rfl,hT⟩ <;> exact ⟨_,rfl,by simp⟩
  obtain ⟨d,v,R,hR⟩ := hr
  obtain ⟨L,hL,hne⟩ := hl
  cases h with
  | root => cases hm
  | @next i t s ht hs =>
    have hreach := macroAtReach ht
    rcases t with ⟨m,T,S⟩
    cases m with
    | mAR => exact (aSelectorCannotFollowA _ _ (guarded _ hreach) rfl hm hs d v R hR).elim
    | mCL =>
      exact (cNonemptyLeftCannotBuildA _ _
        ⟨cNoZeroLeftFromRoot _ hreach canonical guarded rfl,cNoLongLeftFromRoot _ hreach canonical guarded rfl⟩
        rfl hm hs L hL hne).elim
    | mBR => exact ⟨i,_,rfl,ht,hs,Or.inl rfl⟩
    | mEL => exact ⟨i,_,rfl,ht,hs,Or.inr rfl⟩
    | mFL => macro_cases hs into s <;> contradiction

#print axioms aBuildsBothOddFromBOrE

inductive EBeforeAPreparesBothOdd : Config → Prop
  | word (d v w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      d%2=0 → (w>0 ∨ ¬OddOTop L) →
      EBeforeAPreparesBothOdd ⟨.mEL,(.Z,1)::(.W,w)::L,(.W,d)::(.O,v)::R⟩
  | pair (d v : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      d%2=0 → WordRunMatch EvenOddRuns L →
      EBeforeAPreparesBothOdd ⟨.mEL,(.Z,2)::(.O,0)::L,(.W,d)::(.O,v)::R⟩

private theorem wHeadAfterPushO (R Rt : List (TokR × Nat)) (d v : Nat)
    (h : pushOR 1 R=(.O,0)::(.W,d)::(.O,v)::Rt) : R=(.W,d)::(.O,v)::Rt := by
  rcases R with _ | ⟨⟨t,j⟩,R⟩
  · simp [pushOR] at h
  cases t with
  | O => simp [pushOR] at h
  | W => exact (List.cons.inj h).2
  | Z => exact (List.cons.inj h).2

private theorem aBuildFromEBare (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hv : validSideL ((.Z,k+1)::L)=true)
    (ha : ABuildsBothOddSweep ⟨.mAR,pushOL 1 (tailZL k L),pushOR 1 R⟩) :
    EBeforeAPreparesBothOdd ⟨.mEL,(.Z,k+1)::L,R⟩ := by
  have hshape : ∃ d v Rt, pushOR 1 R=(.O,0)::(.W,d)::(.O,v)::Rt ∧
      d%2=0 ∧ APreparesBothOddLeft (pushOL 1 (tailZL k L)) := by
    generalize hL : pushOL 1 (tailZL k L) = T at ha
    generalize hR : pushOR 1 R = U at ha
    cases ha with
    | prepares d v S Rt hl hd => exact ⟨d,v,Rt,rfl,hd,hl⟩
  obtain ⟨d,v,Rt,hr,hd,hl⟩ := hshape
  have hR := wHeadAfterPushO R Rt d v hr
  subst R
  rcases hl with ⟨T,hl,hT⟩ | ⟨w,T,hl,hT⟩
  · have hb := pushOL1SingleExposes _ _ hl
    rcases k with _ | _ | k
    · change L = _ at hb
      subst L
      simp [validSideL] at hv
    · change (TokL.Z,0)::L = _ at hb
      rw [(List.cons.inj hb).2]
      exact .pair d v T Rt hd hT
    · change (TokL.Z,k+1)::L = _ at hb
      simp at hb
  · have hb := pushOL1SingleExposes _ _ hl
    cases k with
    | zero =>
      change L = _ at hb
      subst L
      exact .word d v w T Rt hd hT
    | succ k => simp [tailZL] at hb

theorem eMakesPreparatoryAByBareZero (s t : Config)
    (hm : s.mode = .mEL) (hw : WTop s.R) (hv : validSideL s.L = true)
    (hs : stepMacro s = some t) (ha : ABuildsBothOddSweep t) :
    EBeforeAPreparesBothOdd s := by
  rcases s with ⟨m,L,R⟩
  change m = .mEL at hm
  subst m
  have hm : t.mode = .mAR := by cases ha <;> rfl
  have hR : ∃ d v Rt, t.R=(.O,0)::(.W,d)::(.O,v)::Rt := by cases ha <;> exact ⟨_,_,_,rfl⟩
  macro_cases hs into t <;> try contradiction
  all_goals first
    | exact aBuildFromEBare _ _ _ hv ha
    | (obtain ⟨d,v,Rt,he⟩ := hR
       obtain ⟨w,S,hW⟩ := hw
       change R = _ at hW
       subst R
       simp [pushOR,pushZ1R] at he)

#print axioms eMakesPreparatoryAByBareZero

private theorem twoWordRightStatesCore : ∀ r : Fin 22, ∀ a b : Bool,
    (let x := dfaStep r 1
     let w := if a then dfaStepW x else dfaStepW (dfaStepW x)
     let y := dfaStep w 1
     let z := if b then dfaStepW y else dfaStepW (dfaStepW y)
     z=2 ∨ z=4) := by decide

private theorem twoWordRightStates (R : List (TokR × Nat)) (k d j : Nat) :
    dfaR ((.W,k)::(.O,0)::(.W,d)::(.O,j)::R)=2 ∨
    dfaR ((.W,k)::(.O,0)::(.W,d)::(.O,j)::R)=4 := by
  obtain ⟨r,hr⟩ := rightRunIsOne j R
  let f (z : Fin 22) := dfaStepRec (dfaStep (dfaStepRec z TokR.W d) 1) TokR.W k
  change f (dfaR ((.O,j)::R)) = 2 ∨ f (dfaR ((.O,j)::R)) = 4
  rw [hr]
  cases k <;> cases d
  · exact twoWordRightStatesCore r true true
  · exact twoWordRightStatesCore r false true
  · exact twoWordRightStatesCore r true false
  · exact twoWordRightStatesCore r false false

private theorem bEmptyRejectsOverTwoWordsCore : ∀ r : Fin 22, ∀ k : Fin 4,
    (r=2 ∨ r=4) → accMode .mBR 0
      (match k.val with
      | 0 => dfaStep r 1
      | 1 => dfaStep (dfaStep r 1) 1
      | 2 => dfaStep (dfaStep (dfaStep r 1) 1) 1
      | _ => dfaStep (dfaStep (dfaStep (dfaStep r 1) 1) 1) 1) = false := by decide

private theorem bEmptyRejectsOverTwoWords (R : List (TokR × Nat)) (c k d j : Nat) :
    accMode .mBR (dfaL []) (dfaR ((.O,c)::(.W,k)::(.O,0)::(.W,d)::(.O,j)::R)) = false := by
  have hr := twoWordRightStates R k d j
  let r := dfaR ((.W,k)::(.O,0)::(.W,d)::(.O,j)::R)
  change accMode .mBR 0 (dfaStepRec r .O c) = false
  rcases c with _ | _ | c
  · exact bEmptyRejectsOverTwoWordsCore r 0 hr
  · exact bEmptyRejectsOverTwoWordsCore r 1 hr
  · by_cases hp : c%2 == 0
    · simpa [dfaStepRec,hp] using bEmptyRejectsOverTwoWordsCore r 2 hr
    · simpa [dfaStepRec,hp] using bEmptyRejectsOverTwoWordsCore r 3 hr

private theorem bPairSelectorInverse (c d v : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : RightLanguage ⟨.mBR,L,(.O,c)::(.Z,0)::(.O,0)::(.W,d)::(.O,v)::R⟩) :
    c=0 := by
  generalize he : (⟨.mBR,L,(.O,c)::(.Z,0)::(.O,0)::(.W,d)::(.O,v)::R⟩ : Config) = s at h
  cases h with
  | pure _ hp =>
    subst s
    simp [pureR] at hp
  | bPair LL RR hp =>
    have hR := congrArg GLCState.R he
    have hc := (Prod.mk.inj (List.cons.inj hR).1).2
    exact hc
  | fPair LL RR hp =>
    have hm := congrArg GLCState.mode he
    cases hm

/-- Under the existing right-language prefix invariant, a B step into the
preparatory A selector must consume precisely the one-pair F transport.
The empty-left W branch is ruled out by the pinned guard. -/
theorem bToPreparatoryAConsumesPair (s t : Config)
    (hm : s.mode = .mBR) (hg : accMode s.mode (dfaL s.L) (dfaR s.R) = true)
    (hRL : RightLanguage s) (hstep : stepMacro s = some t)
    (ht : t.mode = .mAR) (d v : Nat) (R : List (TokR × Nat))
    (hr : t.R=(.O,0)::(.W,d)::(.O,v)::R) :
    s.R=(.O,0)::(.Z,0)::(.O,0)::(.W,d)::(.O,v)::R ∧ t.L=pushOL 1 (pushZ1L s.L) := by
  rcases s with ⟨m,L,S⟩
  change m = .mBR at hm
  subst m
  macro_cases hstep into t <;> try contradiction
  all_goals first
    | (simp at hr; done)
    | (dsimp only at hr
       rw [hr] at hg
       rw [bEmptyRejectsOverTwoWords] at hg
       contradiction)
    | (dsimp only at hr
       rw [hr] at hRL ⊢
       have hc := bPairSelectorInverse _ _ _ _ _ hRL
       subst_vars
       exact ⟨rfl,rfl⟩)

#print axioms bToPreparatoryAConsumesPair

private theorem writeZeroOnNonOneIsNoW (R : List (TokR × Nat))
    (hn : startsOR R=false) : ¬ WTop (pushZ1R R) := by
  rcases R with _ | ⟨⟨t,j⟩,R⟩
  · simp [WTop,pushZ1R]
  cases t with
  | W => simp [WTop,pushZ1R]
  | Z => simp [WTop,pushZ1R]
  | O => simp [startsOR] at hn

/-- On the short prefix, an F with left O3 came from A reading exactly O1
and writing a zero onto a non-O suffix. Its right cannot begin in W. -/
theorem fThreeCannotHaveRightWord {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n) (hm : s.mode = .mFL)
    (L : List (TokL × Nat)) (hl : s.L=(.O,2)::L) : ¬ WTop s.R := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hr := macroAtReach hp
    have hc : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hG := guarded _ hr
    have hV := (canonical _ hr).2
    rcases p with ⟨m,T,R⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      dsimp only at hl
      rw [hl] at hG
      obtain ⟨R',he⟩ := aLongLeftForcesRightOne 0 L _ hG
      cases he
      exact writeZeroOnNonOneIsNoW _ (notOAfterO _ _ hV)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨S,he⟩ := pushOneAfterZeroL _ _
      dsimp only at hl
      rw [he] at hl
      simp at hl
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,S,he,ha⟩ := shortAFBeforeObstruction hp canonical guarded hc (Or.inr rfl)
      change T = _ at he
      subst T
      rcases ha with rfl | rfl <;> macro_cases hs into s <;> contradiction

theorem aPreparatoryEarlierBPairOrEBare {n : Nat} {s : Config} (h : MacroAt n s) (ha : ABuildsBothOddSweep s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n) :
    ∃ i t, i+1=n ∧ MacroAt i t ∧
      ((t.mode = .mBR ∧ ∃ d v R, t.R=(.O,0)::(.Z,0)::(.O,0)::(.W,d)::(.O,v)::R ∧
        d%2=0 ∧ s.L=pushOL 1 (pushZ1L t.L)) ∨ EBeforeAPreparesBothOdd t) := by
  obtain ⟨i,t,hi,ht,hs,hmode⟩ := aBuildsBothOddFromBOrE h ha canonical guarded
  have hr := macroAtReach ht
  rcases hmode with hm | hm
  · have hmA : s.mode = .mAR := by cases ha <;> rfl
    have hR : ∃ d v Rt, s.R=(.O,0)::(.W,d)::(.O,v)::Rt ∧ d%2=0 := by
      cases ha with
      | prepares d v L R hL hD => exact ⟨d,v,R,rfl,hD⟩
    obtain ⟨d,v,Rt,hR,hd⟩ := hR
    have hoi : NoAShortObstructionBefore i := fun j hj v hv => ho j (by omega) v hv
    obtain ⟨hB,hL⟩ := bToPreparatoryAConsumesPair t s hm (guarded _ hr)
      (rightLanguageBeforeObstruction ht canonical guarded hoi) hs hmA d v Rt hR
    exact ⟨i,t,hi,ht,Or.inl ⟨hm,d,v,Rt,hB,hd,hL⟩⟩
  · exact ⟨i,t,hi,ht,Or.inr (eMakesPreparatoryAByBareZero t s hm
      (eRightFromRoot _ hr guarded hm) (canonical _ hr).1 hs ha)⟩

#print axioms fThreeCannotHaveRightWord
#print axioms aPreparatoryEarlierBPairOrEBare

private theorem pushRightOneInv (R Rt : List (TokR × Nat)) (he : pushOR 1 R=(.O,0)::Rt) : R=Rt := by
  rcases R with _ | ⟨⟨t,j⟩,R⟩
  · exact (List.cons.inj he).2
  cases t with
  | O => simp [pushOR] at he
  | W => exact (List.cons.inj he).2
  | Z => exact (List.cons.inj he).2

private theorem wZOImpossibleAtA (k j v : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : RightLanguage ⟨.mAR,L,(.W,k)::(.Z,j)::(.O,v)::R⟩) : False := by
  cases h with | pure _ hp => simp [pureR] at hp

private theorem owZOImpossibleAtB (a k j v : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : RightLanguage ⟨.mBR,L,(.O,a)::(.W,k)::(.Z,j)::(.O,v)::R⟩) : False := by
  cases h with | pure _ hp => simp [pureR] at hp

/-- On the short prefix, the B transport retaining a W/O suffix comes from
the one-left-1 F branch. The F O3 pair writer cannot have that right suffix
as its head. -/
theorem bTransportWithWordNeedsFOne {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode = .mBR) (d v : Nat) (R : List (TokR × Nat))
    (hr : s.R=(.O,0)::(.Z,0)::(.O,0)::(.W,d)::(.O,v)::R) :
    ∃ i L, i+1=n ∧ MacroAt i ⟨.mFL,(.O,0)::L,(.Z,0)::(.O,0)::(.W,d)::(.O,v)::R⟩ := by
  cases h with
  | root => simp [macroRoot] at hr
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hreach := macroAtReach hp
    have hRL := rightLanguageBeforeObstruction hp canonical guarded hprefix
    have hg := guarded _ hreach
    rcases p with ⟨m,L,T⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr
           rw [hr] at hRL
           exact (badZORightAtA _ _ _ _ hRL).elim)
        | (have he := pushRightOneInv _ _ hr
           rw [he] at hRL
           exact (wZOImpossibleAtA _ _ _ _ _ hRL).elim)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (dsimp only at hr
           rw [hr] at hRL
           exact (badSecondZORightAtB _ _ _ _ _ hRL).elim)
        | (have he := pushRightOneInv _ _ hr
           rw [he] at hRL
           exact (owZOImpossibleAtB _ _ _ _ _ _ hRL).elim)
    | mCL =>
      obtain ⟨a,T',rfl⟩ := cGuardRightO L T hg
      macro_cases hs into s <;> try contradiction
      simp [pushOR] at hr
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,S,hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change L = _ at hL
      subst L
      have hn : startsOR T=false := by
        rcases T with _ | ⟨⟨t,j⟩,Rt⟩
        · rfl
        cases t with
        | Z => rfl
        | W => rfl
        | O => exact (fGuardNoRightO _ _ _ hg).elim
      rcases ha with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 S T s rfl hs
        have hT := pushOneOnNonOInv T _ hn (hproj.symm.trans hr)
        subst T
        exact ⟨k,S,rfl,hp⟩
      · obtain ⟨_,hproj⟩ := fRightProj 2 S T s rfl hs
        change s.R=pushOR 1 (push01PairsR 1 T) at hproj
        rw [fPairWrite _ hn,hr] at hproj
        have hT := (List.cons.inj (List.cons.inj (List.cons.inj hproj).2).2).2
        have hno := fThreeCannotHaveRightWord hp canonical guarded hprefix rfl S rfl
        exact (hno ⟨d,(.O,v)::R,hT.symm⟩).elim

#print axioms bTransportWithWordNeedsFOne

inductive PairWordTransportSource (d v : Nat) (R : List (TokR × Nat)) : Config → Prop
  | fromA (L : List (TokL × Nat)) :
      PairWordTransportSource d v R ⟨.mAR,L,(.O,1)::(.W,d)::(.O,v)::R⟩
  | fromB (c : Nat) (L : List (TokL × Nat)) :
      PairWordTransportSource d v R ⟨.mBR,L,(.O,c)::(.W,d+1)::(.O,v)::R⟩

private theorem restoreLongerOne (c d v : Nat) (R Rt : List (TokR × Nat))
    (hv : validSideR ((.O,c)::R)=true)
    (h : pushZ1R (tailOR c R) = (.Z,0)::(.O,0)::(.W,d)::(.O,v)::Rt) :
    c=1 ∧ R=(.W,d)::(.O,v)::Rt := by
  rcases c with _ | _ | c
  · rcases R with _ | ⟨⟨t,k⟩,R⟩
    · simp [tailOR,pushZ1R] at h
    cases t with
    | O => exact (adjacentR _ _ _ hv).elim
    | Z => simp [tailOR,pushZ1R] at h
    | W => simp [tailOR,pushZ1R] at h
  · exact ⟨rfl,(List.cons.inj (List.cons.inj h).2).2⟩
  · cases c with
    | zero => exact (pushOneWNeverZ _ _ _ h).elim
    | succ c =>
      change (TokR.W,0)::(.O,c)::R = _ at h
      simp at h

private theorem restoreLongerWord (k d v : Nat) (R Rt : List (TokR × Nat))
    (hv : validSideR ((.W,k)::R)=true)
    (h : pushZ1R (pushOR 1 (tailWR k R)) = (.Z,0)::(.O,0)::(.W,d)::(.O,v)::Rt) :
    k=d+1 ∧ R=(.O,v)::Rt := by
  have hW : tailWR k R = (.W,d)::(.O,v)::Rt := by
    rcases hh : tailWR k R with _ | ⟨⟨t,j⟩,T⟩
    · simp [hh,pushZ1R,pushOR] at h
    cases t with
    | O =>
      cases j with
      | zero => exact (pushOneWNeverZ _ _ _ (by simpa [hh,pushZ1R,pushOR] using h)).elim
      | succ j => simp [hh,pushZ1R,pushOR] at h
    | W =>
      rw [hh] at h
      exact (List.cons.inj (List.cons.inj h).2).2
    | Z => simp [hh,pushZ1R,pushOR] at h
  cases k with
  | zero =>
    change R = _ at hW
    subst R
    exact (adjacentWordR _ _ _ hv).elim
  | succ k =>
    change (TokR.W,k)::R = _ at hW
    have hk := (Prod.mk.inj (List.cons.inj hW).1).2
    subst k
    exact ⟨rfl,(List.cons.inj hW).2⟩

theorem fPairWordTransportNeedsSource {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode = .mFL) (d v : Nat) (R : List (TokR × Nat))
    (hr : s.R=(.Z,0)::(.O,0)::(.W,d)::(.O,v)::R) :
    ∃ i t, i+1=n ∧ MacroAt i t ∧ PairWordTransportSource d v R t := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hv := (canonical _ (macroAtReach hp)).2
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨rfl,rfl⟩ := restoreLongerOne _ d v _ R hv hr
      exact ⟨k,_,rfl,hp,.fromA L⟩
    | mBR =>
      macro_cases hs into s <;> try contradiction
      have hAux (c e : Nat) (Rt : List (TokR × Nat))
          (hv : validSideR ((.O,c)::(.W,e)::Rt)=true)
          (hr : pushZ1R (pushOR 1 (tailWR e Rt)) = (.Z,0)::(.O,0)::(.W,d)::(.O,v)::R) :=
        restoreLongerWord e d v Rt R (by simpa [validSideR] using hv) hr
      obtain ⟨he,hR⟩ := hAux _ _ _ hv hr
      subst_vars
      exact ⟨k,_,rfl,hp,.fromB _ _⟩
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,T,hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change L = _ at hL
      subst L
      rcases ha with rfl | rfl <;> macro_cases hs into s <;> contradiction

#print axioms fPairWordTransportNeedsSource

/-- The immediate E source or exact right selector at the start of the
other three-step transport. The B/A transport alternative retains the right
parity but only gives a necessary condition on the earlier configuration. -/
theorem aPreparatoryEarlierTransportOrE {n : Nat} {s : Config} (h : MacroAt n s) (ha : ABuildsBothOddSweep s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n) :
    ∃ i t, MacroAt i t ∧ ((i+1=n ∧ EBeforeAPreparesBothOdd t) ∨
      (i+3=n ∧ ∃ d v R, d%2=0 ∧ PairWordTransportSource d v R t)) := by
  obtain ⟨i,t,hi,ht,hb | he⟩ := aPreparatoryEarlierBPairOrEBare h ha canonical guarded ho
  · obtain ⟨hm,d,v,R,hR,hd,_⟩ := hb
    have hoi : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    obtain ⟨j,L,hj,hF⟩ := bTransportWithWordNeedsFOne ht canonical guarded hoi hm d v R hR
    have hoj : NoAShortObstructionBefore j := fun k hk u hu => ho k (by omega) u hu
    obtain ⟨k,p,hk,hp,hP⟩ := fPairWordTransportNeedsSource hF canonical guarded hoj rfl d v R rfl
    exact ⟨k,p,hp,Or.inr ⟨by omega,d,v,R,hd,hP⟩⟩
  · exact ⟨i,t,ht,Or.inl ⟨hi,he⟩⟩

#print axioms aPreparatoryEarlierTransportOrE

inductive CriticalFPairTail : List (TokL × Nat) → Prop
  | x (L : List (TokL × Nat)) : CriticalFPairTail ((.Z,0)::(.O,0)::L)
  | even (L : List (TokL × Nat)) : WordRunMatch EvenOddRuns L → CriticalFPairTail ((.Z,0)::L)
  | oneWord (j : Nat) (L : List (TokL × Nat)) : j%2=0 →
      CriticalFPairTail ((.W,0)::(.O,j)::L)

private theorem pairPrepCannotHaveOneOdd (j : Nat) (L : List (TokL × Nat))
    (h : j%2=0) (hp : APreparesBothOddLeft ((.O,0)::(.W,0)::(.O,j)::L)) : False := by
  rcases hp with ⟨_,he,_⟩ | ⟨k,T,he,ht⟩
  · simp at he
  · simp only [List.cons.injEq,Prod.mk.injEq,true_and] at he
    obtain ⟨rfl,rfl⟩ := he
    exact ht.elim (by omega) (fun hno => hno ⟨j,L,rfl,h⟩)

private theorem fPairPushThreeInverse (k : Nat) (L : List (TokL × Nat))
    (h : APreparesBothOddLeft (pushOL 1 (pushZ1L (pushOL 3 (tailWL k L))))) :
    CriticalFPairTail ((.W,k)::L) := by
  cases k with
  | succ k =>
    have h' : APreparesBothOddLeft ((.O,0)::(.W,0)::(.O,0)::(.W,k)::L) := h
    exact (pairPrepCannotHaveOneOdd 0 _ rfl h').elim
  | zero =>
    rcases L with _ | ⟨⟨t,j⟩,L⟩
    · exact (pairPrepCannotHaveOneOdd 0 _ rfl h).elim
    cases t with
    | W => exact (pairPrepCannotHaveOneOdd 0 _ rfl h).elim
    | Z => exact (pairPrepCannotHaveOneOdd 0 _ rfl h).elim
    | O =>
      change APreparesBothOddLeft ((.O,0)::(.W,0)::(.O,j+1)::L) at h
      by_cases hj : j%2=0
      · exact .oneWord _ _ hj
      · exact (pairPrepCannotHaveOneOdd (j+1) L (by omega) h).elim

private theorem fPairPushOneInverse (k : Nat) (L : List (TokL × Nat))
    (hv : validSideL ((.Z,k)::L)=true)
    (h : APreparesBothOddLeft (pushOL 1 (pushZ1L (pushOL 1 (tailZL k L))))) :
    CriticalFPairTail ((.Z,k)::L) := by
  cases k with
  | succ k =>
    change APreparesBothOddLeft ((.O,0)::(.Z,0)::(.O,0)::(.Z,k)::L) at h
    rcases h with ⟨T,he,hw⟩ | ⟨_,_,he,_⟩
    · have hT := (List.cons.inj (List.cons.inj (List.cons.inj he).2).2).2
      subst T
      exact hw.elim
    · simp at he
  | zero =>
    rcases L with _ | ⟨⟨t,j⟩,L⟩
    · change APreparesBothOddLeft [(TokL.O,0),(.Z,0),(.O,0)] at h
      exact (by
        rcases h with ⟨T,he,hw⟩ | ⟨_,_,he,_⟩
        · have hT := (List.cons.inj (List.cons.inj (List.cons.inj he).2).2).2
          subst T
          exact hw.elim
        · simp at he)
    cases t with
    | Z => simp [validSideL] at hv
    | O =>
      cases j with
      | zero => exact .x _
      | succ j => simp [validSideL] at hv
    | W =>
      change APreparesBothOddLeft ((.O,0)::(.Z,0)::(.O,0)::(.W,j)::L) at h
      rcases h with ⟨T,he,hw⟩ | ⟨_,_,he,_⟩
      · have hT := (List.cons.inj (List.cons.inj (List.cons.inj he).2).2).2
        subst T
        exact .even _ hw
      · simp at he

/-- Left inverse of the one-left-1 F transfer followed by the single-zero
B write. It keeps all run counts and the deeper tail unrestricted. -/
theorem fPairTransportLeftInverse (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (s : Config) (hv : validSideL ((.O,0)::L)=true)
    (hs : stepMacro ⟨.mFL,(.O,0)::L,R⟩ = some s)
    (h : APreparesBothOddLeft (pushOL 1 (pushZ1L s.L))) : CriticalFPairTail L := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · simp [stepMacro] at hs
    subst s
    change APreparesBothOddLeft [(TokL.O,0),(.Z,0),(.O,0)] at h
    rcases h with ⟨T,he,hw⟩ | ⟨_,_,he,_⟩
    · have hT := (List.cons.inj (List.cons.inj (List.cons.inj he).2).2).2
      subst T
      exact hw.elim
    · simp at he
  cases t with
  | O => simp [stepMacro] at hs
  | Z =>
    simp [stepMacro] at hs
    subst s
    exact fPairPushOneInverse k L (validAfterOZ _ _ _ hv) h
  | W =>
    simp [stepMacro] at hs
    subst s
    exact fPairPushThreeInverse k L h

#print axioms fPairTransportLeftInverse

private theorem criticalFPairNotLongWord (k : Nat) (L : List (TokL × Nat)) :
    ¬ CriticalFPairTail ((.W,k+1)::L) := by
  intro h; cases h

private theorem wPushAgainLong (k : Nat) (L : List (TokL × Nat)) :
    ∃ j T, pushWL (k+1) (pushWL 1 L) = (.W,j+1)::T := by
  obtain ⟨d,T,h⟩ := wLeftPositive 0 L
  rw [h]
  exact ⟨d+k,T,rfl⟩

private theorem bZThenLongOImpossible (c d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : RightLanguage ⟨.mBR,L,(.O,c)::(.Z,0)::(.O,d+1)::R⟩) : False := by
  cases h with | pure _ ht => simp [pureR] at ht

private theorem ePushOneOrZeroCannotLong (R T : List (TokR × Nat)) (j : Nat)
    (hw : WTop R) :
    pushOR 1 R ≠ (.O,j+1)::T ∧ pushOR 1 (pushZ1R R) ≠ (.O,j+1)::T := by
  obtain ⟨k,S,rfl⟩ := hw
  constructor <;> simp [pushOR,pushZ1R]

/-- A left tail selected by the F-pair inverse cannot coexist with a
long right O at A. The right-only property is used on the earlier prefix. -/
theorem aCriticalFPairNoLongRight {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode = .mAR) (L : List (TokL × Nat)) (j : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::L) (hc : CriticalFPairTail L) (hr : s.R=(.O,j+1)::R) : False := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hreach := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hreach canonical guarded
    have hzno := cNoZeroLeftFromRoot p hreach canonical guarded
    have hAO := aAtLeastTwoHasRightOFromRoot p hreach guarded
    have hAL := aLeftFromRoot p hreach
    have hEW := eRightFromRoot p hreach guarded
    have hRV := rightLanguageBeforeObstruction hp canonical guarded (fun i hi u hu => ho i (by omega) u hu)
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      rename_i _ d Rt hparity
      obtain ⟨a,T',he⟩ := hAL rfl
      cases a with
      | zero =>
        change T = _ at he
        subst T
        obtain ⟨j',Q,hh⟩ := wPushAgainLong (2*(d/2)) T'
        change pushOL 1 (pushWL (_+1) (pushWL 1 T')) = _ at hl
        rw [hh] at hl
        have hlast := (List.cons.inj hl).2
        change ((.W,j'+1)::Q : List (TokL × Nat)) = L at hlast
        subst L
        exact criticalFPairNotLongWord _ _ hc
      | succ a =>
        obtain ⟨b,U,hS⟩ := hAO rfl ⟨a,T',he⟩
        cases hS
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr
           rw [hr] at hRV
           exact bZThenLongOImpossible _ _ _ _ hRV)
        | (simp at hl
           subst L
           cases hc)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hcno rfl ⟨_,_,rfl⟩).elim
        | exact (hzno rfl ⟨_,_,rfl⟩).elim
        | exact (pushOL3NotSingle _ _ hl).elim
        | (simp at hl
           subst L
           cases hc)
    | mEL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ePushOneOrZeroCannotLong _ _ _ (hEW rfl)).1 hr
        | exact (ePushOneOrZeroCannotLong _ _ _ (hEW rfl)).2 hr
        | (obtain ⟨w,T,hT⟩ := hEW rfl
           change S = _ at hT
           subst S
           simp at hr)
    | mFL => macro_cases hs into s <;> contradiction

#print axioms aCriticalFPairNoLongRight

theorem macroAtStepTo {n : Nat} {s t : Config} (hs : MacroAt n s) (ht : MacroAt (n+1) t) :
    stepMacro s = some t := by
  cases ht with
  | @next k u v hu hstep =>
    have he := macroAtUnique hs hu
    simpa [he] using hstep

inductive CriticalBPairHead : List (TokL × Nat) → Prop
  | one (L : List (TokL × Nat)) : CriticalBPairHead ((.O,0)::L)
  | even (L : List (TokL × Nat)) : WordRunMatch EvenOddRuns L → CriticalBPairHead L
  | tall (j : Nat) (L : List (TokL × Nat)) : j%2=0 → CriticalBPairHead ((.O,j+2)::L)

private theorem criticalPairNotLongZero (k : Nat) (L : List (TokL × Nat)) :
    ¬ CriticalFPairTail ((.Z,k+1)::L) := by
  intro h; cases h

private theorem criticalPairZWordInverse (w : Nat) (L : List (TokL × Nat))
    (hf : CriticalFPairTail ((.Z,0)::(.W,w)::L)) :
    WordRunMatch EvenOddRuns ((.W,w)::L) := by
  cases hf with | even _ h => exact h

private theorem criticalPairWordInverse (k j : Nat) (L : List (TokL × Nat))
    (hf : CriticalFPairTail ((.W,k)::(.O,j)::L)) : k=0 ∧ j%2=0 := by
  cases hf with | oneWord _ _ h => exact ⟨rfl,h⟩

private theorem criticalPairFromOneZero (L : List (TokL × Nat))
    (hv : validSideL L=true) (hf : CriticalFPairTail (pushZ1L L)) : CriticalBPairHead L := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · cases hf
  cases t with
  | Z => exact (criticalPairNotLongZero _ _ hf).elim
  | W => exact .even _ (criticalPairZWordInverse _ _ hf)
  | O =>
    rcases k with _ | _ | k
    · exact .one _
    · change CriticalFPairTail (pushWL 1 L) at hf
      rcases L with _ | ⟨⟨t,j⟩,L⟩
      · change CriticalFPairTail [(TokL.W,0)] at hf
        cases hf
      cases t with
      | O => exact (adjacentL _ _ _ hv).elim
      | Z =>
        change CriticalFPairTail ((.W,0)::(.Z,j)::L) at hf
        cases hf
      | W =>
        change CriticalFPairTail ((.W,j+1)::L) at hf
        exact (criticalFPairNotLongWord _ _ hf).elim
    · exact .tall k L (criticalPairWordInverse _ _ _ hf).2

private theorem criticalPairFromManyZeros (d : Nat) (L : List (TokL × Nat))
    (hno : ¬ OTop L) (hf : CriticalFPairTail (pushZL (d+2) L)) : False := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · cases hf
  cases t with
  | O => exact hno ⟨k,L,rfl⟩
  | Z =>
    change CriticalFPairTail ((.Z,k+1+d+1)::L) at hf
    exact criticalPairNotLongZero _ _ hf
  | W => exact criticalPairNotLongZero _ _ hf

private theorem bCriticalPairWriteInverse (c d v : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (s : Config) (hv : validSideL L = true)
    (hb : ¬ BadBZeroWrite ⟨.mBR,L,(.O,c)::(.W,d+1)::(.O,v)::R⟩)
    (hs : stepMacro ⟨.mBR,L,(.O,c)::(.W,d+1)::(.O,v)::R⟩ = some s)
    (hm : s.mode = .mFL) (T : List (TokL × Nat)) (hl : s.L=(.O,0)::T)
    (hf : CriticalFPairTail T) : c=0 ∧ CriticalBPairHead L := by
  rcases L with _ | ⟨l,L⟩
  · macro_cases hs into s <;> contradiction
  · have he : pushOL 1 (pushZL (c+1) (l::L))=(.O,0)::T := by
      exact (congrArg GLCState.L (Option.some.inj hs)).trans hl
    have hZ := pushOL1SingleExposes _ _ he
    have ht : CriticalFPairTail (pushZL (c+1) (l::L)) := hZ.symm ▸ hf
    cases c with
    | zero => exact ⟨rfl,criticalPairFromOneZero _ hv ht⟩
    | succ c => exact (criticalPairFromManyZeros c _
        (fun ho => hb ⟨rfl,ho,_,_,rfl⟩) ht).elim

#print axioms bCriticalPairWriteInverse

inductive CriticalBPairSource : Config → Prop
  | source (d v : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      d%2=0 → CriticalBPairHead L →
      CriticalBPairSource ⟨.mBR,L,(.O,0)::(.W,d+1)::(.O,v)::R⟩

theorem aPreparatoryEarlierCriticalBOrE {n : Nat} {s : Config} (h : MacroAt n s) (ha : ABuildsBothOddSweep s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n) :
    ∃ i t, MacroAt i t ∧ ((i+1=n ∧ EBeforeAPreparesBothOdd t) ∨ (i+3=n ∧ CriticalBPairSource t)) := by
  obtain ⟨i,t,hi,ht,hb | he⟩ := aPreparatoryEarlierBPairOrEBare h ha canonical guarded ho
  · obtain ⟨hm,d,v,R,hR,hd,hfinal⟩ := hb
    have hoi : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    obtain ⟨j,L,hj,hF⟩ := bTransportWithWordNeedsFOne ht canonical guarded hoi hm d v R hR
    let f : Config := ⟨.mFL,(.O,0)::L,(.Z,0)::(.O,0)::(.W,d)::(.O,v)::R⟩
    change MacroAt j f at hF
    have ht' : MacroAt (j+1) t := hj.symm ▸ ht
    have hFB := macroAtStepTo hF ht'
    have hPrep : APreparesBothOddLeft (pushOL 1 (pushZ1L t.L)) := by
      rw [← hfinal]
      cases ha with | prepares d v S R hS hd => exact hS
    have hcritical := fPairTransportLeftInverse L f.R t (canonical _ (macroAtReach hF)).1 hFB hPrep
    have hoj : NoAShortObstructionBefore j := fun k hk u hu => ho k (by omega) u hu
    obtain ⟨k,p,hk,hp,hP⟩ := fPairWordTransportNeedsSource hF canonical guarded hoj rfl d v R rfl
    have hF' : MacroAt (k+1) f := hk.symm ▸ hF
    have hPF := macroAtStepTo hp hF'
    have hok : NoAShortObstructionBefore k := fun l hl u hu => ho l (by omega) u hu
    cases hP with
    | fromA T =>
      change some { mode := .mFL, L := T, R := f.R } = some f at hPF
      have hT := congrArg GLCState.L (Option.some.inj hPF)
      exact (aCriticalFPairNoLongRight hp canonical guarded hok rfl L 0 _ hT hcritical rfl).elim
    | fromB c T =>
      have hr := macroAtReach hp
      obtain ⟨rfl,hhead⟩ := bCriticalPairWriteInverse c d v T R f
        (canonical _ hr).1 (root_not_bad_b_zero_write _ hr canonical guarded) hPF rfl L rfl hcritical
      exact ⟨k,_,hp,Or.inr ⟨by omega,.source d v T R hd hhead⟩⟩
  · exact ⟨i,t,ht,Or.inl ⟨hi,he⟩⟩

#print axioms aPreparatoryEarlierCriticalBOrE

theorem bRightWordMustComeFromFOne {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode = .mBR) (d : Nat) (R : List (TokR × Nat))
    (hr : s.R=(.O,0)::(.W,d)::R) :
    ∃ i L, i+1=n ∧ MacroAt i ⟨.mFL,(.O,0)::L,(.W,d)::R⟩ ∧
      stepMacro ⟨.mFL,(.O,0)::L,(.W,d)::R⟩ = some s := by
  cases h with
  | root => simp [macroRoot] at hr
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hreach := macroAtReach hp
    have hRL := rightLanguageBeforeObstruction hp canonical guarded hprefix
    have hg := guarded _ hreach
    have hv := (canonical _ hreach).2
    rcases p with ⟨m,L,T⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr
           rw [hr] at hRL
           exact (badZORightAtA _ _ _ _ hRL).elim)
        | (have he := pushRightOneInv _ _ hr
           rw [he] at hv
           exact (adjacentWordR _ _ _ hv).elim)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (dsimp only at hr
           rw [hr] at hRL
           exact (badSecondZORightAtB _ _ _ _ _ hRL).elim)
        | (have he := pushRightOneInv _ _ hr
           rw [he] at hv
           simp [validSideR] at hv)
    | mCL =>
      obtain ⟨a,T',rfl⟩ := cGuardRightO L T hg
      macro_cases hs into s <;> try contradiction
      simp [pushOR] at hr
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,S,hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change L = _ at hL
      subst L
      have hn : startsOR T=false := by
        rcases T with _ | ⟨⟨t,j⟩,Rt⟩
        · rfl
        cases t with
        | Z => rfl
        | W => rfl
        | O => exact (fGuardNoRightO _ _ _ hg).elim
      rcases ha with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 S T s rfl hs
        have hT := pushOneOnNonOInv T _ hn (hproj.symm.trans hr)
        subst T
        exact ⟨k,S,rfl,hp,hs⟩
      · obtain ⟨_,hproj⟩ := fRightProj 2 S T s rfl hs
        change s.R=pushOR 1 (push01PairsR 1 T) at hproj
        rw [fPairWrite _ hn,hr] at hproj
        simp at hproj

private theorem fPairTransportAlwaysO (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (s : Config) (hs : stepMacro ⟨.mFL,(.O,0)::L,R⟩ = some s) : OTop s.L := by
  macro_cases hs into s
  all_goals first
    | exact oPushPositive 0 _
    | exact oPushPositive 2 _
    | exact ⟨0,[],rfl⟩

theorem criticalBPairSourceHasOddOneHead {n : Nat} {s : Config} (h : MacroAt n s) (hc : CriticalBPairSource s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n) : OddOTop s.L := by
  cases hc with
  | source d v L R hd hL =>
    obtain ⟨i,T,hi,hF,hs⟩ := bRightWordMustComeFromFOne h canonical guarded ho rfl (d+1) _ rfl
    have hO := fPairTransportAlwaysO _ _ _ hs
    change OTop L at hO
    cases hL with
    | one T => exact ⟨0,T,rfl,rfl⟩
    | tall k T hk => exact ⟨k+2,T,rfl,by omega⟩
    | even T hW =>
      obtain ⟨j,L,rfl⟩ := hO
      exact hW.elim

#print axioms criticalBPairSourceHasOddOneHead

private theorem pushWNonempty (k : Nat) (L : List (TokL × Nat)) (h : L ≠ []) :
    pushWL k L ≠ [] := by
  cases k with
  | zero => exact h
  | succ k => obtain ⟨j,T,he⟩ := wLeftPositive k L; rw [he]; simp

private theorem aWordSweepLeftNonempty (k : Nat) (L : List (TokL × Nat)) (h : OTop L) :
    pushWL k (pushZ1L (pushOL 1 L)) ≠ [] := by
  obtain ⟨j,T,rfl⟩ := h
  apply pushWNonempty
  cases j with
  | zero => obtain ⟨v,S,h⟩ := wLeftPositive 0 T; change pushWL 1 T ≠ []; rw [h]; simp
  | succ j => simp [pushOL,pushZ1L]

/-- At every blank-reachable B with empty left, the right begins at least
two ones. Such a B can only have just popped the last left one from C. -/
theorem bEmptyRightLongFromRoot (s : Config) (h : MacroReach s)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mBR) (hl : s.L=[]) : ∃ c R, s.R=(.O,c+1)::R := by
  cases h with
  | root => simp [macroRoot] at hl
  | @next p s hp hs =>
    have hAL := aLeftFromRoot p hp
    have hg := guarded _ hp
    rcases p with ⟨m,L,R⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (aWordSweepLeftNonempty _ _ (hAL rfl) hl).elim
        | (obtain ⟨k,T,hT⟩ := oPushPositive 0 L
           change pushOL 1 L = [] at hl
           rw [hT] at hl
           cases hl)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (obtain ⟨k,T,hT⟩ := oPushPositive 1 _
           rw [hT] at hl
           cases hl)
        | (simp at hl)
    | mCL =>
      obtain ⟨k,T,rfl⟩ := cGuardRightO L R hg
      macro_cases hs into s <;> try contradiction
      exact ⟨k,T,rfl⟩
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (obtain ⟨k,T,hT⟩ := oPushPositive 0 _
           rw [hT] at hl
           cases hl)
        | (obtain ⟨k,T,hT⟩ := oPushPositive 2 _
           rw [hT] at hl
           cases hl)
        | (simp at hl)

private theorem pushAnyOneOnEWord (R : List (TokR × Nat)) (h : WTop R) :
    (∃ T, pushOR 1 R=(.O,0)::T) ∧ (∃ T, pushOR 1 (pushZ1R R)=(.O,0)::T) := by
  obtain ⟨k,T,rfl⟩ := h
  exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

/-- At a blank-reachable C with empty left, the right begins exactly
one one. This has no short A/F premise. -/
theorem cEmptyRightOneFromRoot (s : Config) (h : MacroReach s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mCL) (hl : s.L=[]) : ∃ R, s.R=(.O,0)::R := by
  cases h with
  | root => cases hm
  | @next p s hp hs =>
    have hcno := cNoLongLeftFromRoot p hp canonical guarded
    have hb := bEmptyRightLongFromRoot p hp guarded
    have hw := eRightFromRoot p hp guarded
    rcases p with ⟨m,L,R⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨k,T,hT⟩ := oPushPositive 0 L
      change pushOL 1 L = [] at hl
      rw [hT] at hl
      cases hl
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (change L = [] at hl
           obtain ⟨c,T,hT⟩ := hb rfl hl
           cases hT)
        | (obtain ⟨k,T,hT⟩ := oPushPositive 1 _
           rw [hT] at hl
           cases hl)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals exact (hcno rfl ⟨0,_,rfl⟩).elim
    | mEL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (pushAnyOneOnEWord _ (hw rfl)).1
        | exact (pushAnyOneOnEWord _ (hw rfl)).2
    | mFL => macro_cases hs into s <;> contradiction

#print axioms bEmptyRightLongFromRoot
#print axioms cEmptyRightOneFromRoot

private theorem threeMiddleOnesCore : ∀ r : Fin 22, ∀ a b : Bool,
    (let x := dfaStep r 1
     let w := if a then dfaStepW x else dfaStepW (dfaStepW x)
     let y := dfaStep (dfaStep (dfaStep w 1) 1) 1
     let z := if b then dfaStepW y else dfaStepW (dfaStepW y)
     z=2 ∨ z=4) := by decide

private theorem threeMiddleOnesStates (R : List (TokR × Nat)) (k d j : Nat) :
    dfaR ((.W,k)::(.O,2)::(.W,d)::(.O,j)::R)=2 ∨
    dfaR ((.W,k)::(.O,2)::(.W,d)::(.O,j)::R)=4 := by
  obtain ⟨r,hr⟩ := rightRunIsOne j R
  let f (z : Fin 22) :=
    dfaStepRec (dfaStep (dfaStep (dfaStep (dfaStepRec z TokR.W d) 1) 1) 1) TokR.W k
  change f (dfaR ((.O,j)::R)) = 2 ∨ f (dfaR ((.O,j)::R)) = 4
  rw [hr]
  cases k <;> cases d
  · exact threeMiddleOnesCore r true true
  · exact threeMiddleOnesCore r false true
  · exact threeMiddleOnesCore r true false
  · exact threeMiddleOnesCore r false false

private theorem aRejectsStatesTwoFour : ∀ l : Fin 8, ∀ r : Fin 22, (r=2 ∨ r=4) →
    accMode .mAR l r=false := by decide

theorem aGuardNoWordOverThreeWord (L : List (TokL × Nat)) (R : List (TokR × Nat)) (k d j : Nat) :
    accMode .mAR (dfaL L) (dfaR ((.W,k)::(.O,2)::(.W,d)::(.O,j)::R))=false :=
  aRejectsStatesTwoFour _ _ (threeMiddleOnesStates R k d j)

private theorem bEmptyRejectsOverThreeWords (R : List (TokR × Nat)) (c k d j : Nat) :
    accMode .mBR (dfaL []) (dfaR ((.O,c)::(.W,k)::(.O,2)::(.W,d)::(.O,j)::R))=false := by
  have hr := threeMiddleOnesStates R k d j
  let r := dfaR ((.W,k)::(.O,2)::(.W,d)::(.O,j)::R)
  change accMode .mBR 0 (dfaStepRec r .O c) = false
  rcases c with _ | _ | c
  · exact bEmptyRejectsOverTwoWordsCore r 0 hr
  · exact bEmptyRejectsOverTwoWordsCore r 1 hr
  · by_cases hp : c%2 == 0
    · simpa [dfaStepRec,hp] using bEmptyRejectsOverTwoWordsCore r 2 hr
    · simpa [dfaStepRec,hp] using bEmptyRejectsOverTwoWordsCore r 3 hr

/-- On the short prefix, the A right precursor that could manufacture
an even W/O at F cannot occur with a single O on the left. -/
theorem aOneNoRightThreeWord {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode = .mAR) (L : List (TokL × Nat)) (d v : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::L) (hr : s.R=(.O,2)::(.W,d)::(.O,v)::R) : False := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hreach := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hreach canonical guarded
    have hzno := cNoZeroLeftFromRoot p hreach canonical guarded
    have hCE := cEmptyRightOneFromRoot p hreach canonical guarded
    have hEW := eRightFromRoot p hreach guarded
    have hRV := rightLanguageBeforeObstruction hp canonical guarded (fun i hi u hu => ho i (by omega) u hu)
    have hG := guarded _ hreach
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      dsimp only at hr
      rw [hr] at hG
      rw [aGuardNoWordOverThreeWord] at hG
      contradiction
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr
           rw [hr] at hRV
           exact bZThenLongOImpossible _ _ _ _ hRV)
        | (dsimp only at hr
           rw [hr] at hG
           rw [bEmptyRejectsOverThreeWords] at hG
           contradiction)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hcno rfl ⟨_,_,rfl⟩).elim
        | exact (hzno rfl ⟨_,_,rfl⟩).elim
        | exact (pushOL3NotSingle _ _ hl).elim
        | (obtain ⟨U,hU⟩ := hCE rfl rfl
           dsimp only at hU hr
           rw [hU] at hr
           simp at hr)
    | mEL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ePushOneOrZeroCannotLong _ _ _ (hEW rfl)).1 hr
        | exact (ePushOneOrZeroCannotLong _ _ _ (hEW rfl)).2 hr
        | (obtain ⟨w,T,hT⟩ := hEW rfl
           change S = _ at hT
           subst S
           simp at hr)
    | mFL => macro_cases hs into s <;> contradiction

#print axioms aOneNoRightThreeWord

private theorem pushOneWordLongInverse (d v : Nat) (R Rt : List (TokR × Nat))
    (h : pushWR 1 R=(.W,d+1)::(.O,v)::Rt) : R=(.W,d)::(.O,v)::Rt := by
  rcases R with _ | ⟨⟨t,k⟩,R⟩
  · simp [pushWR] at h
  cases t with
  | O => simp [pushWR] at h
  | Z => simp [pushWR] at h
  | W =>
    simp [pushWR] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl

private theorem aWriteEvenRightWord (c d v : Nat) (R Rt : List (TokR × Nat))
    (hv : validSideR ((.O,c)::R)=true)
    (h : pushZ1R (tailOR c R)=(.W,d+1)::(.O,v)::Rt) :
    c=2 ∧ R=(.W,d)::(.O,v)::Rt := by
  rcases c with _ | _ | _ | c
  · exact (writeZeroOnNonOneIsNoW R (notOAfterO 0 R hv) ⟨d+1,_,h⟩).elim
  · simp [pushZ1R,tailOR] at h
  · exact ⟨rfl,pushOneWordLongInverse d v R Rt h⟩
  · change (TokR.W,0)::(.O,c)::R = _ at h
    simp at h

private theorem bWriteEvenRightWord (e d v : Nat) (R Rt : List (TokR × Nat))
    (h : pushZ1R (pushOR 1 (tailWR e R))=(.W,d+1)::(.O,v)::Rt) :
    e=0 ∧ R=(.O,0)::(.W,d)::(.O,v)::Rt := by
  cases e with
  | succ e => simp [tailWR,pushOR,pushZ1R] at h
  | zero =>
    change pushZ1R (pushOR 1 R)=_ at h
    rcases R with _ | ⟨⟨t,k⟩,R⟩
    · simp [pushOR,pushZ1R] at h
    cases t with
    | Z => simp [pushOR,pushZ1R] at h
    | W => simp [pushOR,pushZ1R] at h
    | O =>
      cases k with
      | zero => exact ⟨rfl,congrArg (fun T => (.O,0)::T) (pushOneWordLongInverse d v R Rt h)⟩
      | succ k =>
        change (TokR.W,0)::(.O,k)::R = _ at h
        simp at h

private theorem bRejectsFour : ∀ l : Fin 8, accMode .mBR l 4=false := by decide

private theorem twoOnesOverTwoFourCore : ∀ r : Fin 22, ∀ k : Fin 3,
    (r=2 ∨ r=4) →
    (match k.val with
    | 0 => dfaStep (dfaStep r 1) 1
    | 1 => dfaStep (dfaStep (dfaStep r 1) 1) 1
    | _ => dfaStep (dfaStep (dfaStep (dfaStep r 1) 1) 1) 1) = 4 := by decide

private theorem bGuardOneOverOneWord (L : List (TokL × Nat)) (R : List (TokR × Nat)) (c d v : Nat)
    (h : accMode .mBR (dfaL L) (dfaR ((.O,c)::(.W,0)::(.O,0)::(.W,d)::(.O,v)::R))=true) :
    c=0 := by
  have hr := twoWordRightStates R 0 d v
  let r := dfaR ((.W,0)::(.O,0)::(.W,d)::(.O,v)::R)
  change accMode .mBR (dfaL L) (dfaStepRec r .O c)=true at h
  cases c with
  | zero => rfl
  | succ c =>
    have he : dfaStepRec r .O (c+1)=4 := by
      cases c with
      | zero => exact twoOnesOverTwoFourCore r 0 hr
      | succ c =>
        by_cases hp : c%2 == 0
        · simpa [dfaStepRec,hp] using twoOnesOverTwoFourCore r 1 hr
        · simpa [dfaStepRec,hp] using twoOnesOverTwoFourCore r 2 hr
    rw [he,bRejectsFour] at h
    contradiction


inductive BEvenWordRBody (d v : Nat) (R : List (TokR × Nat)) : Config → Prop
  | start (L : List (TokL × Nat)) :
      BEvenWordRBody d v R ⟨.mBR,L,(.O,0)::(.W,0)::(.O,0)::(.W,d)::(.O,v)::R⟩

/-- Only B can produce the even right word of an F with left O1 on the
short prefix. Its right clock reads O1/W1/O1 and a remaining W/O suffix. -/
theorem fOneEvenRightWordNeedsB {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode = .mFL) (L : List (TokL × Nat)) (d v : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::L) (hr : s.R=(.W,d+1)::(.O,v)::R) :
    ∃ i t, i+1=n ∧ MacroAt i t ∧ BEvenWordRBody d v R t ∧ stepMacro t = some s := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hre := macroAtReach hp
    have hv := (canonical _ hre).2
    have hg := guarded _ hre
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨rfl,rfl⟩ := aWriteEvenRightWord _ d v _ R hv hr
      exact (aOneNoRightThreeWord hp canonical guarded hprefix rfl L d v R hl rfl).elim
    | mBR =>
      have hstep := hs
      macro_cases hs into s <;> try contradiction
      have hAux (c e : Nat) (Tl : List (TokL × Nat)) (Rt : List (TokR × Nat))
          (hg : accMode .mBR (dfaL Tl) (dfaR ((.O,c)::(.W,e)::Rt))=true)
          (hr : pushZ1R (pushOR 1 (tailWR e Rt))=(.W,d+1)::(.O,v)::R) :
          e=0 ∧ Rt=(.O,0)::(.W,d)::(.O,v)::R ∧ c=0 := by
        obtain ⟨rfl,rfl⟩ := bWriteEvenRightWord e d v Rt R hr
        exact ⟨rfl,rfl,bGuardOneOverOneWord _ _ _ _ _ hg⟩
      obtain ⟨he,hR,hc⟩ := hAux _ _ _ _ hg hr
      subst_vars
      exact ⟨k,_,rfl,hp,.start _,hstep⟩
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,T',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change T = _ at hL
      subst T
      rcases ha with rfl | rfl <;> macro_cases hs into s <;> contradiction

#print axioms fOneEvenRightWordNeedsB

private theorem bNonOnesOverWordPairCore : ∀ l : Fin 8, ∀ r : Fin 22, (r=2 ∨ r=4) →
    accMode .mBR 0 (dfaStep r 1)=false ∧
    accMode .mBR (rStepW l) (dfaStep r 1)=false ∧
    accMode .mBR (rPush l 0) (dfaStep r 1)=false ∧
    accMode .mBR (rPush (rPush l 0) 0) (dfaStep r 1)=false := by decide

private theorem bEvenWordBodyNeedsO (d v : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : accMode .mBR (dfaL L) (dfaR ((.O,0)::(.W,0)::(.O,0)::(.W,d)::(.O,v)::R))=true) :
    OTop L := by
  let r := dfaR ((.W,0)::(.O,0)::(.W,d)::(.O,v)::R)
  have hr := twoWordRightStates R 0 d v
  change accMode .mBR (dfaL L) (dfaStep r 1)=true at h
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · change accMode .mBR 0 (dfaStep r 1)=true at h
    rw [(bNonOnesOverWordPairCore 0 r hr).1] at h; contradiction
  have hh := bNonOnesOverWordPairCore (dfaL L) r hr
  cases t with
  | O => exact ⟨k,L,rfl⟩
  | W =>
    change accMode .mBR (rStepW (dfaL L)) (dfaStep r 1)=true at h
    rw [hh.2.1] at h
    contradiction
  | Z =>
    cases k with
    | zero =>
      change accMode .mBR (rPush (dfaL L) 0) (dfaStep r 1)=true at h
      rw [hh.2.2.1] at h
      contradiction
    | succ k =>
      change accMode .mBR (rPush (rPush (dfaL L) 0) 0) (dfaStep r 1)=true at h
      rw [hh.2.2.2] at h
      contradiction

def EvenOTop (L : List (TokL × Nat)) : Prop :=
  ∃ k T, L=(.O,k+1)::T ∧ k%2=0

private theorem oddOTopOfO (k : Nat) (L : List (TokL × Nat))
    (h : OddOTop ((.O,k)::L)) : k%2=0 := by
  obtain ⟨j,T,he,hj⟩ := h
  have hh := (Prod.mk.inj (List.cons.inj he).1).2
  exact hh.symm ▸ hj

/-- On this B/F/B return the original B must have an even O head
if the later B has an odd O head. The pinned guard forces an O head
at the original B, independently of any induction hypothesis. -/
theorem bEvenWordBodyLeftParity (d v : Nat) (s f t : Config) (R : List (TokR × Nat))
    (hb : BEvenWordRBody d v R s)
    (hg : accMode s.mode (dfaL s.L) (dfaR s.R)=true)
    (hs : stepMacro s=some f) (hf : stepMacro f=some t) (ht : OddOTop t.L) :
    EvenOTop s.L := by
  cases hb with
  | start L =>
    obtain ⟨k,T,rfl⟩ := bEvenWordBodyNeedsO d v L R hg
    cases k with
    | zero =>
      have he : f=⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::T,(.W,d+1)::(.O,v)::R⟩ :=
        (Option.some.inj hs).symm
      subst f
      have ht' : t=⟨.mBR,(.O,1)::T,(.O,0)::(.W,d+1)::(.O,v)::R⟩ :=
        (Option.some.inj hf).symm
      subst t
      have hbad := oddOTopOfO 1 T ht
      omega
    | succ k =>
      cases k with
      | zero => exact ⟨0,T,rfl,rfl⟩
      | succ k =>
        have he : f=⟨.mFL,(.O,0)::(.W,0)::(.O,k)::T,(.W,d+1)::(.O,v)::R⟩ :=
          (Option.some.inj hs).symm
        subst f
        have ht' : t=⟨.mBR,(.O,k+3)::T,(.O,0)::(.W,d+1)::(.O,v)::R⟩ :=
          (Option.some.inj hf).symm
        subst t
        have hparity := oddOTopOfO (k+3) T ht
        exact ⟨k+1,T,rfl,by omega⟩

theorem aPreparatoryEarlierEvenBOrE {n : Nat} {s : Config} (h : MacroAt n s) (ha : ABuildsBothOddSweep s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n) :
    ∃ i t, MacroAt i t ∧ ((i+1=n ∧ EBeforeAPreparesBothOdd t) ∨ (i+5=n ∧
      ∃ d v R, d%2=0 ∧ BEvenWordRBody d v R t ∧ EvenOTop t.L)) := by
  obtain ⟨i,t,ht,hb | he⟩ := aPreparatoryEarlierCriticalBOrE h ha canonical guarded ho
  · exact ⟨i,t,ht,Or.inl hb⟩
  · obtain ⟨hi,hcrit⟩ := he
    have hoi : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hodd := criticalBPairSourceHasOddOneHead ht hcrit canonical guarded hoi
    cases hcrit with
    | source d v L R hd hL =>
      obtain ⟨k,T,hk,hF,hFB⟩ := bRightWordMustComeFromFOne ht canonical guarded hoi rfl (d+1) _ rfl
      have hok : NoAShortObstructionBefore k := fun j hj u hu => ho j (by omega) u hu
      obtain ⟨j,p,hj,hp,hB,hBF⟩ := fOneEvenRightWordNeedsB hF canonical guarded hok rfl T d v R rfl rfl
      exact ⟨j,p,hp,Or.inr ⟨by omega,d,v,R,hd,hB,bEvenWordBodyLeftParity d v p _ _ R
        hB (guarded _ (macroAtReach hp)) hBF hFB hodd⟩⟩

#print axioms aPreparatoryEarlierEvenBOrE

private theorem longOddMiddleStates (R : List (TokR × Nat)) (k q d v : Nat) (hq : q%2=0) :
    dfaR ((.W,k)::(.O,q+2)::(.W,d)::(.O,v)::R)=2 ∨
    dfaR ((.W,k)::(.O,q+2)::(.W,d)::(.O,v)::R)=4 := by
  have he : dfaStepRec (dfaR ((.W,d)::(.O,v)::R)) .O (q+2) =
      dfaStepRec (dfaR ((.W,d)::(.O,v)::R)) .O 2 := by simp [dfaStepRec,hq]
  change dfaStepRec (dfaStepRec _ .O (q+2)) .W k=2 ∨
    dfaStepRec (dfaStepRec _ .O (q+2)) .W k=4
  rw [he]
  exact threeMiddleOnesStates R k d v

private theorem aGuardNoWordOverLongOddWord (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (k q d v : Nat) (hq : q%2=0) :
    accMode .mAR (dfaL L) (dfaR ((.W,k)::(.O,q+2)::(.W,d)::(.O,v)::R))=false :=
  aRejectsStatesTwoFour _ _ (longOddMiddleStates R k q d v hq)

private theorem bEmptyRejectsOverLongOddWords (R : List (TokR × Nat))
    (c k q d v : Nat) (hq : q%2=0) :
    accMode .mBR (dfaL []) (dfaR ((.O,c)::(.W,k)::(.O,q+2)::(.W,d)::(.O,v)::R))=false := by
  have hr := longOddMiddleStates R k q d v hq
  let r := dfaR ((.W,k)::(.O,q+2)::(.W,d)::(.O,v)::R)
  change accMode .mBR 0 (dfaStepRec r .O c) = false
  rcases c with _ | _ | c
  · exact bEmptyRejectsOverTwoWordsCore r 0 hr
  · exact bEmptyRejectsOverTwoWordsCore r 1 hr
  · by_cases hp : c%2 == 0
    · simpa [dfaStepRec,hp] using bEmptyRejectsOverTwoWordsCore r 2 hr
    · simpa [dfaStepRec,hp] using bEmptyRejectsOverTwoWordsCore r 3 hr

theorem aOneNoRightLongOddWord {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode = .mAR) (L : List (TokL × Nat)) (q d v : Nat) (R : List (TokR × Nat)) (hq : q%2=0)
    (hl : s.L=(.O,0)::L) (hr : s.R=(.O,q+2)::(.W,d)::(.O,v)::R) : False := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hreach := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hreach canonical guarded
    have hzno := cNoZeroLeftFromRoot p hreach canonical guarded
    have hCE := cEmptyRightOneFromRoot p hreach canonical guarded
    have hEW := eRightFromRoot p hreach guarded
    have hRV := rightLanguageBeforeObstruction hp canonical guarded (fun i hi u hu => ho i (by omega) u hu)
    have hG := guarded _ hreach
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      dsimp only at hr
      rw [hr] at hG
      rw [aGuardNoWordOverLongOddWord _ _ _ _ _ _ hq] at hG
      contradiction
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr
           rw [hr] at hRV
           exact bZThenLongOImpossible _ _ _ _ hRV)
        | (dsimp only at hr
           rw [hr] at hG
           rw [bEmptyRejectsOverLongOddWords _ _ _ _ _ _ hq] at hG
           contradiction)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hcno rfl ⟨_,_,rfl⟩).elim
        | exact (hzno rfl ⟨_,_,rfl⟩).elim
        | exact (pushOL3NotSingle _ _ hl).elim
        | (obtain ⟨U,hU⟩ := hCE rfl rfl
           dsimp only at hU hr
           rw [hU] at hr
           simp at hr)
    | mEL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ePushOneOrZeroCannotLong _ _ _ (hEW rfl)).1 hr
        | exact (ePushOneOrZeroCannotLong _ _ _ (hEW rfl)).2 hr
        | (obtain ⟨w,T,hT⟩ := hEW rfl
           change S = _ at hT
           subst S
           simp at hr)
    | mFL => macro_cases hs into s <;> contradiction


private theorem pushWOneBeforeOInverse (m d v : Nat) (R Rt : List (TokR × Nat))
    (h : pushWR 1 R=(.W,0)::(.O,m)::(.W,d)::(.O,v)::Rt) :
    R=(.O,m)::(.W,d)::(.O,v)::Rt := by
  rcases R with _ | ⟨⟨t,k⟩,R⟩
  · simp [pushWR] at h
  cases t with
  | W => simp [pushWR] at h
  | Z => simp [pushWR] at h
  | O => exact (List.cons.inj h).2

private theorem aWriteWordOverClockInverse (c m d v : Nat) (R Rt : List (TokR × Nat))
    (hv : validSideR ((.O,c)::R)=true)
    (h : pushZ1R (tailOR c R)=(.W,0)::(.O,m)::(.W,d)::(.O,v)::Rt) :
    c=m+3 ∧ R=(.W,d)::(.O,v)::Rt := by
  rcases c with _ | _ | _ | c
  · exact (writeZeroOnNonOneIsNoW R (notOAfterO 0 R hv) ⟨0,_,h⟩).elim
  · simp [pushZ1R,tailOR] at h
  · have he := pushWOneBeforeOInverse m d v R Rt h
    subst R
    exact (adjacentR _ _ _ hv).elim
  · change (TokR.W,0)::(.O,c)::R = _ at h
    have hh := (Prod.mk.inj (List.cons.inj (List.cons.inj h).2).1).2
    exact ⟨by omega,(List.cons.inj (List.cons.inj h).2).2⟩

private theorem bWriteWordOverClockInverse (e m d v : Nat) (R Rt : List (TokR × Nat))
    (hv : validSideR ((.W,e)::R)=true)
    (h : pushZ1R (pushOR 1 (tailWR e R))=(.W,0)::(.O,m)::(.W,d)::(.O,v)::Rt) :
    e=0 ∧ R=(.O,m+1)::(.W,d)::(.O,v)::Rt := by
  cases e with
  | succ e => simp [tailWR,pushOR,pushZ1R] at h
  | zero =>
    change pushZ1R (pushOR 1 R)=_ at h
    rcases R with _ | ⟨⟨t,k⟩,R⟩
    · simp [pushOR,pushZ1R] at h
    cases t with
    | Z => simp [pushOR,pushZ1R] at h
    | W => simp [pushOR,pushZ1R] at h
    | O =>
      cases k with
      | zero =>
        have he := pushWOneBeforeOInverse m d v R Rt h
        subst R
        simp [validSideR] at hv
      | succ k =>
        change (TokR.W,0)::(.O,k)::R = _ at h
        have hh := (Prod.mk.inj (List.cons.inj (List.cons.inj h).2).1).2
        subst k
        exact ⟨rfl,congrArg (fun T => (.O,m+1)::T) (List.cons.inj (List.cons.inj h).2).2⟩

inductive EvenClockFTail : List (TokL × Nat) → Prop
  | x (L : List (TokL × Nat)) : EvenClockFTail ((.Z,0)::(.O,0)::L)
  | oneWord (j : Nat) (L : List (TokL × Nat)) : j%2=0 →
      EvenClockFTail ((.W,0)::(.O,j)::L)

private theorem evenClockFTailToCritical (L : List (TokL × Nat)) (h : EvenClockFTail L) :
    CriticalFPairTail L := by
  cases h with
  | x L => exact .x L
  | oneWord j L hj => exact .oneWord j L hj

private theorem fPairCanMakeEvenOOnlyCritical (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (s : Config) (hv : validSideL ((.O,0)::L)=true)
    (hs : stepMacro ⟨.mFL,(.O,0)::L,R⟩=some s) (h : EvenOTop s.L) :
    EvenClockFTail L := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · simp [stepMacro] at hs
    subst s
    obtain ⟨j,T,he,_⟩ := h
    simp at he
  cases t with
  | O => simp [stepMacro] at hs
  | Z =>
    simp [stepMacro] at hs
    subst s
    have hv' := validAfterOZ 0 k L hv
    obtain ⟨j,T,he,hj⟩ := h
    cases k with
    | succ k => simp [tailZL,pushOL] at he
    | zero =>
      rcases L with _ | ⟨⟨t,d⟩,L⟩
      · simp [tailZL,pushOL] at he
      cases t with
      | Z => simp [tailZL,pushOL] at he
      | W => simp [tailZL,pushOL] at he
      | O =>
        cases d with
        | zero => exact .x _
        | succ d => simp [validSideL] at hv'
  | W =>
    simp [stepMacro] at hs
    subst s
    obtain ⟨j,T,he,hj⟩ := h
    cases k with
    | succ k => simp [tailWL,pushOL] at he; omega
    | zero =>
      rcases L with _ | ⟨⟨t,d⟩,L⟩
      · simp [tailWL,pushOL] at he; omega
      cases t with
      | Z => simp [tailWL,pushOL] at he; omega
      | W => simp [tailWL,pushOL] at he; omega
      | O =>
        change (TokL.O,d+3)::L = (TokL.O,j+1)::T at he
        have hd := (Prod.mk.inj (List.cons.inj he).1).2
        exact .oneWord d L (by omega)

#print axioms fPairCanMakeEvenOOnlyCritical

private theorem bOnlyOAtEvenMiddleOddResult (d v m : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hm : m%2=1)
    (h : accMode .mBR (dfaL L) (dfaR ((.O,0)::(.W,0)::(.O,m+1)::(.W,d)::(.O,v)::R))=true) :
    OTop L := by
  rcases m with _ | m
  · omega
  · have hm' : m%2=0 := by omega
    let r := dfaR ((.W,0)::(.O,m+2)::(.W,d)::(.O,v)::R)
    have hr : r=2 ∨ r=4 := longOddMiddleStates R 0 m d v hm'
    change accMode .mBR (dfaL L) (dfaStep r 1)=true at h
    rcases L with _ | ⟨⟨t,k⟩,L⟩
    · change accMode .mBR 0 (dfaStep r 1)=true at h
      rw [(bNonOnesOverWordPairCore 0 r hr).1] at h; contradiction
    have hh := bNonOnesOverWordPairCore (dfaL L) r hr
    cases t with
    | O => exact ⟨k,L,rfl⟩
    | W =>
      change accMode .mBR (rStepW (dfaL L)) (dfaStep r 1)=true at h
      rw [hh.2.1] at h
      contradiction
    | Z =>
      cases k with
      | zero =>
        change accMode .mBR (rPush (dfaL L) 0) (dfaStep r 1)=true at h
        rw [hh.2.2.1] at h
        contradiction
      | succ k =>
        change accMode .mBR (rPush (rPush (dfaL L) 0) 0) (dfaStep r 1)=true at h
        rw [hh.2.2.2] at h
        contradiction

private theorem bOnlyOneAtEvenMiddleOddResult (c d v m : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hm : m%2=1)
    (h : accMode .mBR (dfaL L) (dfaR ((.O,c)::(.W,0)::(.O,m+1)::(.W,d)::(.O,v)::R))=true) : c=0 := by
  rcases m with _ | m
  · omega
  · have hm' : m%2=0 := by omega
    let r := dfaR ((.W,0)::(.O,m+2)::(.W,d)::(.O,v)::R)
    have hr : r=2 ∨ r=4 := longOddMiddleStates R 0 m d v hm'
    change accMode .mBR (dfaL L) (dfaStepRec r .O c)=true at h
    cases c with
    | zero => rfl
    | succ c =>
      have he : dfaStepRec r .O (c+1)=4 := by
        cases c with
        | zero => exact twoOnesOverTwoFourCore r 0 hr
        | succ c =>
          by_cases hp : c%2 == 0
          · simpa [dfaStepRec,hp] using twoOnesOverTwoFourCore r 1 hr
          · simpa [dfaStepRec,hp] using twoOnesOverTwoFourCore r 2 hr
      rw [he,bRejectsFour] at h
      contradiction

private theorem bClockEarlierUsesOneAndO (c : Nat) (L T : List (TokL × Nat))
    (hb : c=0 ∨ ¬OTop L) (hl : pushOL 1 (pushZL (c+1) L)=(.O,0)::T)
    (hT : EvenClockFTail T) : c=0 ∧ OTop L := by
  have he := pushOL1SingleExposes _ _ hl
  have hcrit := evenClockFTailToCritical _ hT
  cases c with
  | zero =>
    refine ⟨rfl,?_⟩
    change pushZ1L L = T at he
    have h : EvenClockFTail (pushZ1L L) := he.symm ▸ hT
    rcases L with _ | ⟨⟨t,j⟩,L⟩
    · cases h
    cases t with
    | O => exact ⟨j,L,rfl⟩
    | Z =>
      change EvenClockFTail ((.Z,j+1)::L) at h
      cases h
    | W =>
      change EvenClockFTail ((.Z,0)::(.W,j)::L) at h
      cases h
  | succ c =>
    exact (criticalPairFromManyZeros c _ (hb.resolve_left (by omega)) (he.symm ▸ hcrit)).elim

private theorem clockFlipFromB (k m d v : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (f t : Config)
    (hv : validSideL ((.O,k)::L)=true)
    (hs : stepMacro ⟨.mBR,(.O,k)::L,(.O,0)::(.W,0)::(.O,m+1)::(.W,d)::(.O,v)::R⟩=some f)
    (hf : stepMacro f=some t) :
    ∃ T, t.L=(.O,k+1)::T := by
  let rightF : List (TokR × Nat) := (.W,0)::(.O,m)::(.W,d)::(.O,v)::R
  cases k with
  | zero =>
    have he : f=⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::L,rightF⟩ := (Option.some.inj hs).symm
    subst f
    exact ⟨L,(congrArg GLCState.L (Option.some.inj hf)).symm⟩
  | succ k =>
    cases k with
    | zero =>
      have he : f=⟨.mFL,pushOL 1 (pushWL 1 L),rightF⟩ := (Option.some.inj hs).symm
      have hh : pushOL 1 (pushWL 1 L) = (.O,0)::pushWL 1 L := by
        obtain ⟨c,T,hT⟩ := wLeftPositive 0 L
        rw [hT]
        rfl
      rw [hh] at he
      subst f
      rcases L with _ | ⟨⟨t,j⟩,L⟩
      · exact ⟨[],(congrArg GLCState.L (Option.some.inj hf)).symm⟩
      cases t with
      | O => exact (adjacentL _ _ _ hv).elim
      | Z => exact ⟨_,(congrArg GLCState.L (Option.some.inj hf)).symm⟩
      | W => exact ⟨_,(congrArg GLCState.L (Option.some.inj hf)).symm⟩
    | succ k =>
      have he : f=⟨.mFL,(.O,0)::(.W,0)::(.O,k)::L,rightF⟩ := (Option.some.inj hs).symm
      subst f
      exact ⟨L,(congrArg GLCState.L (Option.some.inj hf)).symm⟩

#print axioms clockFlipFromB

private theorem clockFSource {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode = .mFL) (L : List (TokL × Nat)) (m d v : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::L) (hr : s.R=(.W,0)::(.O,m)::(.W,d)::(.O,v)::R)
    (hcrit : m%2=0 → EvenClockFTail L) :
    ∃ i T, i+1=n ∧ MacroAt i ⟨.mBR,T,(.O,0)::(.W,0)::(.O,m+1)::(.W,d)::(.O,v)::R⟩ ∧
      OTop T ∧ stepMacro ⟨.mBR,T,(.O,0)::(.W,0)::(.O,m+1)::(.W,d)::(.O,v)::R⟩=some s := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hreach := macroAtReach hp
    have hv := (canonical _ hreach).2
    have hg := guarded _ hreach
    have hno := root_not_bad_b_zero_write _ hreach canonical guarded
    rcases p with ⟨phase,T,S⟩
    cases phase with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨rfl,rfl⟩ := aWriteWordOverClockInverse _ m d v _ R hv hr
      by_cases hpar : m%2=0
      · exact (aCriticalFPairNoLongRight hp canonical guarded hprefix rfl L (m+2) _ hl
          (evenClockFTailToCritical _ (hcrit hpar)) rfl).elim
      · exact (aOneNoRightLongOddWord hp canonical guarded hprefix rfl L (m+1) d v R
          (by omega) hl rfl).elim
    | mBR =>
      have hstep := hs
      macro_cases hs into s <;> try contradiction
      have hAux (c e : Nat) (T : List (TokL × Nat)) (Rt : List (TokR × Nat))
          (hg : accMode .mBR (dfaL T) (dfaR ((.O,c)::(.W,e)::Rt))=true)
          (hv : validSideR ((.O,c)::(.W,e)::Rt)=true)
          (hno : ¬ BadBZeroWrite ⟨.mBR,T,(.O,c)::(.W,e)::Rt⟩)
          (hr : pushZ1R (pushOR 1 (tailWR e Rt))=(.W,0)::(.O,m)::(.W,d)::(.O,v)::R)
          (hl : pushOL 1 (pushZL (c+1) T)=(.O,0)::L) :
          e=0 ∧ Rt=(.O,m+1)::(.W,d)::(.O,v)::R ∧ c=0 ∧ OTop T := by
        have hv' : validSideR ((.W,e)::Rt)=true := by simpa [validSideR] using hv
        obtain ⟨rfl,rfl⟩ := bWriteWordOverClockInverse e m d v Rt R hv' hr
        have hout : c=0 ∧ OTop T := by
          by_cases hpar : m%2=0
          · have hc : c=0 ∨ ¬OTop T := by
              cases c with
              | zero => exact Or.inl rfl
              | succ c => exact Or.inr fun hT => hno ⟨rfl,hT,_,_,rfl⟩
            exact bClockEarlierUsesOneAndO c T L hc hl (hcrit hpar)
          · have hm : m%2=1 := by omega
            have hc := bOnlyOneAtEvenMiddleOddResult c d v m T R hm hg
            subst c
            exact ⟨rfl,bOnlyOAtEvenMiddleOddResult d v m T R hm hg⟩
        exact ⟨rfl,rfl,hout.1,hout.2⟩
      obtain ⟨he,hR,hc,hT⟩ := hAux _ _ _ _ hg hv hno hr hl
      subst_vars
      exact ⟨k,_,rfl,hp,hT,hstep⟩
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,T',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change T = _ at hL
      subst T
      rcases ha with rfl | rfl <;> macro_cases hs into s <;> contradiction

/-- A forbidden B clock carries opposite parities on the left O head and
on the middle right O. The inductive statement keeps the entire suffix. -/
inductive AlternatingBClock : Nat → Config → Prop
  | shape (m k d v : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      k%2=(m+1)%2 →
      AlternatingBClock m ⟨.mBR,(.O,k)::L,(.O,0)::(.W,0)::(.O,m)::(.W,d)::(.O,v)::R⟩

private theorem earlierAlternatingBClock {n m : Nat} {s : Config} (h : MacroAt n s)
    (hc : AlternatingBClock m s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n) :
    ∃ i t, i+2=n ∧ MacroAt i t ∧ AlternatingBClock (m+1) t := by
  cases hc with
  | shape k d v L R hpar =>
    obtain ⟨i,T,hi,hF,hFB⟩ := bRightWordMustComeFromFOne h canonical guarded ho rfl 0 _ rfl
    let f : Config := ⟨.mFL,(.O,0)::T,(.W,0)::(.O,m)::(.W,d)::(.O,v)::R⟩
    change MacroAt i f at hF
    have hcrit (hm : m%2=0) : EvenClockFTail T := by
      have hk : k%2=1 := by omega
      have hEven : EvenOTop ((.O,k)::L) := by
        cases k with
        | zero => omega
        | succ k => exact ⟨k,L,rfl,by omega⟩
      exact fPairCanMakeEvenOOnlyCritical T f.R _ (canonical _ (macroAtReach hF)).1 hFB hEven
    have hoi : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    obtain ⟨j,U,hj,hB,hO,hBF⟩ := clockFSource hF canonical guarded hoi rfl T m d v R rfl rfl hcrit
    obtain ⟨a,V,rfl⟩ := hO
    obtain ⟨W,hW⟩ := clockFlipFromB a m d v V R f _ (canonical _ (macroAtReach hB)).1 hBF hFB
    have ha := (Prod.mk.inj (List.cons.inj hW).1).2
    exact ⟨j,_,by omega,hB,.shape (m+1) a d v V R (by omega)⟩

/-- The synchronized wrong parity is impossible: both the middle count and
the pair clock are allowed to vary. Pulling back two steps flips both counts'
parities, so induction on macro time rules out the whole infinite family. -/
theorem noAlternatingBClock {n m : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n) : ¬ AlternatingBClock m s := by
  induction n using Nat.strongRecOn generalizing m s with
  | ind n ih =>
    intro hc
    obtain ⟨i,t,hi,ht,hc'⟩ := earlierAlternatingBClock h hc canonical guarded ho
    exact ih i (by omega) ht (fun j hj u hu => ho j (by omega) u hu) hc'

/-- The preparatory A branch no longer needs a B-origin assumption.
Its only surviving source in the short prefix is the earlier bare E row. -/
theorem aPreparatoryEarlierEBare {n : Nat} {s : Config} (h : MacroAt n s) (ha : ABuildsBothOddSweep s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n) :
    ∃ i t, i+1=n ∧ MacroAt i t ∧ EBeforeAPreparesBothOdd t := by
  obtain ⟨i,t,ht,he | hb⟩ := aPreparatoryEarlierEvenBOrE h ha canonical guarded ho
  · exact ⟨i,t,he.1,ht,he.2⟩
  · obtain ⟨hi,d,v,R,hd,hB,hL⟩ := hb
    have hoi : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    cases hB with
    | start L =>
      obtain ⟨j,T,rfl,hj⟩ := hL
      exact (noAlternatingBClock ht canonical guarded hoi (.shape 0 (j+1) d v T R (by omega))).elim

#print axioms noAlternatingBClock
#print axioms aPreparatoryEarlierEBare

/-- Right parity after adding exactly a words to the initial E right clock. -/
def CWordClockAfter (a : Nat) (R : List (TokR × Nat)) : Prop :=
  (∃ n Rt, R=(.O,n+1)::Rt ∧ a%2=0) ∨
    (∃ d v Rt, R=(.O,0)::(.W,d)::(.O,v)::Rt ∧ (d+a)%2=1)

private theorem cWordClockInverse (a d v : Nat) (R Rt : List (TokR × Nat))
    (ho : StartsO R) (hv : validSideR R=true)
    (hr : pushZ1R (pushOR 1 R)=(.W,d)::(.O,v)::Rt) (he : (d+a)%2=0) :
    CWordClockAfter a R := by
  obtain ⟨k,S,rfl⟩ := ho
  cases k with
  | zero =>
    change pushWR 1 S = _ at hr
    rcases S with _ | ⟨⟨t,c⟩,S⟩
    · simp [pushWR] at hr
    cases t with
    | O => exact (adjacentR _ _ _ hv).elim
    | Z => simp [pushWR] at hr
    | W =>
      change (TokR.W,c+1)::S = _ at hr
      have hd := (Prod.mk.inj (List.cons.inj hr).1).2
      have hs := (List.cons.inj hr).2
      subst S
      exact Or.inr ⟨c,v,Rt,rfl,by omega⟩
  | succ k =>
    change (TokR.W,0)::(.O,k)::S = _ at hr
    have hd := (Prod.mk.inj (List.cons.inj hr).1).2
    exact Or.inl ⟨k,S,rfl,by omega⟩

inductive CInitialOrBareWordClock (L : List (TokL × Nat)) : Config → Prop
  | direct (R : List (TokR × Nat)) : CWordClockAfter 0 R →
      CInitialOrBareWordClock L ⟨.mCL,(.O,1)::L,R⟩
  | strip (k : Nat) (R : List (TokR × Nat)) : CWordClockAfter (k+1) R →
      CInitialOrBareWordClock L ⟨.mCL,(.O,1)::(.W,k)::L,R⟩

/-- Odd W/O at an E boundary hasn't passed any reset and can have come
through at most one bare word record since the C entry. -/
theorem eOddWordRightNeedsCEntry {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode = .mEL) (w v : Nat) (Rt : List (TokR × Nat))
    (hr : s.R=(.W,w)::(.O,v)::Rt) (hw : w%2=0) :
    ∃ i t, i<n ∧ MacroAt i t ∧ CInitialOrBareWordClock s.L t := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hreach := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hreach canonical guarded
    have hg := guarded _ hreach
    have hv := (canonical _ hreach).2
    have hW := eRightFromRoot p hreach guarded
    rcases p with ⟨phase,L,R⟩
    cases phase with
    | mAR => macro_cases hs into s <;> contradiction
    | mBR => macro_cases hs into s <;> contradiction
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hcno rfl ⟨0,_,rfl⟩).elim
        | exact ⟨k,_,by omega,hp,.direct R (cWordClockInverse 0 w v R Rt (cGuardRightO _ _ hg) hv hr (by omega))⟩
    | mEL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (eResetNotWordOverOne _ _ _ _ _ (hW rfl) hr).elim
        | (rename_i _ e T
           obtain ⟨d,hR,hd⟩ := eBareWRightInverse e w v R Rt (hW rfl) hr
           subst R
           obtain ⟨i,S,hi,hC,hS⟩ := eWordOverWordComesFromC hp canonical guarded
           have hreachC := macroAtReach hC
           exact ⟨i,_,by omega,hC,.strip e S (cWordClockInverse (e+1) d v S Rt
              (cGuardRightO _ _ (guarded _ hreachC)) (canonical _ hreachC).2 hS (by omega))⟩)
    | mFL => macro_cases hs into s <;> contradiction

def CZBeforePreparatory (s : Config) : Prop :=
  ∃ k L, (k>0 ∨ ¬OddOTop L) ∧ CInitialOrBareWordClock ((.Z,1)::(.W,k)::L) s

/-- On a pair-free short prefix the aligned A hazard reduces entirely to C:
the one-strip C case, or a zero-leading endpoint with the same right clock. -/
theorem bothOddSweepNeedsEarlierC {n : Nat} {s : Config} (h : MacroAt n s) (ha : ABothOddSweep s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hpair : ∀ i < n, ∀ u, MacroAt i u → ¬ HasPairObstruction u.L) :
    ∃ i t, i<n ∧ MacroAt i t ∧ (CBuildsBothOddSweep t ∨ CZBeforePreparatory t) := by
  obtain ⟨i,u,hi,hu,hA | hC⟩ := reachableBothOddSweepNeedsAOrC h ha canonical guarded ho
  · have hoi : NoAShortObstructionBefore i := fun j hj v hv => ho j (by omega) v hv
    obtain ⟨j,e,hj,he,hE⟩ := aPreparatoryEarlierEBare hu hA canonical guarded hoi
    cases hE with
    | pair d v L R hd hL =>
      have hbad : HasPairObstruction ((.Z,2)::(.O,0)::L) := Or.inl (Or.inl (by decide))
      exact (hpair j (by omega) _ he hbad).elim
    | word d v w L R hd hL =>
      obtain ⟨k,t,hk,ht,hclock⟩ := eOddWordRightNeedsCEntry he canonical guarded rfl d v R rfl hd
      exact ⟨k,t,by omega,ht,Or.inr ⟨w,L,hL,hclock⟩⟩
  · exact ⟨i,u,by omega,hu,Or.inl hC⟩

#print axioms eOddWordRightNeedsCEntry
#print axioms bothOddSweepNeedsEarlierC

def CWordSupportFrontier (t : Config) : Prop :=
  CBuildsBothOddSweep t ∨ CZBeforePreparatory t ∨ CSweepTo EEvenWordGrowth t ∨ CSweepTo EThreeOddPayload t

/-- On the established scope/short prefix, the short F word creation can
only be caused by an earlier C boundary, including the two right-clock cases. -/
theorem shortFWordOneOddNeedsEarlierC {n : Nat} {s t : Config}
    (h : MacroAt n s) (hs : stepMacro s = some t)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hpair : ∀ i < n, ∀ u, MacroAt i u → ¬ HasPairObstruction u.L)
    (hword : ∀ i < n, ∀ u, MacroAt i u → ¬ HasWideZeroWord u.L)
    (he : ∀ i < n, ∀ u, MacroAt i u → u.mode = .mEL →
      ∀ a L, u.L = a::L → ¬ HasWordRunMatch OneOddSelector L)
    (hm : s.mode = .mFL)
    (hscope : ∀ a b L, s.L = a::b::L → ¬ HasWordRunMatch OneOddSelector L)
    (hfound : HasWordRunMatch OneOddSelector t.L) :
    ∃ i u, i<n ∧ MacroAt i u ∧ CWordSupportFrontier u := by
  obtain ⟨i,hi,u,hu,hF⟩ :=
    shortFWordOneOddNeedsEarlierFrontier h hs canonical guarded ho hpair hword he hm hscope hfound
  rcases hF with hA | hG | h3
  · have hoi : NoAShortObstructionBefore i := fun j hj v hv => ho j (by omega) v hv
    obtain ⟨j,p,hj,hp,hC | hZ⟩ := bothOddSweepNeedsEarlierC hu hA canonical guarded hoi
      (fun j hj v hv => hpair j (by omega) v hv)
    · exact ⟨j,p,by omega,hp,Or.inl hC⟩
    · exact ⟨j,p,by omega,hp,Or.inr (Or.inl hZ)⟩
  · exact ⟨i,u,hi,hu,Or.inr (Or.inr (Or.inl hG))⟩
  · exact ⟨i,u,hi,hu,Or.inr (Or.inr (Or.inr h3))⟩

#print axioms shortFWordOneOddNeedsEarlierC

abbrev HasOddOneWord := HasWordRunMatch OneOddSelector

def OnlyHeadOddOneWord (L : List (TokL × Nat)) : Prop :=
  ∀ a T, L=a::T → ¬ HasOddOneWord T

def OddWordScope (s : Config) : Prop :=
  if s.mode = .mEL then OnlyHeadOddOneWord s.L
  else ¬HasOddOneWord s.L ∨
    ∃ k T, s.L=(.O,k)::T ∧ OnlyHeadOddOneWord T ∧
      (if s.mode=.mAR ∨ s.mode=.mFL then k=0 ∨ k=2 else k=1)

private theorem onlyHeadOfNoWord (L : List (TokL × Nat)) (h : ¬ HasOddOneWord L) :
    OnlyHeadOddOneWord L := by
  intro a T he ht
  exact h (he.symm ▸ (Or.inr ht : HasOddOneWord (a::T)))

private theorem negativeNoWordIsScoped (s : Config) (h : ¬ HasOddOneWord s.L) :
    OddWordScope s := by
  unfold OddWordScope
  split
  · exact onlyHeadOfNoWord _ h
  · exact Or.inl h

private theorem onlyHeadFromKnown (a : TokL × Nat) (L : List (TokL × Nat))
    (h : ¬HasOddOneWord L) : OnlyHeadOddOneWord (a::L) := by
  intro b T ht
  have he := (List.cons.inj ht).2
  simpa [he] using h

private theorem onlyHeadPushWFromNo (k : Nat) (L : List (TokL × Nat)) (hn : ¬HasOddOneWord L) :
    OnlyHeadOddOneWord (pushWL k L) := by
  cases k with
  | zero => exact onlyHeadOfNoWord _ hn
  | succ k =>
    rcases L with _ | ⟨⟨t,j⟩,L⟩
    · exact onlyHeadFromKnown _ _ hn
    cases t with
    | W => exact onlyHeadFromKnown _ _ (onlyHeadOfNoWord _ hn _ _ rfl)
    | Z => exact onlyHeadFromKnown _ _ hn
    | O => exact onlyHeadFromKnown _ _ hn

private theorem onlyHeadPushZFromNo (L : List (TokL × Nat)) (hn : ¬HasOddOneWord L) :
    OnlyHeadOddOneWord (pushZ1L L) := by
  rcases L with _ | ⟨⟨t,j⟩,L⟩
  · exact onlyHeadOfNoWord _ hn
  cases t with
  | Z => exact onlyHeadFromKnown _ _ (onlyHeadOfNoWord _ hn _ _ rfl)
  | W => exact onlyHeadFromKnown _ _ hn
  | O =>
    rcases j with _ | _ | j
    · exact onlyHeadFromKnown _ _ hn
    · exact onlyHeadPushWFromNo 1 _ (onlyHeadOfNoWord _ hn _ _ rfl)
    · apply onlyHeadFromKnown
      intro h
      exact hn ((oHasWordRun _ _ _).mpr ((oHasWordRun _ _ _).mp h))

private theorem onlyHeadTailWFromNo (k j : Nat) (L : List (TokL × Nat))
    (h : ¬HasOddOneWord ((.W,k)::L)) : OnlyHeadOddOneWord (tailWL j L) := by
  cases j with
  | zero => exact onlyHeadOfNoWord _ (onlyHeadOfNoWord _ h _ _ rfl)
  | succ j => exact onlyHeadFromKnown _ _ (onlyHeadOfNoWord _ h _ _ rfl)

private theorem noWordTailZFromNo (k j : Nat) (L : List (TokL × Nat))
    (h : ¬HasOddOneWord ((.Z,k)::L)) : ¬HasOddOneWord (tailZL j L) := by
  cases j with
  | zero => exact onlyHeadOfNoWord _ h _ _ rfl
  | succ j => exact fun hh => h ((zHasWordRun _ _ _).mpr ((zHasWordRun _ _ _).mp hh))

private theorem noWordTailOFromNo (k j : Nat) (L : List (TokL × Nat))
    (h : ¬HasOddOneWord ((.O,k)::L)) : ¬HasOddOneWord (tailOL j L) := by
  cases j with
  | zero => exact onlyHeadOfNoWord _ h _ _ rfl
  | succ j => exact fun hh => h ((oHasWordRun _ _ _).mpr ((oHasWordRun _ _ _).mp hh))

private theorem onlyHeadOStartsNo (k : Nat) (L : List (TokL × Nat))
    (h : OnlyHeadOddOneWord ((.O,k)::L)) : ¬HasOddOneWord ((.O,k)::L) :=
  fun hw => h _ _ rfl ((oHasWordRun _ _ _).mp hw)

private theorem onlyHeadZStartsNo (k : Nat) (L : List (TokL × Nat))
    (h : OnlyHeadOddOneWord ((.Z,k)::L)) : ¬HasOddOneWord ((.Z,k)::L) :=
  fun hw => h _ _ rfl ((zHasWordRun _ _ _).mp hw)

private theorem scopedAFromHead (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hk : k=0 ∨ k=2) (h : OnlyHeadOddOneWord L) : OddWordScope ⟨.mAR,(.O,k)::L,R⟩ := by
  unfold OddWordScope
  simp only [reduceCtorEq,ite_false,true_or,ite_true]
  exact Or.inr ⟨k,L,rfl,h,hk⟩

private theorem eTailWordScoped (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : ¬HasOddOneWord ((.O,d+1)::L)) :
    OddWordScope ⟨.mAR,pushOL 1 (pushZ1L (tailOL d L)),R⟩ := by
  obtain ⟨T,he⟩ := pushOneAfterZeroL 0 (tailOL d L)
  change pushOL 1 (pushZ1L (tailOL d L)) = (.O,0)::T at he
  have hT := pushOL1SingleExposes _ _ he
  rw [he,← hT]
  exact scopedAFromHead 0 _ R (Or.inl rfl)
    (onlyHeadPushZFromNo _ (noWordTailOFromNo (d+1) d L h))

private theorem noWordPushOneAfterTailZ (k j : Nat) (L : List (TokL × Nat))
    (h : ¬HasOddOneWord ((.Z,k)::L)) : ¬HasOddOneWord (pushOL 1 (tailZL j L)) :=
  fun hw => noWordTailZFromNo k j L h ((pushOHasWordRun _ 1 _).mp hw)

/-- The E phase cannot itself bury a one-word/odd-ones pair that was
well-scoped at its input. It can write a new pair only at A's allowed head. -/
theorem ePreservesOddWordScope (s t : Config) (hm : s.mode=.mEL)
    (hs : stepMacro s=some t) (h : OddWordScope s) : OddWordScope t := by
  rcases s with ⟨m,L,R⟩
  change m=.mEL at hm
  subst m
  have hn : OnlyHeadOddOneWord L := by simpa [OddWordScope] using h
  clear h
  macro_cases hs into t
  all_goals first
    | (apply negativeNoWordIsScoped
       simp [HasWordRunMatch]
       done)
    | exact negativeNoWordIsScoped _ (hn _ _ rfl)
    | exact negativeNoWordIsScoped _ (onlyHeadOfNoWord _ (hn _ _ rfl) _ _ rfl)
    | exact negativeNoWordIsScoped _
        (noWordPushOneAfterTailZ _ _ _ (onlyHeadZStartsNo _ _ hn))
    | exact negativeNoWordIsScoped _
        (noWordPushOneAfterTailZ _ _ _ (hn _ _ rfl))
    | exact eTailWordScoped _ _ _ (onlyHeadOStartsNo _ _ hn)

#print axioms ePreservesOddWordScope

private theorem scopedCLeft (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : OddWordScope ⟨.mCL,L,R⟩) :
    ¬HasOddOneWord L ∨ ∃ T, L=(.O,1)::T ∧ OnlyHeadOddOneWord T := by
  rcases (show ¬HasOddOneWord L ∨ ∃ k T, L=(.O,k)::T ∧ OnlyHeadOddOneWord T ∧ k=1 by
    simpa [OddWordScope] using h) with hn | ⟨k,T,hL,hT,rfl⟩
  · exact Or.inl hn
  · exact Or.inr ⟨T,hL,hT⟩

theorem cPreservesOddWordScope (s t : Config) (hm : s.mode=.mCL)
    (hz : ¬ZeroLeft s.L) (hshort : ¬ThreeOrMore s.L)
    (hs : stepMacro s=some t) (h : OddWordScope s) : OddWordScope t := by
  rcases s with ⟨m,L,R⟩
  change m=.mCL at hm
  subst m
  have hc := scopedCLeft L R h
  rcases L with _ | ⟨⟨tok,k⟩,L⟩
  · simp [stepMacro] at hs
    subst t
    exact negativeNoWordIsScoped _ (by simp [HasWordRunMatch,WordRunMatch])
  cases tok with
  | Z => exact (hz ⟨k,L,rfl⟩).elim
  | W =>
    have hn : ¬HasOddOneWord ((.W,k)::L) := hc.resolve_right (by
      rintro ⟨T,he,_⟩; simp at he)
    simp [stepMacro] at hs
    subst t
    cases k with
    | zero =>
      exact negativeNoWordIsScoped _ (fun h => onlyHeadOfNoWord _ hn _ _ rfl ((pushOHasWordRun _ 3 L).mp h))
    | succ k =>
      exact scopedAFromHead 2 _ R (Or.inr rfl) (onlyHeadTailWFromNo (k+1) (k+1) _ hn)
  | O =>
    rcases k with _ | _ | k
    · have hn : ¬HasOddOneWord ((.O,0)::L) := hc.resolve_right (by
        rintro ⟨T,he,_⟩; simp at he)
      simp [stepMacro] at hs
      subst t
      exact negativeNoWordIsScoped _ ((onlyHeadOfNoWord _ hn) _ _ rfl)
    · have hL : OnlyHeadOddOneWord L := by
        rcases hc with hn | ⟨T,he,hT⟩
        · exact onlyHeadOfNoWord _ (onlyHeadOfNoWord _ hn _ _ rfl)
        · simpa [(List.cons.inj he).2] using hT
      simp [stepMacro] at hs
      subst t
      simpa [OddWordScope] using hL
    · exact (hshort ⟨k,L,rfl⟩).elim

#print axioms cPreservesOddWordScope

private theorem scopedFromOHead (m : ListCounterMode) (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hm : m ≠ .mEL)
    (hk : if m=.mAR ∨ m=.mFL then k=0 ∨ k=2 else k=1)
    (h : OnlyHeadOddOneWord L) : OddWordScope ⟨m,(.O,k)::L,R⟩ := by
  unfold OddWordScope
  simp only [hm,ite_false]
  exact Or.inr ⟨k,L,rfl,h,hk⟩

private theorem scopedAOrFOnly (m : ListCounterMode) (R : List (TokR × Nat)) (k : Nat)
    (L : List (TokL × Nat)) (hm : m=.mAR ∨ m=.mFL) (h : OddWordScope ⟨m,(.O,k)::L,R⟩) :
    OnlyHeadOddOneWord L := by
  have he : m ≠ .mEL := by rcases hm with rfl | rfl <;> decide
  unfold OddWordScope at h
  simp only [he,ite_false] at h
  rcases h with hn | ⟨_,T,hT,hscope,_⟩
  · exact onlyHeadOfNoWord _ (fun h => hn ((oHasWordRun _ _ _).mpr h))
  · have hh := (List.cons.inj hT).2
    simpa [hh] using hscope

private theorem wordLongDoesNotMatch (k : Nat) (L : List (TokL × Nat)) :
    ¬ WordRunMatch OneOddSelector ((.W,k+1)::L) := by
  intro h
  obtain ⟨j,T,rfl,hh⟩ := matchAfterW _ _ _ h
  exact Nat.noConfusion hh.1

private theorem wordOnNonOneDoesNotMatch (k : Nat) (L : List (TokL × Nat)) (hn : ¬OTop L) :
    ¬ WordRunMatch OneOddSelector ((.W,k)::L) := by
  intro h
  obtain ⟨j,T,hT,_⟩ := matchAfterW _ _ _ h
  exact hn ⟨j,T,hT⟩

private theorem aWordWriteNoOdd (k : Nat) (L : List (TokL × Nat))
    (hv : validSideL ((.O,0)::L)=true) (ht : OnlyHeadOddOneWord L) :
    ¬HasOddOneWord (pushWL k (pushWL 1 L)) := by
  rcases L with _ | ⟨⟨t,a⟩,L⟩
  · cases k with
    | zero => rintro (hh | hh) <;> exact hh.elim
    | succ k => rintro (hh | hh) <;> exact hh.elim
  cases t with
  | O => exact (adjacentL _ _ _ hv).elim
  | W =>
    have hn := ht _ _ rfl
    have hh : pushWL k (pushWL 1 ((.W,a)::L))=(.W,a+k+1)::L := by
      cases k with
      | zero => rfl
      | succ k => simp [pushWL]; omega
    rw [hh]
    rintro (hw | hw)
    · exact wordLongDoesNotMatch _ _ hw
    · exact hn hw
  | Z =>
    have hn : ¬HasOddOneWord ((.Z,a)::L) := onlyHeadZStartsNo _ _ ht
    have hh : pushWL k (pushWL 1 ((.Z,a)::L))=(.W,k)::(.Z,a)::L := by
      cases k <;> simp [pushWL]
    rw [hh]
    rintro (hw | hw)
    · exact hw.elim
    · exact hn hw

private theorem aWordWriteNoOddUnderO (k : Nat) (L : List (TokL × Nat))
    (hv : validSideL ((.O,0)::L)=true) (ht : OnlyHeadOddOneWord L) :
    ¬HasOddOneWord (pushOL 1 (pushWL k (pushWL 1 L))) :=
  fun h => aWordWriteNoOdd k L hv ht ((pushOHasWordRun _ 1 _).mp h)

theorem aPreservesOddWordScope (s t : Config) (hm : s.mode=.mAR)
    (hv : validSideL s.L=true) (hshort : ShortLeftHead s)
    (ho : (∃ n T, s.L=(.O,n+1)::T) → StartsO s.R)
    (hs : stepMacro s=some t) (h : OddWordScope s) : OddWordScope t := by
  rcases s with ⟨m,T,R⟩
  change m=.mAR at hm
  subst m
  obtain ⟨k,L,hL,hk⟩ := hshort
  change T=_ at hL
  subst T
  have hL := scopedAOrFOnly .mAR R k L (Or.inl rfl) h
  rcases hk with rfl | rfl
  · macro_cases hs into t
    all_goals first
      | exact scopedFromOHead .mBR 1 L _ (by decide) (by decide) hL
      | exact scopedFromOHead .mCL 1 L _ (by decide) (by decide) hL
      | exact scopedFromOHead .mFL 0 L _ (by decide) (by decide) hL
      | exact negativeNoWordIsScoped _ (aWordWriteNoOdd _ _ hv hL)
      | exact negativeNoWordIsScoped _ (aWordWriteNoOddUnderO _ L hv hL)
  · obtain ⟨j,R',hR⟩ := ho ⟨1,L,rfl⟩
    change R=_ at hR
    subst R
    macro_cases hs into t
    exact scopedFromOHead .mFL 2 L _ (by decide) (by decide) hL

#print axioms aPreservesOddWordScope

private theorem scopedBLeft (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : OddWordScope ⟨.mBR,L,R⟩) :
    ¬HasOddOneWord L ∨ ∃ T, L=(.O,1)::T ∧ OnlyHeadOddOneWord T := by
  rcases (show ¬HasOddOneWord L ∨ ∃ k T, L=(.O,k)::T ∧ OnlyHeadOddOneWord T ∧ k=1 by
    simpa [OddWordScope] using h) with hn | ⟨k,T,hL,hT,rfl⟩
  · exact Or.inl hn
  · exact Or.inr ⟨T,hL,hT⟩

private theorem scopedBToC (L : List (TokL × Nat)) (R S : List (TokR × Nat))
    (h : OddWordScope ⟨.mBR,L,R⟩) : OddWordScope ⟨.mCL,L,S⟩ := by
  rcases scopedBLeft L R h with hn | ⟨T,rfl,hT⟩
  · exact negativeNoWordIsScoped _ hn
  · exact scopedFromOHead .mCL 1 T S (by decide) (by decide) hT

private theorem onlyHeadPushWordPositive (L : List (TokL × Nat)) (h : OnlyHeadOddOneWord L) :
    OnlyHeadOddOneWord (pushWL 1 L) := by
  rcases L with _ | ⟨⟨t,j⟩,L⟩
  · exact onlyHeadFromKnown _ _ (by simp [HasWordRunMatch])
  cases t with
  | W => exact onlyHeadFromKnown _ _ (h _ _ rfl)
  | Z => exact onlyHeadFromKnown _ _ (onlyHeadZStartsNo _ _ h)
  | O => exact onlyHeadFromKnown _ _ (onlyHeadOStartsNo _ _ h)

private theorem onlyHeadPushLongZeroFromNo (d : Nat) (L : List (TokL × Nat))
    (ho : ¬OTop L) (hn : ¬HasOddOneWord L) :
    OnlyHeadOddOneWord (pushZL (d+2) L) := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · exact onlyHeadOfNoWord _ hn
  cases t with
  | O => exact (ho ⟨k,L,rfl⟩).elim
  | Z => exact onlyHeadFromKnown _ _ (onlyHeadOfNoWord _ hn _ _ rfl)
  | W => exact onlyHeadFromKnown _ _ hn

private theorem bScopedZeroWrite (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : OddWordScope ⟨.mBR,L,(.O,d)::R⟩)
    (hbad : ¬BadBZeroWrite ⟨.mBR,L,(.O,d)::R⟩) :
    OnlyHeadOddOneWord (pushZL (d+1) L) := by
  rcases scopedBLeft L _ h with hn | ⟨T,rfl,hT⟩
  · cases d with
    | zero => exact onlyHeadPushZFromNo _ hn
    | succ d =>
      exact onlyHeadPushLongZeroFromNo d L (fun ho => hbad ⟨rfl,ho,_,_,rfl⟩) hn
  · cases d with
    | zero => exact onlyHeadPushWordPositive T hT
    | succ d => exact (hbad ⟨rfl,⟨1,T,rfl⟩,_,_,rfl⟩).elim

private theorem bScopedAfterPrepend (m : ListCounterMode) (k d : Nat) (L : List (TokL × Nat))
    (R T : List (TokR × Nat))
    (h : OddWordScope ⟨.mBR,L,(.O,d)::R⟩)
    (hbad : ¬BadBZeroWrite ⟨.mBR,L,(.O,d)::R⟩)
    (hm : m≠.mEL)
    (hk : if m=.mAR ∨ m=.mFL then k=0 ∨ k=2 else k=1) :
    OddWordScope ⟨m,pushOL (k+1) (pushZL (d+1) L),T⟩ := by
  have hn := nonOAfterPushZeroL d L
  have hL : pushOL (k+1) (pushZL (d+1) L)=(.O,k)::pushZL (d+1) L := by
    rcases he : pushZL (d+1) L with _ | ⟨⟨tag,a⟩,S⟩
    · rfl
    cases tag with
    | O => simp [he,startsOL] at hn
    | W => rfl
    | Z => rfl
  change OddWordScope ⟨m,_,T⟩
  rw [hL]
  exact scopedFromOHead m k _ T hm hk (bScopedZeroWrite d L R h hbad)

theorem bPreservesOddWordScope (s t : Config) (hm : s.mode=.mBR)
    (hb : ¬BadBZeroWrite s)
    (hs : stepMacro s=some t) (h : OddWordScope s) : OddWordScope t := by
  rcases s with ⟨m,L,R⟩
  change m=.mBR at hm
  subst m
  macro_cases hs into t
  all_goals first
    | exact scopedBToC _ _ _ h
    | exact bScopedAfterPrepend .mAR 0 _ _ _ _ h hb (by decide) (by decide)
    | exact bScopedAfterPrepend .mBR 1 _ _ _ _ h hb (by decide) (by decide)
    | exact bScopedAfterPrepend .mCL 1 _ _ _ _ h hb (by decide) (by decide)
    | exact bScopedAfterPrepend .mFL 0 _ _ _ _ h hb (by decide) (by decide)
    | exact negativeNoWordIsScoped _ (by simp [HasWordRunMatch,WordRunMatch])

#print axioms bPreservesOddWordScope

def MacroPrefixAvoids (n : Nat) (P : Config → Prop) : Prop :=
  ∀ i < n, ∀ s, MacroAt i s → ¬P s

/-- All macro modes are covered: before the displayed earlier obstructions,
the W1/O_odd location invariant actually holds on the authentic orbit. -/
theorem oddWordScopeBeforeCWordFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier) :
    OddWordScope s := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases h with
    | root => exact negativeNoWordIsScoped _ (by simp [macroRoot,HasWordRunMatch,WordRunMatch])
    | @next k p s hp hs =>
      have hr := macroAtReach hp
      have sk (i : Nat) (hi : i<k+1) (u : Config) (hu : MacroAt i u) : OddWordScope u :=
        ih i hi hu (fun j hj w hw => ho j (by omega) w hw)
          (fun j hj w hw => hpair j (by omega) w hw)
          (fun j hj w hw => hwide j (by omega) w hw)
          (fun j hj w hw => hC j (by omega) w hw)
      have hsc := sk k (by omega) p hp
      have hshort : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
      cases hm : p.mode with
      | mAR =>
        exact aPreservesOddWordScope p s hm (canonical _ hr).1
          (shortAFBeforeObstruction hp canonical guarded hshort (Or.inl hm))
          (aAtLeastTwoHasRightOFromRoot p hr guarded hm) hs hsc
      | mBR => exact bPreservesOddWordScope p s hm (root_not_bad_b_zero_write _ hr canonical guarded) hs hsc
      | mCL =>
        exact cPreservesOddWordScope p s hm (cNoZeroLeftFromRoot p hr canonical guarded hm)
          (cNoLongLeftFromRoot p hr canonical guarded hm) hs hsc
      | mEL => exact ePreservesOddWordScope p s hm hs hsc
      | mFL =>
        by_cases hfound : HasOddOneWord s.L
        · exfalso
          have hscope : ∀ a b L, p.L=a::b::L → ¬ HasOddOneWord L := by
            obtain ⟨j,T,hL,hj⟩ := shortAFBeforeObstruction hp canonical guarded hshort (Or.inr hm)
            rcases p with ⟨m,S,R⟩
            change m=.mFL at hm
            change S=_ at hL
            subst m S
            have hh := scopedAOrFOnly .mFL R j T (Or.inr rfl) hsc
            exact fun a b L he => hh b L (List.cons.inj he).2
          have he : ∀ i < k, ∀ u, MacroAt i u → u.mode=.mEL →
              ∀ a L, u.L=a::L → ¬ HasOddOneWord L := by
            intro i hi u hu hm
            have hh := sk i (by omega) u hu
            have he' : OnlyHeadOddOneWord u.L := by simpa [OddWordScope,hm] using hh
            exact he'
          obtain ⟨i,u,hi,hu,hcu⟩ := shortFWordOneOddNeedsEarlierC hp hs canonical guarded hshort
            (fun j hj w hw => hpair j (by omega) w hw)
            (fun j hj w hw => hwide j (by omega) w hw) he hm hscope hfound
          exact hC i (by omega) u hu hcu
        · exact negativeNoWordIsScoped s hfound

private theorem oddEWordBirthBreaksScope (s : Config) (h : EWordBirth s) : ¬ OddWordScope s := by
  intro hscope
  have hm : s.mode=.mEL := by cases h <;> rfl
  have hn : OnlyHeadOddOneWord s.L := by simpa [OddWordScope,hm] using hscope
  cases h with
  | two L R hw => exact hn _ _ rfl (oddWordToRun L hw)
  | zeroOne L R hw => exact hn _ _ rfl (hasWordUnder [(.O,0)] L (oddWordToRun L hw))
  | oneZeroOne L R hw => exact hn _ _ rfl (hasWordUnder [(.Z,0),(.O,0)] L (oddWordToRun L hw))

theorem oddEWordBirthNeedsEarlierCFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (he : EWordBirth s) :
    ∃ i u, i<n ∧ MacroAt i u ∧ CWordSupportFrontier u := by
  apply Classical.byContradiction
  intro hn
  have hC : MacroPrefixAvoids n CWordSupportFrontier := fun i hi u hu hCu => hn ⟨i,u,hi,hu,hCu⟩
  exact oddEWordBirthBreaksScope s he (oddWordScopeBeforeCWordFrontier h canonical guarded ho hpair hwide hC)

#print axioms oddWordScopeBeforeCWordFrontier
#print axioms oddEWordBirthNeedsEarlierCFrontier

inductive CTwoIncoming (L : List (TokL × Nat)) : Config → Prop
  | fromA (d : Nat) (R : List (TokR × Nat)) :
      CTwoIncoming L ⟨.mAR,(.O,0)::L,(.Z,d+1)::R⟩
  | fromBNonOne (R : List (TokR × Nat)) : startsOR R=false →
      CTwoIncoming L ⟨.mBR,(.O,1)::L,R⟩
  | fromBWrite (d e : Nat) (K : List (TokL × Nat)) (R : List (TokR × Nat)) :
      pushZL (d+1) K=L → CTwoIncoming L ⟨.mBR,K,(.O,d)::(.Z,e+2)::R⟩

private theorem pushTwoExactTail (L T : List (TokL × Nat))
    (h : pushOL 2 L=(.O,1)::T) : L=T := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · exact (List.cons.inj h).2
  cases t with
  | W => exact (List.cons.inj h).2
  | Z => exact (List.cons.inj h).2
  | O => simp [pushOL] at h

/-- All direct sources of the C O2 entry. An E exit leaving O2 would
have had a noncanonical Z/O2 join before its deletion. -/
theorem cTwoEntryHasEarlierAB {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode=.mCL) (L : List (TokL × Nat)) (hl : s.L=(.O,1)::L) :
    ∃ i t, i+1=n ∧ MacroAt i t ∧ CTwoIncoming L t := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hreach := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hreach canonical guarded
    have hA := aLeftFromRoot p hreach
    have hv := (canonical _ hreach).1
    rcases p with ⟨m,T,R⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨j,U,he⟩ := hA rfl
      change T=_ at he
      subst T
      simp [pushOL] at hl
      obtain ⟨rfl,rfl⟩ := hl
      exact ⟨k,_,rfl,hp,.fromA _ _⟩
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (have he := pushTwoExactTail _ _ hl
           exact ⟨k,_,rfl,hp,.fromBWrite _ _ _ _ he⟩)
        | (change T=_ at hl
           subst T
           exact ⟨k,_,rfl,hp,.fromBNonOne _ rfl⟩)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals exact (hcno rfl ⟨0,_,rfl⟩).elim
    | mEL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hl; done)
        | (dsimp only at hl
           rw [hl] at hv
           simp [validSideL] at hv)
    | mFL => macro_cases hs into s <;> contradiction

#print axioms cTwoEntryHasEarlierAB

private theorem pushOneWordExactTail (k : Nat) (L T : List (TokL × Nat))
    (h : pushWL 1 L=(.W,k)::T) : L=tailWL k T := by
  rcases L with _ | ⟨⟨t,j⟩,L⟩
  · have hk := (Prod.mk.inj (List.cons.inj h).1).2
    have hT := (List.cons.inj h).2
    subst k T
    rfl
  cases t with
  | W =>
    have hk := (Prod.mk.inj (List.cons.inj h).1).2
    have hT := (List.cons.inj h).2
    subst k T
    rfl
  | O =>
    have hk := (Prod.mk.inj (List.cons.inj h).1).2
    have hT := (List.cons.inj h).2
    subst k T
    rfl
  | Z =>
    have hk := (Prod.mk.inj (List.cons.inj h).1).2
    have hT := (List.cons.inj h).2
    subst k T
    rfl

private theorem writeWordOverZTwoInverse (d k : Nat) (L T : List (TokL × Nat))
    (h : pushZL (d+1) L=(.W,k)::(.Z,1)::T) :
    d=0 ∧ L=(.O,1)::tailWL k ((.Z,1)::T) := by
  cases d with
  | succ d =>
    change (match pushZ1L L with | [] => [] | (TokL.Z,j)::S => (TokL.Z,j+d+1)::S | S => (TokL.Z,d)::S) = _ at h
    split at h <;> simp at h
  | zero =>
    change pushZ1L L = _ at h
    rcases L with _ | ⟨⟨t,j⟩,L⟩
    · simp [pushZ1L] at h
    cases t with
    | W => simp [pushZ1L] at h
    | Z => simp [pushZ1L] at h
    | O =>
      rcases j with _ | _ | j
      · simp [pushZ1L] at h
      · obtain rfl := pushOneWordExactTail k L ((.Z,1)::T) h
        exact ⟨rfl,rfl⟩
      · simp [pushZ1L] at h

inductive CWordZeroTwoIncoming (k : Nat) (L : List (TokL × Nat)) : Config → Prop
  | fromA (d : Nat) (R : List (TokR × Nat)) :
      CWordZeroTwoIncoming k L ⟨.mAR,(.O,0)::(.W,k)::(.Z,1)::L,(.Z,d+1)::R⟩
  | fromBNonOne (R : List (TokR × Nat)) : startsOR R=false →
      CWordZeroTwoIncoming k L ⟨.mBR,(.O,1)::(.W,k)::(.Z,1)::L,R⟩
  | fromBWrite (e : Nat) (R : List (TokR × Nat)) :
      CWordZeroTwoIncoming k L ⟨.mBR,(.O,1)::tailWL k ((.Z,1)::L),(.O,0)::(.Z,e+2)::R⟩

/-- In the zero-leading C case with a W strip, a B consuming an O and a long
Z must consume exactly O1 and increase the earlier left W by one. -/
theorem cWordZeroTwoHasEarlier {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode=.mCL) (k : Nat) (L : List (TokL × Nat)) (hl : s.L=(.O,1)::(.W,k)::(.Z,1)::L) :
    ∃ i t, i+1=n ∧ MacroAt i t ∧ CWordZeroTwoIncoming k L t := by
  obtain ⟨i,t,hi,ht,hT⟩ := cTwoEntryHasEarlierAB h canonical guarded hm _ hl
  cases hT with
  | fromA d R => exact ⟨i,_,hi,ht,.fromA d R⟩
  | fromBNonOne R h => exact ⟨i,_,hi,ht,.fromBNonOne R h⟩
  | fromBWrite d e K R h =>
    obtain ⟨rfl,rfl⟩ := writeWordOverZTwoInverse d k K L h
    exact ⟨i,_,hi,ht,.fromBWrite e R⟩

#print axioms cWordZeroTwoHasEarlier

def ZeroRight (R : List (TokR × Nat)) : Prop := ∃ k T, R=(.Z,k)::T

private theorem adjacentZeroR (k j : Nat) (R : List (TokR × Nat))
    (h : validSideR ((.Z,k)::(.Z,j)::R)=true) : False := by
  simp [validSideR] at h

private theorem pushOneNeverZeroRight (R : List (TokR × Nat)) : ¬ZeroRight (pushOR 1 R) := by
  obtain ⟨k,T,h⟩ := startsO_pushOne R
  rw [h]; simp [ZeroRight]

/-- Every blank-reachable B has empty, O-headed, or W-headed right. -/
theorem bRootRightNotZero (s : Config) (h : MacroReach s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (hm : s.mode=.mBR) : ¬ZeroRight s.R := by
  intro hz
  cases h with
  | root => simp [macroRoot,ZeroRight] at hz
  | @next p s hp hs =>
    have hv := (canonical _ hp).2
    rcases p with ⟨m,L,R⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact pushOneNeverZeroRight _ hz
        | (simp [ZeroRight] at hz; done)
        | (obtain ⟨j,T,hT⟩ := hz
           dsimp only at hT
           rw [hT] at hv
           exact adjacentZeroR _ _ _ hv)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact pushOneNeverZeroRight _ hz
        | (obtain ⟨j,T,hT⟩ := hz
           dsimp only at hT
           rw [hT] at hv
           have hZ : validSideR ((.Z,1)::(.Z,j)::T)=true := by simpa [validSideR] using hv
           exact adjacentZeroR 1 j T hZ)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      exact pushOneNeverZeroRight _ hz
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      macro_cases hs into s <;> try contradiction
      all_goals exact pushOneNeverZeroRight _ hz

private theorem aWZTwoWOCore : ∀ l : Fin 8, ∀ r : Fin 22, ∀ a b : Bool,
    accMode .mAR l
      (let x := dfaStep r 1
       let w := if a then dfaStepW x else dfaStepW (dfaStepW x)
       let y := dfaStep (dfaStep w 0) 0
       if b then dfaStepW y else dfaStepW (dfaStepW y)) = false := by decide

/-- The pinned A guard rejects W/Z2/W/O starting at its right head,
independently of either half-stack beyond the prefix. -/
theorem aGuardNoWordZTwoWordOne (L : List (TokL × Nat)) (R : List (TokR × Nat)) (a b j : Nat) :
    accMode .mAR (dfaL L) (dfaR ((.W,a)::(.Z,1)::(.W,b)::(.O,j)::R))=false := by
  obtain ⟨r,hr⟩ := rightRunIsOne j R
  change accMode .mAR (dfaL L)
    (dfaStepRec (dfaStep (dfaStep (dfaStepRec (dfaR ((.O,j)::R)) .W b) 0) 0) .W a)=false
  rw [hr]
  cases a <;> cases b
  · exact aWZTwoWOCore _ r true true
  · exact aWZTwoWOCore _ r false true
  · exact aWZTwoWOCore _ r true false
  · exact aWZTwoWOCore _ r false false

private theorem bO2Z2WCore : ∀ l : Fin 8, ∀ r : Fin 22, ∀ b : Bool,
    accMode .mBR l
      (let w := if b then dfaStepW r else dfaStepW (dfaStepW r)
       let z := dfaStep (dfaStep w 0) 0
       dfaStep (dfaStep z 1) 1) = false := by decide

set_option maxHeartbeats 600000 in
theorem bGuardNoO2Z2W (L : List (TokL × Nat)) (R : List (TokR × Nat)) (d : Nat) :
    accMode .mBR (dfaL L) (dfaR ((.O,1)::(.Z,1)::(.W,d)::R))=false := by
  cases d
  · exact bO2Z2WCore _ _ true
  · exact bO2Z2WCore _ _ false

private theorem bO2Z3WOCore : ∀ l : Fin 8, ∀ r : Fin 22, ∀ b : Bool,
    accMode .mBR l
      (let x := dfaStep r 1
       let w := if b then dfaStepW x else dfaStepW (dfaStepW x)
       let z := dfaStep (dfaStep (dfaStep w 0) 0) 0
       dfaStep (dfaStep z 1) 1) = false := by decide

theorem bGuardNoO2Z3WO (L : List (TokL × Nat)) (R : List (TokR × Nat)) (d j : Nat) :
    accMode .mBR (dfaL L) (dfaR ((.O,1)::(.Z,2)::(.W,d)::(.O,j)::R))=false := by
  obtain ⟨r,hr⟩ := rightRunIsOne j R
  change accMode .mBR (dfaL L)
    (dfaStep (dfaStep (dfaStep (dfaStep (dfaStep (dfaStepRec (dfaR ((.O,j)::R)) .W d) 0) 0) 0) 1) 1)=false
  rw [hr]
  cases d
  · exact bO2Z3WOCore _ r true
  · exact bO2Z3WOCore _ r false

#print axioms bRootRightNotZero
#print axioms aGuardNoWordZTwoWordOne
#print axioms bGuardNoO2Z2W
#print axioms bGuardNoO2Z3WO

private theorem pureAList (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : RightLanguage ⟨.mAR,L,R⟩) : pureR R=true := by
  cases h with | pure _ hp => exact hp

private theorem notAdjacentAfterOZRight (c k : Nat) (R : List (TokR × Nat))
    (h : validSideR ((.O,c)::(.Z,k)::R)=true) : validSideR ((.Z,k)::R)=true := by
  simpa [validSideR] using h

private theorem pushOneNeverRightZero (R T : List (TokR × Nat)) (d : Nat)
    (h : pushOR 1 R=(.Z,d)::T) : False :=
  pushOneNeverZeroRight R ⟨d,T,h⟩

/-- An A with a Z-headed right and a nontrivial left tail can only have
come from A's right-word return. The right W count at that predecessor
is positive even in actual multiplicities. -/
theorem aZeroRightWithLeftTailComesFromA {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mAR) (L : List (TokL × Nat)) (a b : TokL × Nat)
    (hl : s.L=(.O,0)::a::b::L)
    (d : Nat) (R : List (TokR × Nat)) (hr : s.R=(.Z,d)::R) :
    ∃ i j p, i+1=n ∧ MacroAt i p ∧ p.mode=.mAR ∧ p.R=(.W,j)::(.Z,d)::R ∧ j%2=1 ∧ stepMacro p=some s := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hreach := macroAtReach hp
    have hv := canonical _ hreach
    have hC := cNoLongLeftFromRoot p hreach canonical guarded
    have hCZ := cNoZeroLeftFromRoot p hreach canonical guarded
    have hCO := guarded _ hreach
    have hE := eRightFromRoot p hreach guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      have hstep := hs
      macro_cases hs into s <;> try contradiction
      rename_i _ j Rt hh
      dsimp only at hr
      have hpar : ¬ j%2=0 := by simpa using hh
      exact ⟨k,j,_,rfl,hp,rfl,congrArg (fun T => (.W,j)::T) hr,by omega,hstep⟩
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (simp at hl; done)
        | (dsimp only at hr
           rw [hr] at hv
           have hz := notAdjacentAfterOZRight _ 0 ((.Z,d)::R) hv.2
           exact (adjacentZeroR 0 d R hz).elim)
    | mCL =>
      obtain ⟨j,R',rfl⟩ := cGuardRightO T S hCO
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hC rfl ⟨_,_,rfl⟩).elim
        | exact (hCZ rfl ⟨_,_,rfl⟩).elim
        | (simp at hr)
    | mEL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (pushOneNeverRightZero _ _ _ hr).elim
        | (obtain ⟨w,T',hW⟩ := hE rfl
           change S=_ at hW
           subst S
           simp at hr)
    | mFL => macro_cases hs into s <;> contradiction

private theorem zeroAIntoWordClock (a d : Nat) (R : List (TokR × Nat))
    (hv : validSideR ((.Z,d+1)::R)=true)
    (hp : pureR ((.Z,d+1)::R)=true)
    (hc : CWordClockAfter a (pushOR 1 (tailZR d R))) :
    d=0 ∧ ∃ j v T, R=(.W,j)::(.O,v)::T ∧ (j+a)%2=1 := by
  cases d with
  | succ d =>
    change CWordClockAfter a ((.O,0)::(.Z,d)::R) at hc
    rcases hc with ⟨n,T,he,_⟩ | ⟨j,v,T,he,_⟩ <;> simp at he
  | zero =>
    rcases R with _ | ⟨⟨t,k⟩,R⟩
    · change CWordClockAfter a [(TokR.O,0)] at hc
      rcases hc with ⟨n,T,he,_⟩ | ⟨j,v,T,he,_⟩ <;> simp at he
    cases t with
    | O => simp [pureR] at hp
    | Z => exact (adjacentZeroR _ _ _ hv).elim
    | W =>
      change CWordClockAfter a ((.O,0)::(.W,k)::R) at hc
      rcases hc with ⟨n,T,he,_⟩ | ⟨j,v,T,he,hp⟩
      · simp at he
      · have hk := (Prod.mk.inj (List.cons.inj (List.cons.inj he).2).1).2
        have hR := (List.cons.inj (List.cons.inj he).2).2
        exact ⟨rfl,k,v,T,congrArg (fun T => (.W,k)::T) hR,by omega⟩

/-- Direct A-to-C entrance is impossible for the zero-leading C support
clock on the short prefix. It would require an A self-sweep across the
rejected W/Z2/W/O right prefix. -/
theorem zeroLeadingCNotDirectFromA {n : Nat} {s t : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (a d : Nat) (x y : TokL × Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::x::y::L) (hr : s.R=(.Z,d+1)::R) (hm : s.mode=.mAR)
    (hs : stepMacro s=some t) (hclock : CWordClockAfter a t.R) : False := by
  have hre := macroAtReach h
  have hv := (canonical _ hre).2
  have hRL := rightLanguageBeforeObstruction h canonical guarded ho
  rcases s with ⟨m,S,T⟩
  change m=.mAR at hm
  change S=_ at hl
  change T=_ at hr
  subst m S T
  have hr' : t.R = pushOR 1 (tailZR d R) := (congrArg GLCState.R (Option.some.inj hs)).symm
  rw [hr'] at hclock
  obtain ⟨rfl,j,v,T,rfl,_⟩ := zeroAIntoWordClock a d R hv (pureAList _ _ hRL) hclock
  obtain ⟨i,k,p,hi,hp,hm,hR,hk,_⟩ :=
    aZeroRightWithLeftTailComesFromA h canonical guarded rfl L x y rfl 1 _ rfl
  have hg := guarded _ (macroAtReach hp)
  rw [hm,hR,aGuardNoWordZTwoWordOne] at hg
  contradiction

#print axioms aZeroRightWithLeftTailComesFromA
#print axioms zeroLeadingCNotDirectFromA

private theorem zeroTwoWordSource (d w : Nat) (L T : List (TokL × Nat))
    (hO : d=0 ∨ ¬OTop L)
    (h : pushZL (d+1) L=(.Z,1)::(.W,w)::T) :
    (d=0 ∧ L=(.Z,0)::(.W,w)::T) ∨ (d=1 ∧ L=(.W,w)::T) := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · cases d <;> simp [pushZL,pushZ1L] at h
  cases d with
  | zero =>
    change pushZ1L ((t,k)::L) = _ at h
    cases t with
    | W => simp [pushZ1L] at h
    | Z =>
      simp [pushZ1L] at h
      obtain ⟨hk,rfl⟩ := h
      have hk' : k=0 := by omega
      exact Or.inl ⟨rfl,by rw [hk']⟩
    | O =>
      rcases k with _ | _ | k
      · simp [pushZ1L] at h
      · rcases L with _ | ⟨⟨t,j⟩,L⟩
        · simp [pushZ1L,pushWL] at h
        · cases t <;> simp [pushZ1L,pushWL] at h
      · simp [pushZ1L] at h
  | succ d =>
    have hn := hO.resolve_left (by omega)
    cases t with
    | O => exact (hn ⟨k,L,rfl⟩).elim
    | Z =>
      change (TokL.Z,k+1+d+1)::L = _ at h
      simp at h
    | W =>
      simp [pushZL,pushZ1L] at h
      obtain ⟨h0,rfl,rfl⟩ := h
      have hd : d=0 := by omega
      exact Or.inr ⟨by omega,rfl⟩

/-- The two relevant B writes restore a W head before the old Z2/W
payload. A zero word count at the output is ruled out by the pinned guard. -/
theorem bWriteBeforeZeroWordNeedsPositive {s : Config} (h : MacroReach s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mBR) (a c w : Nat) (Q : List (TokL × Nat))
    (hr : (∃ j R, s.R=(.O,c)::(.Z,1)::(.W,j)::R) ∨
      (∃ j v R, s.R=(.O,c)::(.Z,2)::(.W,j)::(.O,v)::R))
    (hl : pushZL (c+1) s.L=tailWL a ((.Z,1)::(.W,w)::Q)) :
    ∃ b, a=b+1 ∧ c=0 ∧ s.L=(.O,1)::tailWL b ((.Z,1)::(.W,w)::Q) := by
  cases a with
  | succ b =>
    change pushZL (c+1) s.L = (.W,b)::(.Z,1)::(.W,w)::Q at hl
    obtain ⟨rfl,he⟩ := writeWordOverZTwoInverse c b s.L ((.W,w)::Q) hl
    exact ⟨b,rfl,rfl,he⟩
  | zero =>
    have hno : c=0 ∨ ¬OTop s.L := by
      cases c with
      | zero => exact Or.inl rfl
      | succ c =>
        right
        intro hO
        have hR : ∃ T, s.R=(.O,c+1)::T := by
          rcases hr with ⟨_,_,he⟩ | ⟨_,_,_,he⟩ <;> exact ⟨_,he⟩
        obtain ⟨T,he⟩ := hR
        exact root_not_bad_b_zero_write _ h canonical guarded ⟨hm,hO,_,_,he⟩
    obtain he | he := zeroTwoWordSource c w s.L Q hno hl
    · obtain ⟨rfl,hL⟩ := he
      obtain ⟨v,T,hR⟩ := bZeroLeftFromRoot _ h guarded hm ⟨0,_,hL⟩
      rcases hr with ⟨_,_,hr⟩ | ⟨_,_,_,hr⟩ <;> rw [hr] at hR <;> simp at hR
    · obtain ⟨rfl,hL⟩ := he
      have hg := guarded _ h
      rcases hr with ⟨j,R,hr⟩ | ⟨j,v,R,hr⟩
      · rw [hm,hr,bGuardNoO2Z2W] at hg
        contradiction
      · rw [hm,hr,bGuardNoO2Z3WO] at hg
        contradiction

#print axioms bWriteBeforeZeroWordNeedsPositive

private theorem fTwoLeftComesFromX (L T : List (TokL × Nat)) (R : List (TokR × Nat))
    (s : Config) (hv : validSideL ((.O,0)::L)=true)
    (hs : stepMacro ⟨.mFL,(.O,0)::L,R⟩=some s) (hl : s.L=(.O,1)::T) :
    L=(.Z,0)::(.O,0)::T := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · simp [stepMacro] at hs
    subst s
    simp at hl
  cases t with
  | O => simp [stepMacro] at hs
  | W =>
    simp [stepMacro] at hs
    subst s
    change pushOL 3 (tailWL k L) = _ at hl
    rcases h : tailWL k L with _ | ⟨⟨t,j⟩,S⟩
    · simp [h,pushOL] at hl
    · cases t <;> simp [h,pushOL] at hl
  | Z =>
    simp [stepMacro] at hs
    subst s
    cases k with
    | succ k => simp [tailZL,pushOL] at hl
    | zero =>
      rcases L with _ | ⟨⟨t,k⟩,L⟩
      · simp [tailZL,pushOL] at hl
      cases t with
      | W => simp [tailZL,pushOL] at hl
      | Z => simp [tailZL,pushOL] at hl
      | O =>
        simp [tailZL,pushOL] at hl
        obtain ⟨hk,rfl⟩ := hl
        have h0 : k=0 := by omega
        simp [h0]

theorem bTwoWithLongZeroRightNeedsFOne {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (T : List (TokL × Nat)) (e : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::T) (hr : s.R=(.O,0)::(.Z,e+1)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::T,(.Z,e+1)::R⟩ := by
  cases h with
  | root => simp [macroRoot] at hr
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hreach := macroAtReach hp
    have hb := rightLanguageBeforeObstruction hp canonical guarded hprefix
    have hv := (canonical _ hreach).1
    have hg := guarded _ hreach
    have hO : OTop s.L := ⟨1,T,hl⟩
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr
           rw [hr] at hb
           exact (badZORightAtA _ _ _ _ hb).elim)
        | exact (aWordLeftNonO _ _ hO).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [OTop] at hO; done)
        | (dsimp only at hr
           rw [hr] at hb
           exact (badSecondZORightAtB _ _ _ _ _ hb).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      dsimp only at hl
      rw [hl] at hv
      exact (adjacentL _ _ _ hv).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,L',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change L = _ at hL
      subst L
      have hn : startsOR S=false := by
        rcases S with _ | ⟨⟨t,j⟩,Rt⟩
        · rfl
        cases t with
        | Z => rfl
        | W => rfl
        | O => exact (fGuardNoRightO _ _ _ hg).elim
      rcases ha with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 L' S s rfl hs
        have hS := pushOneOnNonOInv S _ hn (hproj.symm.trans hr)
        have hL := fTwoLeftComesFromX L' T S s hv hs hl
        subst S L'
        exact ⟨k,rfl,hp⟩
      · obtain ⟨_,hproj⟩ := fRightProj 2 L' S s rfl hs
        change s.R=pushOR 1 (push01PairsR 1 S) at hproj
        rw [fPairWrite _ hn,hr] at hproj
        simp at hproj

private theorem rightLongZeroInverse (c e : Nat) (R T : List (TokR × Nat))
    (h : pushZ1R (tailOR c R)=(.Z,e+1)::T) : c=0 ∧ R=(.Z,e)::T := by
  rcases c with _ | _ | c
  · rcases R with _ | ⟨⟨t,k⟩,R⟩
    · simp [tailOR,pushZ1R] at h
    cases t with
    | W => simp [tailOR,pushZ1R] at h
    | Z =>
      simp [tailOR,pushZ1R] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨rfl,rfl⟩
    | O =>
      rcases k with _ | _ | k
      · simp [tailOR,pushZ1R] at h
      · exact (pushOneWNeverZ _ _ _ h).elim
      · simp [tailOR,pushZ1R] at h
  · simp [tailOR,pushZ1R] at h
  · cases c with
    | zero => exact (pushOneWNeverZ _ _ _ h).elim
    | succ c =>
      change (TokR.W,0)::(.O,c)::R = _ at h
      simp at h

private theorem zeroAfterPushOneNeverLongZero (e : Nat) (R T : List (TokR × Nat))
    (h : pushZ1R (pushOR 1 R)=(.Z,e+1)::T) : False := by
  rcases R with _ | ⟨⟨t,j⟩,R⟩
  · simp [pushZ1R,pushOR] at h
  cases t with
  | W => simp [pushZ1R,pushOR] at h
  | Z => simp [pushZ1R,pushOR] at h
  | O =>
    cases j with
    | zero => exact pushOneWNeverZ _ _ _ h
    | succ j => simp [pushZ1R,pushOR] at h

theorem fLongRightZeroNeedsA {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mFL) (L : List (TokL × Nat)) (e : Nat) (R : List (TokR × Nat))
    (hl : s.L=L) (hr : s.R=(.Z,e+1)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mAR,L,(.O,0)::(.Z,e)::R⟩ := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨rfl,rfl⟩ := rightLongZeroInverse _ e _ R hr
      change T=_ at hl
      subst T
      exact ⟨k,rfl,hp⟩
    | mBR =>
      macro_cases hs into s <;> try contradiction
      exact (zeroAfterPushOneNeverLongZero _ _ _ hr).elim
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨k',L',he,hL⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change T=_ at he
      subst T
      rcases hL with rfl | rfl <;> macro_cases hs into s <;> contradiction

#print axioms bTwoWithLongZeroRightNeedsFOne
#print axioms fLongRightZeroNeedsA

inductive BTwoWordRightIncoming (L : List (TokL × Nat)) (b : Nat) (R : List (TokR × Nat)) : Config → Prop
  | fromA : BTwoWordRightIncoming L b R ⟨.mAR,(.O,0)::L,(.Z,0)::(.W,b)::R⟩
  | fromB (d : Nat) (T : List (TokL × Nat)) : pushZL (d+1) T=L →
      BTwoWordRightIncoming L b R ⟨.mBR,T,(.O,d)::(.Z,1)::(.W,b)::R⟩

private theorem pushOneOnlyFromOne (T L : List (TokL × Nat)) (h : pushOL 1 T=(.O,1)::L) :
    T=(.O,0)::L := by
  rcases T with _ | ⟨⟨t,k⟩,T⟩
  · simp [pushOL] at h
  cases t with
  | Z => simp [pushOL] at h
  | W => simp [pushOL] at h
  | O =>
    simp [pushOL] at h
    obtain ⟨hk,rfl⟩ := h
    have h0 : k=0 := by omega
    rw [h0]

theorem bTwoWordRightHasEarlierAB {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (L : List (TokL × Nat)) (b : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::L) (hr : s.R=(.W,b)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ BTwoWordRightIncoming L b R p := by
  cases h with
  | root => simp [macroRoot] at hr
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hreach := macroAtReach hp
    have hv := (canonical _ hreach).1
    have hg := guarded _ hreach
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (obtain ⟨d,U,hU⟩ := startsO_pushOne _
           dsimp only at hr
           rw [hr] at hU
           cases hU)
        | (have he := pushOneOnlyFromOne T L hl
           dsimp only at hr
           rw [he,hr] at hp
           exact ⟨k,_,rfl,hp,.fromA⟩)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (obtain ⟨j,U,hU⟩ := startsO_pushOne _
           dsimp only at hr
           rw [hr] at hU
           cases hU)
        | (have he := pushTwoExactTail _ _ hl
           dsimp only at hr
           rw [hr] at hp
           exact ⟨k,_,rfl,hp,.fromB _ T he⟩)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      dsimp only at hl
      rw [hl] at hv
      exact (adjacentL _ _ _ hv).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,L',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change T=_ at hL
      subst T
      have ha' : a%2=0 := by rcases ha with rfl | rfl <;> decide
      obtain ⟨_,hproj⟩ := fRightProj a L' S s ha' hs
      obtain ⟨d,U,hU⟩ := startsO_pushOne _
      rw [hr] at hproj
      rw [hU] at hproj
      simp at hproj

private theorem pushMoreWordInverse (h a : Nat) (L T : List (TokL × Nat))
    (hpos : h>0) (he : pushWL h L=tailWL a T) (hn : ¬WordLeft T) :
    ∃ t, a=t+h ∧ L=tailWL t T := by
  cases h with
  | zero => omega
  | succ h =>
    cases a with
    | zero => exact (hn ((wLeftPositive h L) |> fun ⟨k,S,hS⟩ => ⟨k,S,he.symm.trans hS⟩)).elim
    | succ a =>
      rcases L with _ | ⟨⟨tok,k⟩,L⟩
      · change (TokL.W,h)::[]=(.W,a)::T at he
        have ha := (Prod.mk.inj (List.cons.inj he).1).2
        have ht := (List.cons.inj he).2
        exact ⟨0,by omega,ht⟩
      cases tok with
      | O =>
        change (TokL.W,h)::(.O,k)::L=(.W,a)::T at he
        have ha := (Prod.mk.inj (List.cons.inj he).1).2
        exact ⟨0,by omega,(List.cons.inj he).2⟩
      | Z =>
        change (TokL.W,h)::(.Z,k)::L=(.W,a)::T at he
        have ha := (Prod.mk.inj (List.cons.inj he).1).2
        exact ⟨0,by omega,(List.cons.inj he).2⟩
      | W =>
        change (TokL.W,k+h+1)::L=(.W,a)::T at he
        have ha := (Prod.mk.inj (List.cons.inj he).1).2
        exact ⟨k+1,by omega,congrArg (fun T => (.W,k)::T) (List.cons.inj he).2⟩

private theorem wordAddLoop (j : Nat) (L : List (TokL × Nat)) (hj : j%2=1) :
    pushWL (2*(j/2)+1) (pushWL 1 L)=pushWL (j+1) L := by
  have he : 2*(j/2)+1=j := by omega
  rw [he]
  rcases j with _ | j
  · omega
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · simp [pushWL]
  cases t with
  | W => simp [pushWL] <;> omega
  | Z => simp [pushWL]
  | O => simp [pushWL]

#print axioms bTwoWordRightHasEarlierAB

inductive ZeroLeadingARoute (Q : List (TokL × Nat)) : Config → Prop
  | selfSweep (t h b : Nat) (R : List (TokR × Nat)) : t%2=0 → h%2=1 →
      ZeroLeadingARoute Q ⟨.mAR,(.O,0)::tailWL t Q,(.W,h)::(.Z,0)::(.W,b)::R⟩
  | throughB (t b : Nat) (R : List (TokR × Nat)) : t%2=1 →
      ZeroLeadingARoute Q ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::tailWL t Q,(.O,0)::(.Z,0)::(.W,b)::R⟩
  | directC (t b v : Nat) (R : List (TokR × Nat)) : (t+b+1)%2=1 →
      ZeroLeadingARoute Q ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::tailWL t Q,(.O,0)::(.Z,1)::(.W,b)::(.O,v)::R⟩

private theorem zeroWordHasTwoEntries (a w : Nat) (L : List (TokL × Nat)) :
    ∃ x y T, tailWL a ((.Z,1)::(.W,w)::L)=x::y::T := by
  cases a <;> exact ⟨_,_,_,rfl⟩

private theorem bNonOneIntoZeroClock (a : Nat) (R : List (TokR × Nat)) (L : List (TokL × Nat))
    (s : Config) (hn : startsOR R=false) (hz : ¬ZeroRight R)
    (hs : stepMacro ⟨.mBR,L,R⟩=some s) (hclock : CWordClockAfter a s.R) :
    ∃ j T, R=(.W,j)::T ∧ a%2=0 := by
  rcases R with _ | ⟨⟨t,j⟩,R⟩
  · have hs' : s.R=[(.O,0)] := (congrArg GLCState.R (Option.some.inj hs)).symm
    rw [hs'] at hclock
    rcases hclock with ⟨_,_,he,_⟩ | ⟨_,_,_,he,_⟩ <;> simp at he
  cases t with
  | Z => exact (hz ⟨j,R,rfl⟩).elim
  | O => simp [startsOR] at hn
  | W =>
    have hs' : s.R=pushOR 3 (tailWR j R) := (congrArg GLCState.R (Option.some.inj hs)).symm
    -- Pushing three ones always leaves count >=3, even if it merges.
    have hLong : ∃ k T, pushOR 3 (tailWR j R)=(.O,k+2)::T := by
      rcases hh : tailWR j R with _ | ⟨⟨t,k⟩,T⟩
      · exact ⟨0,[],rfl⟩
      · cases t with
        | Z => exact ⟨0,_,rfl⟩
        | W => exact ⟨0,_,rfl⟩
        | O => exact ⟨k+1,_,rfl⟩
    obtain ⟨k,T,hT⟩ := hLong
    rw [hs',hT] at hclock
    rcases hclock with ⟨_,_,_,he⟩ | ⟨_,_,_,he,_⟩
    · exact ⟨j,R,rfl,he⟩
    · simp at he

private theorem bLongZeroWriteClock (a c e : Nat) (K : List (TokL × Nat)) (R : List (TokR × Nat))
    (s : Config) (hp : RightLanguage ⟨.mBR,K,(.O,c)::(.Z,e+2)::R⟩)
    (hv : validSideR ((.O,c)::(.Z,e+2)::R)=true)
    (hs : stepMacro ⟨.mBR,K,(.O,c)::(.Z,e+2)::R⟩=some s)
    (hclock : CWordClockAfter a s.R) :
    e=0 ∧ ∃ j v T, R=(.W,j)::(.O,v)::T ∧ (j+a)%2=1 := by
  have hr : s.R=pushOR 1 (tailZR e R) := (congrArg GLCState.R (Option.some.inj hs)).symm
  rw [hr] at hclock
  have hPure : pureR ((.Z,e+1)::R)=true := by
    have H (s : Config) (h : RightLanguage s)
        (he : s=⟨.mBR,K,(.O,c)::(.Z,e+2)::R⟩) : pureR ((.Z,e+1)::R)=true := by
      cases h with
      | pure s hh =>
        subst s
        rcases R with _ | ⟨⟨t,d⟩,R⟩
        · rfl
        cases t <;> simpa [pureR] using hh
      | bPair LL RR hh =>
        have hR := congrArg GLCState.R he
        simp at hR
      | fPair LL RR hh =>
        have hM := congrArg GLCState.mode he
        cases hM
    exact H _ hp rfl
  have hV : validSideR ((.Z,e+1)::R)=true := by
    rcases R with _ | ⟨⟨t,d⟩,R⟩
    · simp [validSideR] at hv
    · cases t with
      | O => simp [pureR] at hPure
      | Z => simp [validSideR] at hv
      | W => simpa [validSideR] using hv
  exact zeroAIntoWordClock a e R hV hPure hclock

private theorem aZeroOneWordNeedsEvenAddition {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mAR) (a b w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::tailWL a ((.Z,1)::(.W,w)::L))
    (hr : s.R=(.Z,0)::(.W,b)::R) (ha : a%2=0) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ ZeroLeadingARoute ((.Z,1)::(.W,w)::L) p := by
  obtain ⟨x,y,T,hT⟩ := zeroWordHasTwoEntries a w L
  have hl' : s.L=(.O,0)::x::y::T := hl.trans (congrArg (fun T => (.O,0)::T) hT)
  obtain ⟨i,j,p,hi,hp,hmode,hR,hj,hstep⟩ :=
    aZeroRightWithLeftTailComesFromA h canonical guarded hm T x y hl' 0 _ hr
  have hreach := macroAtReach hp
  obtain ⟨k,U,hU⟩ := aLeftFromRoot p hreach hmode
  have hk : k=0 := by
    cases k with
    | zero => rfl
    | succ k =>
      obtain ⟨d,V,hV⟩ := aAtLeastTwoHasRightOFromRoot p hreach guarded hmode ⟨k,U,hU⟩
      rw [hR] at hV
      cases hV
  subst k
  rcases p with ⟨mode,S,V⟩
  change mode=.mAR at hmode
  change S=_ at hU
  change V=_ at hR
  subst mode S V
  have hbool : (j%2 == 0)=false := by simp [hj]
  simp only [stepMacro,hbool,Bool.false_eq_true,ite_false,Option.some.injEq] at hstep
  have he := (congrArg GLCState.L hstep).trans hl
  change pushOL 1 (pushWL (2*(j/2)+1) (pushWL 1 U))=_ at he
  have he' := pushOL1SingleExposes _ _ he
  rw [wordAddLoop j U hj] at he'
  obtain ⟨t,hat,hV⟩ := pushMoreWordInverse (j+1) a U ((.Z,1)::(.W,w)::L)
    (by omega) he' (by simp [WordLeft])
  subst U
  exact ⟨i,_,hi,hp,.selfSweep t j b R (by omega) hj⟩

#print axioms aZeroOneWordNeedsEvenAddition

private theorem cZeroClockNeedsEarlierARoute {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mCL) (a w : Nat) (L : List (TokL × Nat))
    (hl : s.L=(.O,1)::tailWL a ((.Z,1)::(.W,w)::L))
    (hc : CWordClockAfter a s.R) :
    ∃ i p, i<n ∧ MacroAt i p ∧ ZeroLeadingARoute ((.Z,1)::(.W,w)::L) p := by
  obtain ⟨i,p,hi,hp,hT⟩ := cTwoEntryHasEarlierAB h canonical guarded hm _ hl
  have hoi : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
  have hstep := macroAtStepTo hp (hi.symm ▸ h)
  cases hT with
  | fromA d R =>
    obtain ⟨x,y,T,hT⟩ := zeroWordHasTwoEntries a w L
    exact (zeroLeadingCNotDirectFromA hp canonical guarded hoi a d x y T R
      (congrArg (fun T => (.O,0)::T) hT) rfl rfl hstep hc).elim
  | fromBNonOne R hn =>
    have hz := bRootRightNotZero _ (macroAtReach hp) canonical rfl
    obtain ⟨b,R,rfl,ha⟩ := bNonOneIntoZeroClock a R _ s hn hz hstep hc
    obtain ⟨j,u,hj,hu,hroute⟩ := bTwoWordRightHasEarlierAB hp canonical guarded hoi rfl _ b R rfl rfl
    have hoj : NoAShortObstructionBefore j := fun k hk v hv => ho k (by omega) v hv
    cases hroute with
    | fromA =>
      obtain ⟨k,v,hk,hv,hA⟩ := aZeroOneWordNeedsEvenAddition hu canonical guarded rfl a b w L R rfl rfl ha
      exact ⟨k,v,by omega,hv,hA⟩
    | fromB d T hb =>
      obtain ⟨t,hat,rfl,hL⟩ := bWriteBeforeZeroWordNeedsPositive (macroAtReach hu)
        canonical guarded rfl a d w L (Or.inl ⟨b,R,rfl⟩) hb
      change T = _ at hL
      subst T
      obtain ⟨k,hk,hF⟩ := bTwoWithLongZeroRightNeedsFOne hu canonical guarded hoj rfl _ 0 _ rfl rfl
      have hok : NoAShortObstructionBefore k := fun l hl u hu => ho l (by omega) u hu
      obtain ⟨l,hl,hA⟩ := fLongRightZeroNeedsA hF canonical guarded hok rfl _ 0 _ rfl rfl
      exact ⟨l,_,by omega,hA,.throughB t b R (by omega)⟩
  | fromBWrite c e T R hb =>
    have hreach := macroAtReach hp
    have hRL := rightLanguageBeforeObstruction hp canonical guarded hoi
    obtain ⟨rfl,j,v,R,rfl,hpar⟩ := bLongZeroWriteClock a c e T R s hRL (canonical _ hreach).2 hstep hc
    obtain ⟨t,hat,rfl,hL⟩ := bWriteBeforeZeroWordNeedsPositive hreach canonical guarded rfl a c w L
      (Or.inr ⟨j,v,R,rfl⟩) hb
    change T = _ at hL
    subst T
    obtain ⟨k,hk,hF⟩ := bTwoWithLongZeroRightNeedsFOne hp canonical guarded hoi rfl _ 1 _ rfl rfl
    have hok : NoAShortObstructionBefore k := fun l hl u hu => ho l (by omega) u hu
    obtain ⟨l,hl,hA⟩ := fLongRightZeroNeedsA hF canonical guarded hok rfl _ 1 _ rfl rfl
    exact ⟨l,_,by omega,hA,.directC t j v R (by omega)⟩

/-- All zero-leading C support cases pull back to one of the three exact
A entry languages, without a bound on either strip or on the deeper tail. -/
theorem cZeroBeforePreparatoryNeedsARoute {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hC : CZBeforePreparatory s) :
    ∃ i t, i<n ∧ MacroAt i t ∧ ∃ w L, (w>0 ∨ ¬OddOTop L) ∧ ZeroLeadingARoute ((.Z,1)::(.W,w)::L) t := by
  obtain ⟨w,L,hqual,hclock⟩ := hC
  cases hclock with
  | direct R hR =>
    obtain ⟨i,t,hi,ht,hA⟩ := cZeroClockNeedsEarlierARoute h canonical guarded ho rfl 0 w L rfl hR
    exact ⟨i,t,hi,ht,w,L,hqual,hA⟩
  | strip k R hR =>
    obtain ⟨i,t,hi,ht,hA⟩ := cZeroClockNeedsEarlierARoute h canonical guarded ho rfl (k+1) w L rfl hR
    exact ⟨i,t,hi,ht,w,L,hqual,hA⟩

#print axioms cZeroBeforePreparatoryNeedsARoute

private theorem bZThenOneRightPair (c : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : RightLanguage ⟨.mBR,L,(.O,c)::(.Z,0)::(.O,0)::R⟩) : c=0 := by
  generalize he : (⟨.mBR,L,(.O,c)::(.Z,0)::(.O,0)::R⟩ : Config) = s at h
  cases h with
  | pure _ hp =>
    subst s
    simp [pureR] at hp
  | bPair LL RR hp =>
    exact (Prod.mk.inj (List.cons.inj (congrArg GLCState.R he)).1).2
  | fPair LL RR hp =>
    have hm := congrArg GLCState.mode he
    cases hm

private theorem aOneXAtOneRightPreviousB (s t : Config) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (hc : s.mode=.mCL → ¬ZeroLeft s.L ∧ ¬ThreeOrMore s.L)
    (hv : validSideL s.L=true) (hp : ¬HasPairObstruction s.L) (hb : ¬BadBZeroWrite s)
    (he : s.mode=.mEL → WTop s.R)
    (hs : stepMacro s=some t) (hm : t.mode=.mAR)
    (hh : t.L=(.O,0)::(.Z,0)::(.O,0)::T) (hr : t.R=(.O,0)::R) :
    s.mode=.mBR ∧ s.L=(.O,0)::T := by
  by_cases hn : s.mode=.mBR ∧ s.L=(.O,0)::T
  · exact hn
  · have hb' : s.mode=.mBR → s.L≠(.O,0)::T := fun hb hl => hn ⟨hb,hl⟩
    obtain ⟨hmode,_,hR⟩ := aOneXWordPred s t T hc hv hp hb hb' hs hm hh
    obtain ⟨w,U,hW⟩ := he hmode
    rw [hr,hW] at hR
    cases hR

/-- An A boundary with the left X and a right O1 must have consumed the
preceding B's pair, provided there was no earlier pair obstruction on the left. -/
theorem aOneXAtOneRightNeedsBPair {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hm : s.mode=.mAR) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.Z,0)::(.O,0)::L) (hr : s.R=(.O,0)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mBR,(.O,0)::L,(.O,0)::(.Z,0)::(.O,0)::R⟩ := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hreach := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hreach canonical guarded
    have hcZ := cNoZeroLeftFromRoot p hreach canonical guarded
    have he := eRightFromRoot p hreach guarded
    have hv := (canonical _ hreach).1
    have hbad := root_not_bad_b_zero_write _ hreach canonical guarded
    have hRV := rightLanguageBeforeObstruction hp canonical guarded (fun j hj u hu => ho j (by omega) u hu)
    obtain ⟨hmP,hlP⟩ := aOneXAtOneRightPreviousB p s L R
      (fun hm => ⟨hcZ hm,hcno hm⟩) hv (hpair k (by omega) p hp) hbad he hs hm hl hr
    rcases p with ⟨m,T,S⟩
    change m=.mBR at hmP
    change T=_ at hlP
    subst m T
    macro_cases hs into s <;> try contradiction
    all_goals first
      | (simp at hr; done)
      | (dsimp only at hr
         rw [hr] at hp hRV
         have hc := bZThenOneRightPair _ _ _ hRV
         subst_vars
         exact ⟨k,rfl,hp⟩)

#print axioms aOneXAtOneRightNeedsBPair

private theorem fPairWithOneWordInverse (a w : Nat) (L T : List (TokL × Nat)) (R : List (TokR × Nat))
    (s : Config) (ha : a=0 ∨ a=2) (hs : stepMacro ⟨.mFL,(.O,a)::L,R⟩=some s)
    (hl : s.L=(.O,0)::(.W,w)::T) : L=(.Z,0)::(.W,w)::T := by
  rcases ha with rfl | rfl <;> macro_cases hs into s <;>
    first
    | (simp at hl; done)
    | exact (pushOL3NotSingle _ _ hl).elim
    | (rename_i _ e K
       have he := pushOL1SingleExposes _ _ hl
       change tailZL e K = _ at he
       cases e with
       | zero => change K=_ at he; rw [he]
       | succ e => simp [tailZL] at he)

theorem bOneWordPairNeedsFOrigins {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (w : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.W,w)::T) (hr : s.R=(.O,0)::(.Z,0)::(.O,0)::R) :
    ∃ i, i+1=n ∧
      (MacroAt i ⟨.mFL,(.O,0)::(.Z,0)::(.W,w)::T,(.Z,0)::(.O,0)::R⟩ ∨
       MacroAt i ⟨.mFL,(.O,2)::(.Z,0)::(.W,w)::T,R⟩) := by
  cases h with
  | root => simp [macroRoot] at hr
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hreach := macroAtReach hp
    have hRL := rightLanguageBeforeObstruction hp canonical guarded hprefix
    have hv := (canonical _ hreach).1
    have hg := guarded _ hreach
    have hO : OTop s.L := ⟨0,_,hl⟩
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr
           rw [hr] at hRL
           exact (badZORightAtA _ _ _ _ hRL).elim)
        | exact (aWordLeftNonO _ _ hO).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [OTop] at hO; done)
        | (dsimp only at hr
           rw [hr] at hRL
           exact (badSecondZORightAtB _ _ _ _ _ hRL).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      dsimp only at hl
      rw [hl] at hv
      exact (adjacentL _ _ _ hv).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,L',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change L = _ at hL
      subst L
      have hn : startsOR S=false := by
        rcases S with _ | ⟨⟨t,j⟩,Rt⟩
        · rfl
        cases t with
        | Z => rfl
        | W => rfl
        | O => exact (fGuardNoRightO _ _ _ hg).elim
      have hLt := fPairWithOneWordInverse a w L' T S s ha hs hl
      subst L'
      rcases ha with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 _ S s rfl hs
        have hS := pushOneOnNonOInv S _ hn (hproj.symm.trans hr)
        subst S
        exact ⟨k,rfl,Or.inl hp⟩
      · obtain ⟨_,hproj⟩ := fRightProj 2 _ S s rfl hs
        change s.R=pushOR 1 (push01PairsR 1 S) at hproj
        rw [fPairWrite _ hn,hr] at hproj
        have hS := (List.cons.inj (List.cons.inj (List.cons.inj hproj).2).2).2
        subst S
        exact ⟨k,rfl,Or.inr hp⟩

#print axioms bOneWordPairNeedsFOrigins
theorem aOneZTailNoLongRight {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode = .mAR) (L : List (TokL × Nat)) (z j : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.Z,z)::L) (hr : s.R=(.O,j+1)::R) : False := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hreach := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hreach canonical guarded
    have hzno := cNoZeroLeftFromRoot p hreach canonical guarded
    have hAO := aAtLeastTwoHasRightOFromRoot p hreach guarded
    have hAL := aLeftFromRoot p hreach
    have hEW := eRightFromRoot p hreach guarded
    have hRV := rightLanguageBeforeObstruction hp canonical guarded (fun i hi u hu => ho i (by omega) u hu)
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      rename_i _ d Rt hparity
      obtain ⟨a,T',he⟩ := hAL rfl
      cases a with
      | zero =>
        change T = _ at he
        subst T
        obtain ⟨j',Q,hh⟩ := wPushAgainLong (2*(d/2)) T'
        change pushOL 1 (pushWL (_+1) (pushWL 1 T')) = _ at hl
        rw [hh] at hl
        simp [pushOL] at hl
      | succ a =>
        obtain ⟨b,U,hS⟩ := hAO rfl ⟨a,T',he⟩
        cases hS
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr
           rw [hr] at hRV
           exact bZThenLongOImpossible _ _ _ _ hRV)
        | (simp at hl)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hcno rfl ⟨_,_,rfl⟩).elim
        | exact (hzno rfl ⟨_,_,rfl⟩).elim
        | exact (pushOL3NotSingle _ _ hl).elim
        | (simp at hl)
    | mEL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ePushOneOrZeroCannotLong _ _ _ (hEW rfl)).1 hr
        | exact (ePushOneOrZeroCannotLong _ _ _ (hEW rfl)).2 hr
        | (obtain ⟨w,T,hT⟩ := hEW rfl
           change S = _ at hT
           subst S
           simp at hr)
    | mFL => macro_cases hs into s <;> contradiction


private theorem restoreLongerOneAny (c : Nat) (R T : List (TokR × Nat))
    (hv : validSideR ((.O,c)::R)=true)
    (h : pushZ1R (tailOR c R)=(.Z,0)::(.O,0)::T) :
    c=1 ∧ R=T := by
  rcases c with _ | _ | c
  · rcases R with _ | ⟨⟨t,k⟩,R⟩
    · simp [tailOR,pushZ1R] at h
    cases t with
    | O => exact (adjacentR _ _ _ hv).elim
    | Z => simp [tailOR,pushZ1R] at h
    | W => simp [tailOR,pushZ1R] at h
  · exact ⟨rfl,(List.cons.inj (List.cons.inj h).2).2⟩
  · cases c with
    | zero => exact (pushOneWNeverZ _ _ _ h).elim
    | succ c =>
      change (TokR.W,0)::(.O,c)::R = _ at h
      simp at h

private theorem restoreAfterZPushOneAny (R T : List (TokR × Nat))
    (h : pushZ1R (pushOR 1 R)=(.Z,0)::(.O,0)::T) : R=T := by
  rcases R with _ | ⟨⟨t,j⟩,R⟩
  · exact (List.cons.inj (List.cons.inj h).2).2
  cases t with
  | W => exact (List.cons.inj (List.cons.inj h).2).2
  | Z => exact (List.cons.inj (List.cons.inj h).2).2
  | O =>
    cases j with
    | zero => exact (pushOneWNeverZ _ _ _ h).elim
    | succ j => simp [pushOR,pushZ1R] at h

private theorem bZWriteBeforeFZWord (c w : Nat) (T L : List (TokL × Nat))
    (hno : c=0 ∨ ¬OTop T) (h : pushOL 1 (pushZL (c+1) T)=(.O,0)::(.Z,0)::(.W,w)::L) :
    c=0 ∧ T=(.W,w)::L := by
  have he := pushOL1SingleExposes _ _ h
  cases c with
  | zero =>
    change pushZ1L T = _ at he
    rcases T with _ | ⟨⟨t,j⟩,T⟩
    · simp [pushZ1L] at he
    cases t with
    | W => exact ⟨rfl,(List.cons.inj he).2⟩
    | Z => simp [pushZ1L] at he
    | O =>
      rcases j with _ | _ | j
      · simp [pushZ1L] at he
      · obtain ⟨k,S,hS⟩ := wLeftPositive 0 T
        change pushWL 1 T = _ at he
        rw [hS] at he
        simp at he
      · simp [pushZ1L] at he
  | succ c =>
    have hn := hno.resolve_left (by omega)
    rcases T with _ | ⟨⟨t,j⟩,T⟩
    · simp [pushZL,pushZ1L] at he
    cases t with
    | O => exact (hn ⟨j,T,rfl⟩).elim
    | W => simp [pushZL,pushZ1L] at he
    | Z => simp [pushZL,pushZ1L] at he

/-- At the paired precursor of the observed zero-leading route, the
short F with O1 is impossible. The A source would have too many right
ones, and the B source would have two W heads across its two halves. -/
theorem noFOneWithLeftZeroWordRightPairZero {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mFL) (w z : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.Z,0)::(.W,w)::L) (hr : s.R=(.Z,0)::(.O,0)::(.Z,z)::R) : False := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hreach := macroAtReach hp
    have hv := (canonical _ hreach).2
    have hbad := root_not_bad_b_zero_write _ hreach canonical guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨rfl,rfl⟩ := restoreLongerOneAny _ _ _ hv hr
      exact aOneZTailNoLongRight hp canonical guarded hprefix rfl ((.W,w)::L) 0 0 _ hl rfl
    | mBR =>
      macro_cases hs into s <;> try contradiction
      have hAux (c d : Nat) (T : List (TokL × Nat)) (Rt : List (TokR × Nat))
          (hbad : ¬BadBZeroWrite ⟨.mBR,T,(.O,c)::(.W,d)::Rt⟩)
          (hL : pushOL 1 (pushZL (c+1) T)=(.O,0)::(.Z,0)::(.W,w)::L)
          (hR : pushZ1R (pushOR 1 (tailWR d Rt))=(.Z,0)::(.O,0)::(.Z,z)::R) :
          c=0 ∧ T=(.W,w)::L ∧ d=0 ∧ Rt=(.Z,z)::R := by
        have hno : c=0 ∨ ¬OTop T := by
          cases c with
          | zero => exact Or.inl rfl
          | succ c => exact Or.inr fun ht => hbad ⟨rfl,ht,_,_,rfl⟩
        obtain ⟨rfl,rfl⟩ := bZWriteBeforeFZWord c w T L hno hL
        have he := restoreAfterZPushOneAny _ _ hR
        cases d with
        | zero => exact ⟨rfl,rfl,rfl,he⟩
        | succ d => simp [tailWR] at he
      obtain ⟨hc,hLeftEq,hd,hRt⟩ := hAux _ _ _ _ hbad hl hr
      subst_vars
      obtain ⟨i,U,hi,hF,hFstep⟩ := bRightWordMustComeFromFOne hp canonical guarded hprefix rfl 0 _ rfl
      have hO := fPairTransportAlwaysO _ _ _ hFstep
      dsimp only at hO
      rw [hLeftEq] at hO
      obtain ⟨j,T,hT⟩ := hO
      simp at hT
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,L',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change T=_ at hL
      subst T
      rcases ha with rfl | rfl <;> macro_cases hs into s <;> contradiction

#print axioms noFOneWithLeftZeroWordRightPairZero

private theorem restoreRightOneBeforeWord (c d : Nat) (R Rt : List (TokR × Nat))
    (h : pushZ1R (tailOR c R)=(.Z,0)::(.W,d)::Rt) : c=0 ∧ R=(.W,d)::Rt := by
  rcases c with _ | _ | c
  · rcases R with _ | ⟨⟨t,k⟩,R⟩
    · simp [tailOR,pushZ1R] at h
    cases t with
    | O =>
      rcases k with _ | _ | k
      · simp [tailOR,pushZ1R] at h
      · exact (pushOneWNeverZ _ _ _ h).elim
      · simp [tailOR,pushZ1R] at h
    | Z => simp [tailOR,pushZ1R] at h
    | W => exact ⟨rfl,(List.cons.inj h).2⟩
  · simp [tailOR,pushZ1R] at h
  · cases c with
    | zero => exact (pushOneWNeverZ _ _ _ h).elim
    | succ c =>
      change (TokR.W,0)::(.O,c)::R = _ at h
      simp at h

private theorem fThreeRightZeroWordNeedsA {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mFL) (L : List (TokL × Nat)) (b : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,2)::L) (hr : s.R=(.Z,0)::(.W,b)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mAR,(.O,2)::L,(.O,0)::(.W,b)::R⟩ := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨rfl,rfl⟩ := restoreRightOneBeforeWord _ b _ R hr
      change T=_ at hl
      subst T
      exact ⟨k,rfl,hp⟩
    | mBR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨T,he⟩ := pushOneAfterZeroL _ _
      dsimp only at hl
      rw [he] at hl
      simp at hl
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,T',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change T=_ at hL
      subst T
      rcases ha with rfl | rfl <;> macro_cases hs into s <;> contradiction

private theorem cWordToThreeZ (n : Nat) (L Lt : List (TokL × Nat))
    (h : pushOL 3 (tailWL n L) = (.O,2)::(.Z,0)::Lt) :
    (.W,n)::L = (.W,0)::(.Z,0)::Lt := by
  have he := pushOL3ThreeExposes _ _ h
  cases n with
  | zero =>
    change L=_ at he
    rw [he]
  | succ n => simp [tailWL] at he

private theorem aThreeZWordFromC (s t : Config) (Lt : List (TokL × Nat))
    (hc : s.mode = .mCL → ¬ ZeroLeft s.L ∧ ¬ ThreeOrMore s.L)
    (hv : validSideL s.L = true)
    (hs : stepMacro s = some t) (hm : t.mode = .mAR)
    (hl : t.L = (.O,2)::(.Z,0)::Lt) :
    s.mode = .mCL ∧ s.L = (.W,0)::(.Z,0)::Lt ∧ s.R=t.R := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    obtain ⟨S,he⟩ := aToAOne L R t hm hs
    rw [he] at hl
    simp at hl
  | mBR =>
    obtain ⟨S,he⟩ := bToAOne L R t hm hs
    rw [he] at hl
    simp at hl
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact ((hc rfl).1 ⟨_,_,rfl⟩).elim
      | exact ((hc rfl).2 ⟨_,_,rfl⟩).elim
      | exact ⟨rfl,cWordToThreeZ _ _ Lt hl,rfl⟩
      | (simp at hl)
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (eTailZCannotThree _ _ _ hv hl).elim
      | exact (eTailZCannotThree _ _ _ (validAfterOZ _ _ _ hv) hl).elim
      | exact (pushOneAfterZNotThree _ _ hl).elim
  | mFL => macro_cases hs into t <;> contradiction

private theorem cWOneZWithWordRightFromBareE (s t : Config) (L : List (TokL × Nat))
    (b : Nat) (R : List (TokR × Nat))
    (hf : s.mode = .mCL → ¬ ThreeOrMore s.L)
    (hb : s.mode = .mBR → WordLeft s.L → StartsO s.R)
    (he : s.mode=.mEL → WTop s.R)
    (hs : stepMacro s = some t) (hm : t.mode = .mCL)
    (hl : t.L = (.W,0)::(.Z,0)::L) (hr : t.R=(.O,0)::(.W,b)::R) :
    s=⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::L,(.W,b)::R⟩ := by
  rcases s with ⟨m,T,S⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    exact (oNotWord _ (oPushPositive 0 _) ⟨0,_,hl⟩).elim
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (change pushOL 2 (pushZL (_+1) _) = _ at hl
         obtain ⟨Lt',he⟩ := twoAfterZero _ _
         rw [he] at hl
         simp at hl)
      | (obtain ⟨k,Rt,he⟩ := hb rfl ⟨0,_,hl⟩
         cases he)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals exact (hf rfl ⟨0,_,rfl⟩).elim
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (simp at hl; done)
      | (dsimp only at hl
         rw [hl]
         have hS := pushRightOneInv _ _ hr
         rw [hS])
      | (obtain ⟨w,T',hW⟩ := he rfl
         change S = _ at hW
         subst S
         simp [pushOR,pushZ1R] at hr)
  | mFL => macro_cases hs into t <;> contradiction

#print axioms fThreeRightZeroWordNeedsA
#print axioms cWOneZWithWordRightFromBareE

/-- The observed A/F/B/B/C route with a positive older W count has an
earlier bare E boundary five macros before its preparatory A. This is
the parity obligation's exact left payload, not a proof of parity. -/
theorem zeroLeadingThroughBHasEarlierBareE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hm : s.mode=.mAR) (w b : Nat) (Q : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.Z,0)::(.O,0)::(.W,w)::Q) (hr : s.R=(.O,0)::(.Z,0)::(.W,b)::R) :
    ∃ i, i+5=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::Q,(.W,b)::R⟩ := by
  obtain ⟨i,hi,hB⟩ := aOneXAtOneRightNeedsBPair h canonical guarded ho hpair hm _ _ hl hr
  have hoi : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
  obtain ⟨j,hj,hF | hF⟩ := bOneWordPairNeedsFOrigins hB canonical guarded hoi rfl w Q _ rfl rfl
  · have hoj : NoAShortObstructionBefore j := fun k hk u hu => ho k (by omega) u hu
    exact (noFOneWithLeftZeroWordRightPairZero hF canonical guarded hoj rfl w 0 Q _ rfl rfl).elim
  · have hoj : NoAShortObstructionBefore j := fun k hk u hu => ho k (by omega) u hu
    obtain ⟨k,hk,hA⟩ := fThreeRightZeroWordNeedsA hF canonical guarded hoj rfl _ b R rfl rfl
    cases hA with
    | @next l c _ hc hs =>
      have hreach := macroAtReach hc
      obtain ⟨hm,hL,hR⟩ := aThreeZWordFromC c _ ((.W,w)::Q)
        (fun hm => ⟨cNoZeroLeftFromRoot c hreach canonical guarded hm,
          cNoLongLeftFromRoot c hreach canonical guarded hm⟩)
        (canonical _ hreach).1 hs rfl rfl
      cases hc with
      | root => cases hm
      | @next t e _ he hstep =>
        have hre := macroAtReach he
        have hE := cWOneZWithWordRightFromBareE e c ((.W,w)::Q) b R
          (cNoLongLeftFromRoot e hre canonical guarded) (bWordLeftFromRoot e hre)
          (eRightFromRoot e hre guarded) hstep hm hL hR
        rw [hE] at he
        exact ⟨t,by omega,he⟩

#print axioms zeroLeadingThroughBHasEarlierBareE

def ZeroThroughBOddPayload (Q L : List (TokL × Nat)) : Prop :=
  ∃ w, w%2=0 ∧ L=(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::Q

/-- On the pair-free short prefix the A/F/B/B/C route with the unsafe
parity is itself preceded by a C sweep exposing a double-Z/W payload.
This reduces the observed even-versus-odd discrepancy to one earlier
stack-language question; it does not assert avoidance of that language. -/
theorem zeroLeadingThroughBOddNeedsEarlierCSweep {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hm : s.mode=.mAR) (t b : Nat) (Q : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=1)
    (hl : s.L=(.O,0)::(.Z,0)::(.O,0)::tailWL t Q) (hr : s.R=(.O,0)::(.Z,0)::(.W,b)::R) :
    ∃ i u, i<n ∧ MacroAt i u ∧ CSweepTo (ZeroThroughBOddPayload Q) u := by
  cases t with
  | zero => omega
  | succ w =>
    have hw : w%2=0 := by omega
    obtain ⟨i,hi,hE⟩ := zeroLeadingThroughBHasEarlierBareE h canonical guarded ho hpair hm w b Q R hl hr
    obtain ⟨j,hj,u,hu,hC⟩ := eEndpointEarlierCSweep hE rfl
      (EPeelsTo.now (show ZeroThroughBOddPayload Q _ from ⟨w,hw,rfl⟩)) canonical guarded
    exact ⟨j,u,by omega,hu,hC⟩

#print axioms zeroLeadingThroughBOddNeedsEarlierCSweep

inductive ZeroLeadingReducedFrontier (Q : List (TokL × Nat)) : Config → Prop
  | selfSweep (t h b : Nat) (R : List (TokR × Nat)) : t%2=0 → h%2=1 →
      ZeroLeadingReducedFrontier Q ⟨.mAR,(.O,0)::tailWL t Q,(.W,h)::(.Z,0)::(.W,b)::R⟩
  | directC (t b v : Nat) (R : List (TokR × Nat)) : (t+b+1)%2=1 →
      ZeroLeadingReducedFrontier Q ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::tailWL t Q,(.O,0)::(.Z,1)::(.W,b)::(.O,v)::R⟩
  | throughSweep (s : Config) : CSweepTo (ZeroThroughBOddPayload Q) s → ZeroLeadingReducedFrontier Q s

theorem cZeroBeforePreparatoryNeedsReducedFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L)) (hC : CZBeforePreparatory s) :
    ∃ i t, i<n ∧ MacroAt i t ∧ ∃ w L, (w>0 ∨ ¬OddOTop L) ∧
      ZeroLeadingReducedFrontier ((.Z,1)::(.W,w)::L) t := by
  obtain ⟨i,t,hi,ht,w,L,hqual,hA⟩ := cZeroBeforePreparatoryNeedsARoute h canonical guarded ho hC
  cases hA with
  | selfSweep t h b R ht' hh =>
    exact ⟨i,_,hi,ht,w,L,hqual,.selfSweep t h b R ht' hh⟩
  | directC t b v R h =>
    exact ⟨i,_,hi,ht,w,L,hqual,.directC t b v R h⟩
  | throughB t b R ht' =>
    have hoi : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hpi : MacroPrefixAvoids i (fun u => HasPairObstruction u.L) := fun j hj u hu => hpair j (by omega) u hu
    obtain ⟨j,u,hj,hu,hC⟩ := zeroLeadingThroughBOddNeedsEarlierCSweep ht canonical guarded hoi hpi
      rfl t b _ R ht' rfl rfl
    exact ⟨j,u,by omega,hu,w,L,hqual,.throughSweep u hC⟩

#print axioms cZeroBeforePreparatoryNeedsReducedFrontier

def RefinedWordSupportFrontier (t : Config) : Prop :=
  CBuildsBothOddSweep t ∨ CSweepTo EEvenWordGrowth t ∨ CSweepTo EThreeOddPayload t ∨
    ∃ w L, (w>0 ∨ ¬OddOTop L) ∧ ZeroLeadingReducedFrontier ((.Z,1)::(.W,w)::L) t

theorem prefixRefinedFrontierAvoidance {n : Nat}
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hfront : MacroPrefixAvoids n RefinedWordSupportFrontier) :
    MacroPrefixAvoids n CWordSupportFrontier := by
  intro i hi u hu hc
  rcases hc with h1 | h2 | h3 | h4
  · exact hfront i hi u hu (Or.inl h1)
  · have hoi : NoAShortObstructionBefore i := fun j hj v hv => ho j (by omega) v hv
    have hpi : MacroPrefixAvoids i (fun v => HasPairObstruction v.L) := fun j hj v hv => hpair j (by omega) v hv
    obtain ⟨j,t,hj,ht,hT⟩ := cZeroBeforePreparatoryNeedsReducedFrontier hu canonical guarded hoi hpi h2
    exact hfront j (by omega) t ht (Or.inr (Or.inr (Or.inr hT)))
  · exact hfront i hi u hu (Or.inr (Or.inl h3))
  · exact hfront i hi u hu (Or.inr (Or.inr (Or.inl h4)))

theorem oddEWordBirthNeedsRefinedFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (he : EWordBirth s) :
    ∃ i u, i<n ∧ MacroAt i u ∧ RefinedWordSupportFrontier u := by
  apply Classical.byContradiction
  intro hn
  have hf : MacroPrefixAvoids n RefinedWordSupportFrontier := fun i hi u hu h => hn ⟨i,u,hi,hu,h⟩
  have hc := prefixRefinedFrontierAvoidance canonical guarded ho hpair hf
  obtain ⟨i,u,hi,hu,hC⟩ := oddEWordBirthNeedsEarlierCFrontier h canonical guarded ho hpair hwide he
  exact hc i hi u hu hC

#print axioms oddEWordBirthNeedsRefinedFrontier

/-- A nonempty long tail together with a W-headed right cannot be left by
A's self-sweep (adjacent W records), C, or F. -/
theorem aWordRightWithLeftTailComesFromBE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mAR) (L : List (TokL × Nat)) (a b : TokL × Nat)
    (hl : s.L=(.O,0)::a::b::L)
    (d : Nat) (R : List (TokR × Nat)) (hr : s.R=(.W,d)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ (p.mode=.mBR ∨ p.mode=.mEL) ∧ stepMacro p=some s := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hreach := macroAtReach hp
    have hv := (canonical _ hreach).2
    have hcno := cNoLongLeftFromRoot p hreach canonical guarded
    have hzno := cNoZeroLeftFromRoot p hreach canonical guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      dsimp only at hr
      rw [hr] at hv
      exact (adjacentWordR _ _ _ hv).elim
    | mBR => exact ⟨k,_,rfl,hp,Or.inl rfl,hs⟩
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hcno rfl ⟨_,_,rfl⟩).elim
        | exact (hzno rfl ⟨_,_,rfl⟩).elim
        | exact (pushOL3NotSingle _ _ hl).elim
        | (simp at hl)
    | mEL => exact ⟨k,_,rfl,hp,Or.inr rfl,hs⟩
    | mFL => macro_cases hs into s <;> contradiction

inductive WordSelfRouteInput (t h b w : Nat) (Q : List (TokL × Nat)) (R : List (TokR × Nat)) : Config → Prop
  | bInsertZero : t=0 →
      WordSelfRouteInput t h b w Q R ⟨.mBR,(.W,w)::Q,(.O,1)::(.Z,0)::(.W,h)::(.Z,0)::(.W,b)::R⟩
  | bAddWord (p : Nat) : t=p+1 →
      WordSelfRouteInput t h b w Q R ⟨.mBR,(.O,1)::tailWL p ((.Z,1)::(.W,w)::Q),(.O,0)::(.Z,0)::(.W,h)::(.Z,0)::(.W,b)::R⟩
  | eInsertZero : t=0 →
      WordSelfRouteInput t h b w Q R ⟨.mEL,(.O,1)::(.Z,0)::(.W,w)::Q,(.W,h)::(.Z,0)::(.W,b)::R⟩
  | eAddWord (p : Nat) : t=p+1 →
      WordSelfRouteInput t h b w Q R ⟨.mEL,(.O,3)::tailWL p ((.Z,1)::(.W,w)::Q),(.W,h)::(.Z,0)::(.W,b)::R⟩

private theorem bWriteSelfRouteInverse (d t w : Nat) (L Q : List (TokL × Nat))
    (hO : d=0 ∨ ¬OTop L)
    (hZ : d=0 → ¬ZeroLeft L)
    (hl : pushOL 1 (pushZL (d+1) L)=(.O,0)::tailWL t ((.Z,1)::(.W,w)::Q)) :
    (t=0 ∧ d=1 ∧ L=(.W,w)::Q) ∨ ∃ p, t=p+1 ∧ d=0 ∧ L=(.O,1)::tailWL p ((.Z,1)::(.W,w)::Q) := by
  have he := pushOL1SingleExposes _ _ hl
  cases t with
  | zero =>
    change pushZL (d+1) L=(.Z,1)::(.W,w)::Q at he
    rcases zeroTwoWordSource d w L Q hO he with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact (hZ rfl ⟨0,_,h⟩).elim
    · exact Or.inl ⟨rfl,rfl,h⟩
  | succ p =>
    change pushZL (d+1) L=(.W,p)::(.Z,1)::(.W,w)::Q at he
    obtain ⟨rfl,h⟩ := writeWordOverZTwoInverse d p L ((.W,w)::Q) he
    exact Or.inr ⟨p,rfl,rfl,h⟩

private theorem eWriteSelfRouteInverse (d t w : Nat) (L Q : List (TokL × Nat))
    (hv : validSideL ((.O,d+1)::L)=true)
    (hl : pushOL 1 (pushZ1L (tailOL d L))=(.O,0)::tailWL t ((.Z,1)::(.W,w)::Q)) :
    (t=0 ∧ d=0 ∧ L=(.Z,0)::(.W,w)::Q) ∨
      ∃ p, t=p+1 ∧ d=2 ∧ L=tailWL p ((.Z,1)::(.W,w)::Q) := by
  have he := pushOL1SingleExposes _ _ hl
  cases t with
  | zero =>
    change pushZ1L (tailOL d L)=(.Z,1)::(.W,w)::Q at he
    cases d with
    | zero =>
      obtain hh | hh := zeroTwoWordSource 0 w L Q (Or.inl rfl) he
      · exact Or.inl ⟨rfl,rfl,hh.2⟩
      · omega
    | succ d =>
      change pushZ1L ((.O,d)::L)=_ at he
      rcases d with _ | _ | d
      · simp [pushZ1L] at he
      · obtain ⟨k,T,hT⟩ := wLeftPositive 0 L
        change pushWL 1 L=_ at he
        rw [hT] at he
        simp at he
      · simp [pushZ1L] at he
  | succ p =>
    change pushZ1L (tailOL d L)=(.W,p)::(.Z,1)::(.W,w)::Q at he
    obtain ⟨_,hd⟩ := writeWordOverZTwoInverse 0 p (tailOL d L) ((.W,w)::Q) he
    obtain ⟨rfl,rfl⟩ := tailOToTwoWord d L _ hv hd
    exact Or.inr ⟨p,rfl,rfl,rfl⟩

theorem aSelfSweepRouteNeedsWordInput {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mAR) (t hW b w : Nat) (Q : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::tailWL t ((.Z,1)::(.W,w)::Q))
    (hr : s.R=(.W,hW)::(.Z,0)::(.W,b)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ WordSelfRouteInput t hW b w Q R p := by
  obtain ⟨a,c,T,hT⟩ := zeroWordHasTwoEntries t w Q
  have hL : s.L=(.O,0)::a::c::T := hl.trans (congrArg (fun T => (.O,0)::T) hT)
  obtain ⟨i,p,hi,hp,hmode,hs⟩ := aWordRightWithLeftTailComesFromBE h canonical guarded hm T a c hL hW _ hr
  have hreach := macroAtReach hp
  have hbad := root_not_bad_b_zero_write _ hreach canonical guarded
  have hz := bZeroLeftFromRoot _ hreach guarded
  have he := eRightFromRoot _ hreach guarded
  have hv := (canonical _ hreach).1
  rcases p with ⟨m,L,S⟩
  rcases hmode with hmP | hmP
  · change m=.mBR at hmP
    subst m
    macro_cases hs into s <;> try contradiction
    all_goals first
      | (simp at hr; done)
      | (rw [hT] at hl
         simp at hl
         done)
      | (dsimp only at hr
         rw [hr] at hp hbad hz
         have hAux (d : Nat)
             (hb : ¬BadBZeroWrite ⟨.mBR,L,(.O,d)::(.Z,0)::(.W,hW)::(.Z,0)::(.W,b)::R⟩)
             (hz : (.mBR : ListCounterMode)=.mBR → ZeroLeft L →
                ∃ n Rt, (.O,d)::(.Z,0)::(.W,hW)::(.Z,0)::(.W,b)::R = (.O,n+1)::Rt)
             (hl : pushOL 1 (pushZL (d+1) L) = (.O,0)::tailWL t ((.Z,1)::(.W,w)::Q)) :
             (t=0 ∧ d=1 ∧ L=(.W,w)::Q) ∨ ∃ p, t=p+1 ∧ d=0 ∧ L=(.O,1)::tailWL p ((.Z,1)::(.W,w)::Q) := by
           have hO : d=0 ∨ ¬OTop L := by
             cases d with
             | zero => exact Or.inl rfl
             | succ d => exact Or.inr fun ho => hb ⟨rfl,ho,_,_,rfl⟩
           have hZ : d=0 → ¬ZeroLeft L := by
             rintro rfl h
             obtain ⟨n,S,hS⟩ := hz rfl h
             simp at hS
           exact bWriteSelfRouteInverse d t w L Q hO hZ hl
         rcases hAux _ hbad hz hl with ⟨ht,rfl,rfl⟩ | ⟨p,ht,rfl,rfl⟩
         · exact ⟨i,_,hi,hp,.bInsertZero ht⟩
         · exact ⟨i,_,hi,hp,.bAddWord p ht⟩)
  · change m=.mEL at hmP
    subst m
    macro_cases hs into s <;> try contradiction
    all_goals first
      | exact (pushOneNeverRightZero _ _ _ hr).elim
      | (obtain ⟨j,U,hU⟩ := startsO_pushOne _
         dsimp only at hr
         rw [hr] at hU
         cases hU)
      | (dsimp only at hr
         rw [hr] at hp
         rcases eWriteSelfRouteInverse _ t w _ Q hv hl with ⟨ht,rfl,rfl⟩ | ⟨p,ht,rfl,rfl⟩
         · exact ⟨i,_,hi,hp,.eInsertZero ht⟩
         · exact ⟨i,_,hi,hp,.eAddWord p ht⟩)

#print axioms aSelfSweepRouteNeedsWordInput

/-- W1 Z1 W_t Z2 W_b, retaining whether the middle count t is odd. -/
def DoubleWordTail (L : List (TokL × Nat)) : Prop :=
  match L with
  | (.W,0)::(.Z,0)::(.W,t)::(.Z,1)::(.W,_)::_ => t % 2 = 0
  | _ => False

def OddDoubleTop (L : List (TokL × Nat)) : Prop :=
  match L with
  | (.Z,_)::T => DoubleWordTail T
  | _ => False

def HasOddDouble : List (TokL × Nat) → Prop
  | [] => False
  | x::T => OddDoubleTop (x::T) ∨ HasOddDouble T

private theorem doubleTail (x : TokL × Nat) (L : List (TokL × Nat)) :
    HasOddDouble L → HasOddDouble (x::L) := Or.inr

@[simp] private theorem doubleO (d : Nat) (L : List (TokL × Nat)) :
    HasOddDouble ((.O,d)::L) ↔ HasOddDouble L := by
  change (False ∨ _) ↔ _
  simp

@[simp] private theorem doubleW (d : Nat) (L : List (TokL × Nat)) :
    HasOddDouble ((.W,d)::L) ↔ HasOddDouble L := by
  change (False ∨ _) ↔ _
  simp

private theorem doubleZ (d : Nat) (L : List (TokL × Nat)) :
    HasOddDouble ((.Z,d)::L) ↔ DoubleWordTail L ∨ HasOddDouble L := Iff.rfl

private theorem doublePushO (d : Nat) (L : List (TokL × Nat)) :
    HasOddDouble (pushOL d L) ↔ HasOddDouble L := by
  cases d
  · exact Iff.rfl
  · cases L with
    | nil => simp [pushOL,HasOddDouble]
    | cons h L =>
      obtain ⟨t,k⟩ := h
      cases t <;> simp [pushOL]

private theorem doublePushW (d : Nat) (L : List (TokL × Nat)) :
    HasOddDouble (pushWL d L) → HasOddDouble L := by
  cases d
  · exact id
  · cases L with
    | nil => simp [pushWL,HasOddDouble]
    | cons h L =>
      obtain ⟨t,k⟩ := h
      cases t <;> simp [pushWL]

private theorem doubleTailW (d k : Nat) (L : List (TokL × Nat)) :
    HasOddDouble (tailWL k L) → HasOddDouble ((.W,d)::L) := by
  cases k <;> simp [tailWL]

private theorem doubleShrink (d k : Nat) (L : List (TokL × Nat))
    (h : HasOddDouble (tailZL d L)) : HasOddDouble ((.Z,k)::L) := by
  cases d
  · exact Or.inr h
  · exact (doubleZ k L).mpr ((doubleZ _ L).mp h)

private theorem doubleSingleZero (L : List (TokL × Nat))
    (h : HasOddDouble (pushZ1L L)) : HasOddDouble L ∨ DoubleWordTail L := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · exact h.elim
  cases t with
  | W =>
    exact h.elim Or.inr (fun hh => Or.inl hh)
  | Z =>
    exact Or.inl ((doubleZ k L).mpr ((doubleZ (k+1) L).mp h))
  | O =>
    left
    rcases k with _ | _ | k
    · exact (doubleO 0 L).mpr (h.elim (by simp [OddDoubleTop,DoubleWordTail]) (doubleO 0 L).mp)
    · exact (doubleO 1 L).mpr (doublePushW 1 L h)
    · exact (doubleO (k+2) L).mpr ((doubleO k L).mp ((doubleW 0 _).mp h))

private theorem doubleManyZeros (d : Nat) (L : List (TokL × Nat))
    (hn : ¬ OTop L) (h : HasOddDouble (pushZL (d+2) L)) :
    HasOddDouble L ∨ DoubleWordTail L := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · exact h.elim
  cases t with
  | W => exact ((doubleZ _ _).mp h).elim Or.inr Or.inl
  | Z => exact Or.inl ((doubleZ _ _).mpr ((doubleZ _ _).mp h))
  | O => exact (hn ⟨_,_,rfl⟩).elim

private theorem doubleAWrite (L : List (TokL × Nat)) (ha : OTop L)
    (h : HasOddDouble (pushZ1L (pushOL 1 L))) : HasOddDouble L := by
  rcases doubleSingleZero _ h with hi|hi
  · exact (doublePushO 1 L).mp hi
  · obtain ⟨k,S,rfl⟩ := ha
    simp [pushOL,DoubleWordTail] at hi

inductive OddDoubleBirth : Config → Prop
  | bInsert (d L R) : DoubleWordTail L → OddDoubleBirth ⟨.mBR,L,(.O,d)::R⟩
  | eInsert (L R) : DoubleWordTail L → OddDoubleBirth ⟨.mEL,(.O,1)::L,R⟩

private theorem doubleBWrite (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hb : ¬ BadBZeroWrite ⟨.mBR,L,(.O,d)::R⟩)
    (h : HasOddDouble (pushZL (d+1) L)) :
    HasOddDouble L ∨ OddDoubleBirth ⟨.mBR,L,(.O,d)::R⟩ := by
  cases d with
  | zero => exact (doubleSingleZero L h).imp id (.bInsert 0 L R)
  | succ d =>  exact (doubleManyZeros d L (fun ho => hb ⟨rfl,ho,_,_,rfl⟩) h).imp id (.bInsert (d+1) L R)

private theorem doubleEWrite (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : HasOddDouble (pushZ1L (tailOL d L))) :
    HasOddDouble ((.O,d+1)::L) ∨ OddDoubleBirth ⟨.mEL,(.O,d+1)::L,R⟩ := by
  rcases doubleSingleZero _ h with hi|hi <;> cases d <;> simp [tailOL,DoubleWordTail] at hi
  · exact Or.inl ((doubleO _ _).mpr hi)
  · exact Or.inl ((doubleO _ _).mpr hi)
  · exact Or.inr (.eInsert L R hi)

theorem oneStepOddDoubleBirth (s t : Config)
    (ha : s.mode = .mAR → OTop s.L)
    (hc : s.mode = .mCL → ¬ ZeroLeft s.L ∧ ¬ ThreeOrMore s.L)
    (hb : ¬ BadBZeroWrite s)
    (hs : stepMacro s = some t) (ht : HasOddDouble t.L) :
    HasOddDouble s.L ∨ OddDoubleBirth s := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact ht
      | exact (doublePushO 1 _).mp ht
      | exact doubleAWrite _ (ha rfl) (doublePushW _ _ ht)
      | exact doubleAWrite _ (ha rfl) (doublePushW _ _ ((doublePushO 1 _).mp ht))
  | mBR =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl ht
      | exact doubleBWrite _ _ _ hb ((doublePushO 1 _).mp ht)
      | exact doubleBWrite _ _ _ hb ((doublePushO 2 _).mp ht)
      | (simp [HasOddDouble,OddDoubleTop] at ht; done)
  | mCL =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact ((hc rfl).1 ⟨_,_,rfl⟩).elim
      | exact ((hc rfl).2 ⟨_,_,rfl⟩).elim
      | exact doubleTail _ _ ht
      | exact doubleTailW _ _ _ ((doublePushO 3 _).mp ht)
      | (simp [HasOddDouble,OddDoubleTop] at ht; done)
  | mEL =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl ht
      | exact Or.inl (doubleTail _ _ ht)
      | exact Or.inl (doubleTail _ _ (doubleTail _ _ ht))
      | exact Or.inl (doubleShrink _ _ _ ((doublePushO 1 _).mp ht))
      | exact Or.inl (doubleTail _ _ (doubleShrink _ _ _ ((doublePushO 1 _).mp ht)))
      | exact doubleEWrite _ _ _ ((doublePushO 1 _).mp ht)
      | (simp [HasOddDouble,OddDoubleTop] at ht; done)
  | mFL =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl (doubleTail _ _ ht)
      | exact Or.inl (doubleTail _ _ (doubleShrink _ _ _ ((doublePushO 1 _).mp ht)))
      | exact Or.inl (doubleTail _ _ (doubleTailW _ _ _ ((doublePushO 3 _).mp ht)))
      | (simp [HasOddDouble,OddDoubleTop] at ht; done)

#print axioms oneStepOddDoubleBirth

theorem oddDoubleNeedsEarlierBirth {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hf : HasOddDouble s.L) :
    ∃ i < n, ∃ t, MacroAt i t ∧ OddDoubleBirth t := by
  induction h with
  | root => exact ((doubleO _ _).mp hf).elim
  | @next k u v hu hs ih =>
    have hr := macroAtReach hu
    rcases oneStepOddDoubleBirth u v (aLeftFromRoot _ hr)
      (fun hm => ⟨cNoZeroLeftFromRoot _ hr canonical guarded hm,cNoLongLeftFromRoot _ hr canonical guarded hm⟩)
      (root_not_bad_b_zero_write _ hr canonical guarded) hs hf with h | h
    · obtain ⟨i,hi,t,ht,hb⟩ := ih h
      exact ⟨i,by omega,t,ht,hb⟩
    · exact ⟨k,by omega,u,hu,h⟩

#print axioms oddDoubleNeedsEarlierBirth

theorem zeroLeadingThroughBOddNeedsDoubleBirth {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hm : s.mode=.mAR) (t b w : Nat) (Q : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=1)
    (hl : s.L=(.O,0)::(.Z,0)::(.O,0)::tailWL t ((.Z,1)::(.W,w)::Q))
    (hr : s.R=(.O,0)::(.Z,0)::(.W,b)::R) :
    ∃ i u, i+5<n ∧ MacroAt i u ∧ OddDoubleBirth u := by
  cases t with
  | zero => omega
  | succ v =>
    have hv : v % 2 = 0 := by omega
    obtain ⟨j,hj,hE⟩ := zeroLeadingThroughBHasEarlierBareE h canonical guarded ho hpair hm v b _ R hl hr
    obtain ⟨i,hi,u,hu,hbirth⟩ := oddDoubleNeedsEarlierBirth hE canonical guarded (Or.inl hv)
    exact ⟨i,u,by omega,hu,hbirth⟩

#print axioms zeroLeadingThroughBOddNeedsDoubleBirth

/-- The suffix whose appearance under a single W is needed by either
B/E writer of the longer zero-leading route. -/
def ShortOddZeroWord (L : List (TokL × Nat)) : Prop :=
  match L with
  | (.Z,0)::(.W,t)::(.Z,1)::(.W,_)::_ => t % 2 = 0
  | _ => False

def HasNakedDouble : List (TokL × Nat) → Prop
  | [] => False
  | (.W,0)::T => ShortOddZeroWord T ∨ HasNakedDouble T
  | _::T => HasNakedDouble T

private theorem notNakedSingleWord (k : Nat) : ¬ HasNakedDouble [(.W,k)] := by
  cases k <;> simp [HasNakedDouble, ShortOddZeroWord]

private theorem ndInTail (x : TokL × Nat) (L : List (TokL × Nat)) :
    HasNakedDouble L → HasNakedDouble (x::L) := by
  rcases x with ⟨t,k⟩
  cases t <;> cases k <;> simp [HasNakedDouble]
  exact Or.inr

private theorem ndPushO (d : Nat) (L : List (TokL × Nat)) :
    HasNakedDouble (pushOL d L) ↔ HasNakedDouble L := by
  cases d
  · exact Iff.rfl
  · cases L with
    | nil => simp [pushOL,HasNakedDouble]
    | cons h L =>
      obtain ⟨t,k⟩ := h
      cases t <;> simp [pushOL,HasNakedDouble]

private theorem ndPushW (d : Nat) (L : List (TokL × Nat))
    (h : HasNakedDouble (pushWL d L)) :
    HasNakedDouble L ∨ d=1 ∧ ShortOddZeroWord L := by
  cases d with
  | zero => exact Or.inl h
  | succ d =>
    rcases L with _ | ⟨⟨t,k⟩,L⟩
    · cases d <;> simp [pushWL,HasNakedDouble,ShortOddZeroWord] at h
    cases t with
    | W =>
      exact Or.inl (ndInTail _ _ h)
    | O =>
      cases d with
      | zero => exact h.elim (fun h => Or.inr ⟨rfl,h⟩) Or.inl
      | succ _ => exact Or.inl h
    | Z =>
      cases d with
      | zero => exact h.elim (fun h => Or.inr ⟨rfl,h⟩) Or.inl
      | succ _ => exact Or.inl h

private theorem ndTailW (d k : Nat) (L : List (TokL × Nat))
    (h : HasNakedDouble (tailWL k L)) :
    HasNakedDouble ((.W,d)::L) ∨ k=1 ∧ ShortOddZeroWord L := by
  rcases k with _ | _ | k
  · exact Or.inl (ndInTail _ _ h)
  · exact h.elim (fun h => Or.inr ⟨rfl,h⟩) (fun h => Or.inl (ndInTail _ _ h))
  · exact Or.inl (ndInTail _ _ h)

private theorem ndTailZ (d k : Nat) (L : List (TokL × Nat)) :
    HasNakedDouble (tailZL k L) → HasNakedDouble ((.Z,d)::L) := by
  cases k <;> exact id

private theorem ndPushZ1 (L : List (TokL × Nat))
    (h : HasNakedDouble (pushZ1L L)) :
    HasNakedDouble L ∨ ∃ T, L=(.O,1)::T ∧ ShortOddZeroWord T := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · exact h.elim
  cases t with
  | W => exact Or.inl h
  | Z => exact Or.inl h
  | O =>
    rcases k with _ | _ | k
    · exact Or.inl h
    · rcases ndPushW 1 L h with h | ⟨_,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨L,rfl,h⟩
    · change ShortOddZeroWord ((.O,k)::L) ∨ HasNakedDouble L at h
      exact h.elim (fun hh => hh.elim) Or.inl

private theorem ndManyZeros (d : Nat) (L : List (TokL × Nat))
    (hn : ¬ OTop L) (h : HasNakedDouble (pushZL (d+2) L)) :
    HasNakedDouble L := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · exact h.elim
  cases t with
  | W => exact h
  | Z => exact h
  | O => exact (hn ⟨_,_,rfl⟩).elim

private theorem ndPushWAfterW (k d : Nat) (L : List (TokL × Nat))
    (h : HasNakedDouble (pushWL (k+1) ((.W,d)::L))) :
    HasNakedDouble L := by
  exact h

private theorem ndPushAfterPushOne (k : Nat) (L : List (TokL × Nat))
    (h : HasNakedDouble (pushWL (k+1) (pushWL 1 L))) :
    HasNakedDouble L := by
  rcases L with _ | ⟨⟨t,d⟩,L⟩
  · exact h
  cases t with
  | W => exact ndInTail _ _ (ndPushWAfterW _ _ _ h)
  | Z => exact ndPushWAfterW _ _ _ h
  | O => exact ndPushWAfterW _ _ _ h

private theorem ndAWithExtraWord (k : Nat) (L : List (TokL × Nat)) (ha : OTop L)
    (h : HasNakedDouble (pushWL (k+1) (pushZ1L (pushOL 1 L)))) :
    HasNakedDouble L := by
  obtain ⟨d,T,rfl⟩ := ha
  cases d with
  | zero => exact ndPushAfterPushOne k T h
  | succ d => exact ndPushWAfterW k 0 ((.O,d)::T) h

inductive NakedDoubleBirth : Config → Prop
  | aFold (L R) : ShortOddZeroWord L →
      NakedDoubleBirth ⟨.mAR,(.O,0)::L,(.W,0)::R⟩
  | bFold (L R) : ShortOddZeroWord L →
      NakedDoubleBirth ⟨.mBR,(.O,1)::L,(.O,0)::R⟩
  | cShrink (L R) : ShortOddZeroWord L →
      NakedDoubleBirth ⟨.mCL,(.W,1)::L,R⟩
  | eFold (L R) : ShortOddZeroWord L →
      NakedDoubleBirth ⟨.mEL,(.O,3)::L,R⟩
  | fShrink (d L R) : ShortOddZeroWord L →
      NakedDoubleBirth ⟨.mFL,(.O,d)::(.W,1)::L,R⟩

private theorem ndAOddWrite (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hd : d%2=0) (ha : OTop L)
    (h : HasNakedDouble (pushWL (2*(d/2)) (pushZ1L (pushOL 1 L)))) :
    HasNakedDouble L ∨ NakedDoubleBirth ⟨.mAR,L,(.W,d)::R⟩ := by
  by_cases hz : d=0
  · subst d
    obtain ⟨a,T,rfl⟩ := ha
    rcases ndPushZ1 _ h with hi | ⟨S,hs,hq⟩
    · exact Or.inl ((ndPushO 1 _).mp hi)
    · simp [pushOL] at hs
      obtain ⟨rfl,rfl⟩ := hs
      exact Or.inr (.aFold _ _ hq)
  · have hh : 2*(d/2)=2*(d/2)-1+1 := by omega
    rw [hh] at h
    exact Or.inl (ndAWithExtraWord _ _ ha h)

private theorem ndBWrite (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hb : ¬ BadBZeroWrite ⟨.mBR,L,(.O,d)::R⟩)
    (h : HasNakedDouble (pushZL (d+1) L)) :
    HasNakedDouble L ∨ NakedDoubleBirth ⟨.mBR,L,(.O,d)::R⟩ := by
  cases d with
  | zero =>
    rcases ndPushZ1 _ h with hi | ⟨S,rfl,hq⟩
    · exact Or.inl hi
    · exact Or.inr (.bFold _ _ hq)
  | succ d => exact Or.inl (ndManyZeros d L (fun ho => hb ⟨rfl,ho,_,_,rfl⟩) h)

private theorem ndEWrite (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hv : validSideL ((.O,d+1)::L)=true)
    (h : HasNakedDouble (pushZ1L (tailOL d L))) :
    HasNakedDouble ((.O,d+1)::L) ∨ NakedDoubleBirth ⟨.mEL,(.O,d+1)::L,R⟩ := by
  rcases ndPushZ1 _ h with hi | ⟨S,hs,hq⟩
  · cases d <;> exact Or.inl hi
  · cases d with
    | zero =>
      change L = (.O,1)::S at hs
      subst L
      simp [validSideL] at hv
    | succ d =>
      simp [tailOL] at hs
      obtain ⟨rfl,rfl⟩ := hs
      exact Or.inr (.eFold _ _ hq)

theorem oneStepNakedDoubleBirth (s t : Config)
    (ha : s.mode = .mAR → OTop s.L)
    (hc : s.mode = .mCL → ¬ ZeroLeft s.L ∧ ¬ ThreeOrMore s.L)
    (hb : ¬ BadBZeroWrite s)
    (hv : validSideL s.L=true) (hs : stepMacro s = some t) (ht : HasNakedDouble t.L) :
    HasNakedDouble s.L ∨ NakedDoubleBirth s := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl ht
      | exact Or.inl ((ndPushO 1 _).mp ht)
      | (rename_i _ d Rt hp; exact ndAOddWrite d _ Rt (by simpa using hp) (ha rfl) ht)
      | exact Or.inl (ndAWithExtraWord _ _ (ha rfl) ((ndPushO 1 _).mp ht))
  | mBR =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl ht
      | exact ndBWrite _ _ _ hb ((ndPushO 1 _).mp ht)
      | exact ndBWrite _ _ _ hb ((ndPushO 2 _).mp ht)
      | exact (notNakedSingleWord _ ht).elim
      | exact (notNakedSingleWord _ ((ndPushO 1 _).mp ht)).elim
      | (simp [HasNakedDouble, ShortOddZeroWord] at ht; done)
  | mCL =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact ((hc rfl).1 ⟨_,_,rfl⟩).elim
      | exact ((hc rfl).2 ⟨_,_,rfl⟩).elim
      | exact Or.inl (ndInTail _ _ ht)
      | (rcases ndTailW _ _ _ ((ndPushO 3 _).mp ht) with hh|⟨rfl,hh⟩
         · exact Or.inl hh
         · exact Or.inr (.cShrink _ _ hh))
      | (simp [HasNakedDouble, ShortOddZeroWord] at ht; done)
  | mEL =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl ht
      | exact Or.inl (ndInTail _ _ ht)
      | exact Or.inl (ndInTail _ _ (ndInTail _ _ ht))
      | exact Or.inl (ndTailZ _ _ _ ((ndPushO 1 _).mp ht))
      | exact Or.inl (ndInTail _ _ (ndTailZ _ _ _ ((ndPushO 1 _).mp ht)))
      | exact ndEWrite _ _ _ hv ((ndPushO 1 _).mp ht)
      | (simp [HasNakedDouble, ShortOddZeroWord] at ht; done)
  | mFL =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl (ndInTail _ _ ht)
      | exact Or.inl (ndInTail _ _ (ndTailZ _ _ _ ((ndPushO 1 _).mp ht)))
      | (rcases ndTailW _ _ _ ((ndPushO 3 _).mp ht) with hh|⟨rfl,hh⟩
         · exact Or.inl (ndInTail _ _ hh)
         · exact Or.inr (.fShrink _ _ _ hh))
      | (simp [HasNakedDouble, ShortOddZeroWord] at ht; done)

#print axioms oneStepNakedDoubleBirth

theorem nakedDoubleNeedsEarlierBirth {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hf : HasNakedDouble s.L) :
    ∃ i < n, ∃ t, MacroAt i t ∧ NakedDoubleBirth t := by
  induction h with
  | root => exact hf.elim
  | @next k u v hu hs ih =>
    have hr := macroAtReach hu
    rcases oneStepNakedDoubleBirth u v (aLeftFromRoot _ hr)
      (fun hm => ⟨cNoZeroLeftFromRoot _ hr canonical guarded hm,cNoLongLeftFromRoot _ hr canonical guarded hm⟩)
      (root_not_bad_b_zero_write _ hr canonical guarded) (canonical _ hr).1 hs hf with h | h
    · obtain ⟨i,hi,t,ht,hb⟩ := ih h
      exact ⟨i,by omega,t,ht,hb⟩
    · exact ⟨k,by omega,u,hu,h⟩

private theorem doubleWordTailImpliesNaked (L : List (TokL × Nat)) (h : DoubleWordTail L) :
    HasNakedDouble L := by
  unfold DoubleWordTail at h
  split at h
  · exact Or.inl h
  · exact h.elim

theorem oddDoubleBirthNeedsNaked (u : Config) (h : OddDoubleBirth u) : HasNakedDouble u.L := by
  cases h with
  | bInsert _ _ _ h => exact doubleWordTailImpliesNaked _ h
  | eInsert _ _ h => exact ndInTail _ _ (doubleWordTailImpliesNaked _ h)

theorem oddDoubleNeedsEarlierNakedBirth {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hf : HasOddDouble s.L) :
    ∃ i u, i+1 < n ∧ MacroAt i u ∧ NakedDoubleBirth u := by
  obtain ⟨j,hj,t,ht,hb⟩ := oddDoubleNeedsEarlierBirth h canonical guarded hf
  obtain ⟨i,hi,u,hu,hb'⟩ := nakedDoubleNeedsEarlierBirth ht canonical guarded (oddDoubleBirthNeedsNaked t hb)
  exact ⟨i,u,by omega,hu,hb'⟩

#print axioms nakedDoubleNeedsEarlierBirth
#print axioms oddDoubleNeedsEarlierNakedBirth

private theorem cWordToThreeWord (n k : Nat) (L Lt : List (TokL × Nat))
    (hv : validSideL ((.W,n)::L)=true)
    (h : pushOL 3 (tailWL n L) = (.O,2)::(.W,k)::Lt) :
    (.W,n)::L = (.W,k+1)::Lt := by
  have he := pushOL3ThreeExposes _ _ h
  cases n with
  | zero =>
    change L=(.W,k)::Lt at he
    subst L
    simp [validSideL] at hv
  | succ n =>
    change (.W,n)::L=(.W,k)::Lt at he
    cases he
    rfl

private theorem aThreeWordFromC (s t : Config) (k : Nat) (Lt : List (TokL × Nat))
    (hc : s.mode = .mCL → ¬ ZeroLeft s.L ∧ ¬ ThreeOrMore s.L)
    (hv : validSideL s.L = true)
    (hs : stepMacro s = some t) (hm : t.mode = .mAR)
    (hl : t.L = (.O,2)::(.W,k)::Lt) :
    s.mode = .mCL ∧ s.L = (.W,k+1)::Lt := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    obtain ⟨S,he⟩ := aToAOne L R t hm hs
    rw [he] at hl
    simp at hl
  | mBR =>
    obtain ⟨S,he⟩ := bToAOne L R t hm hs
    rw [he] at hl
    simp at hl
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact ((hc rfl).1 ⟨_,_,rfl⟩).elim
      | exact ((hc rfl).2 ⟨_,_,rfl⟩).elim
      | exact ⟨rfl,cWordToThreeWord _ _ _ _ hv hl⟩
      | (simp at hl)
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (eTailZCannotThree _ _ _ hv hl).elim
      | exact (eTailZCannotThree _ _ _ (validAfterOZ _ _ _ hv) hl).elim
      | exact (pushOneAfterZNotThree _ _ hl).elim
  | mFL => macro_cases hs into t <;> contradiction

theorem fThreeWordNeedsEarlierC {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mFL) (k : Nat) (L : List (TokL × Nat)) (hl : s.L=(.O,2)::(.W,k)::L) :
    ∃ i t, i+2=n ∧ MacroAt i t ∧ t.mode=.mCL ∧ t.L=(.W,k+1)::L := by
  cases h with
  | root => cases hm
  | @next j p s hp hs =>
    have hprefix : NoAShortObstructionBefore j := fun i hi u hu => ho i (by omega) u hu
    rcases p with ⟨m,T,R⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      cases hp with
      | @next i u _ hu hstep =>
        have hre := macroAtReach hu
        obtain ⟨hc,he⟩ := aThreeWordFromC _ _ k L
          (fun h => ⟨cNoZeroLeftFromRoot _ hre canonical guarded h,cNoLongLeftFromRoot _ hre canonical guarded h⟩)
          (canonical _ hre).1 hstep rfl hl
        exact ⟨i,u,by omega,hu,hc,he⟩
    | mBR =>
      macro_cases hs into s <;> try contradiction
      exact (by
        obtain ⟨X,hX⟩ := pushOneAfterZeroL _ _
        dsimp only at hl
        rw [hX] at hl
        simp at hl)
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,T',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change T=_ at hL
      subst T
      rcases ha with rfl | rfl <;> macro_cases hs into s <;> contradiction

#print axioms fThreeWordNeedsEarlierC

private theorem ndBeforeZeroToTwo (L Q : List (TokL × Nat)) (hn : ¬ WordLeft Q)
    (h : pushZ1L L=(.W,1)::Q) :
    L=(.O,1)::(.W,0)::Q := by
  rcases L with _ | ⟨⟨t,d⟩,L⟩
  · cases h
  cases t with
  | W => cases h
  | Z => cases h
  | O =>
    rcases d with _ | _ | d
    · cases h
    · obtain ⟨t,ht,he⟩ := pushMoreWordInverse 1 2 L Q (by decide) h hn
      have hh : t=1 := by omega
      subst t
      exact congrArg (fun T => (.O,1)::T) he
    · cases h

private theorem ndBeforeBZeroToTwo (d : Nat) (L Q : List (TokL × Nat)) (hn : ¬ WordLeft Q)
    (hb : ¬ BadBZeroWrite ⟨.mBR,L,(.O,d)::R⟩)
    (h : pushZL (d+1) L=(.W,1)::Q) :
    L=(.O,1)::(.W,0)::Q := by
  cases d with
  | zero => exact ndBeforeZeroToTwo _ _ hn h
  | succ d =>
    have ho : ¬ OTop L := fun ho => hb ⟨rfl,ho,_,_,rfl⟩
    rcases L with _ | ⟨⟨t,k⟩,L⟩
    · cases h
    cases t with
    | W => cases h
    | Z => cases h
    | O => exact (ho ⟨_,_,rfl⟩).elim

private theorem ndBeforeEZeroToTwo (d : Nat) (L Q : List (TokL × Nat)) (hn : ¬ WordLeft Q)
    (hv : validSideL ((.O,d+1)::L)=true)
    (h : pushZ1L (tailOL d L)=(.W,1)::Q) :
    (.O,d+1)::L=(.O,3)::(.W,0)::Q := by
  have he := ndBeforeZeroToTwo _ _ hn h
  cases d with
  | zero =>
    change L=(.O,1)::(.W,0)::Q at he
    subst L
    simp [validSideL] at hv
  | succ d =>
    change (.O,d)::L=(.O,1)::(.W,0)::Q at he
    cases he
    rfl

inductive BeforeFOneWordTwo (Q : List (TokL × Nat)) : Config → Prop
  | prior (s) : HasNakedDouble s.L → BeforeFOneWordTwo Q s
  | self (R) : StartsO R → BeforeFOneWordTwo Q ⟨.mAR,(.O,0)::Q,(.W,1)::R⟩
  | bareE (R) : BeforeFOneWordTwo Q ⟨.mEL,(.Z,1)::(.W,1)::Q,R⟩
  | afterOneE (R) : BeforeFOneWordTwo Q ⟨.mEL,(.O,0)::(.Z,1)::(.W,1)::Q,R⟩

private theorem ndBeforeETailZero (d : Nat) (L Q : List (TokL × Nat))
    (h : tailZL d L=(.W,1)::Q) : d=0 ∧ L=(.W,1)::Q := by
  cases d
  · exact ⟨rfl,h⟩
  · cases h

private theorem ndWordTwoHasEarlier {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode=.mAR) (Q : List (TokL × Nat)) (hQ : ShortOddZeroWord Q)
    (hl : s.L=(.O,0)::(.W,1)::Q) (hr : StartsO s.R) :
    ∃ i u, i+1=n ∧ MacroAt i u ∧
      BeforeFOneWordTwo Q u := by
  have hn : ¬ WordLeft Q := by
    unfold ShortOddZeroWord at hQ
    split at hQ
    · rintro ⟨_,_,hh⟩
      cases hh
    · exact hQ.elim
  cases h with
  | root => cases hm
  | @next i u s hu hs =>
    have hre := macroAtReach hu
    have hv := (canonical _ hre).1
    have hb := root_not_bad_b_zero_write _ hre canonical guarded
    have hAO := aAtLeastTwoHasRightOFromRoot _ hre guarded
    have hAL := aLeftFromRoot _ hre
    have hCZ := cNoZeroLeftFromRoot _ hre canonical guarded
    have hCL := cNoLongLeftFromRoot _ hre canonical guarded
    rcases u with ⟨m,L,R⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      rename_i _ d Rt hh
      obtain ⟨a,T,he⟩ := hAL rfl
      cases a with
      | zero =>
        change L = (.O,0)::T at he
        subst L
        have hd : d%2=1 := by
          have ht : d%2 ≠ 0 := by simpa using hh
          omega
        have he := pushOL1SingleExposes _ _ hl
        change pushWL (2*(d/2)+1) (pushWL 1 T) = _ at he
        rw [wordAddLoop d T hd] at he
        obtain ⟨v,hv,hT⟩ := pushMoreWordInverse (d+1) 2 T Q (by omega) he hn
        have h1 : d=1 := by omega
        have h0 : v=0 := by omega
        subst d v
        change T=Q at hT
        subst T
        exact ⟨i,_,rfl,hu,.self Rt hr⟩
      | succ a =>
        obtain ⟨b,U,hS⟩ := hAO rfl ⟨a,T,he⟩
        cases hS
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (have he := pushOL1SingleExposes _ _ hl
           have hL := ndBeforeBZeroToTwo _ _ _ hn hb he
           have ht : HasNakedDouble L := by
             rw [hL]
             exact ndInTail (.O,1) ((.W,0)::Q) (Or.inl hQ)
           exact ⟨i,_,rfl,hu,.prior _ ht⟩)
        | (have he := (List.cons.inj (List.cons.inj hl).2).2
           rw [← he] at hQ
           exact hQ.elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hCZ rfl ⟨_,_,rfl⟩).elim
        | exact (hCL rfl ⟨_,_,rfl⟩).elim
        | exact (pushOL3NotSingle _ _ hl).elim
        | (simp at hl)
    | mEL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (have he := pushOL1SingleExposes _ _ hl
           have hL := ndBeforeEZeroToTwo _ _ _ hn hv he
           have ht := ndInTail (.O,3) ((.W,0)::Q) (Or.inl hQ)
           exact ⟨i,_,rfl,hu,.prior _ (hL.symm ▸ ht)⟩)
        | (obtain ⟨rfl,rfl⟩ := ndBeforeETailZero _ _ _ (pushOL1SingleExposes _ _ hl)
           exact ⟨i,_,rfl,hu,.bareE _⟩)
        | (obtain ⟨rfl,rfl⟩ := ndBeforeETailZero _ _ _ (pushOL1SingleExposes _ _ hl)
           exact ⟨i,_,rfl,hu,.afterOneE _⟩)
    | mFL => macro_cases hs into s <;> contradiction

theorem fOneWordTwoNeedsEarlierAOrNaked {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mFL) (Q : List (TokL × Nat)) (hQ : ShortOddZeroWord Q)
    (hl : s.L=(.O,0)::(.W,1)::Q) :
    ∃ i u, i<n ∧ MacroAt i u ∧
      BeforeFOneWordTwo Q u := by
  have hn : ¬ WordLeft Q := by
    unfold ShortOddZeroWord at hQ
    split at hQ
    · rintro ⟨_,_,hh⟩
      cases hh
    · exact hQ.elim
  cases h with
  | root => cases hm
  | @next j p s hp hs =>
    have hprefix : NoAShortObstructionBefore j := fun i hi u hu => ho i (by omega) u hu
    have hb := root_not_bad_b_zero_write _ (macroAtReach hp) canonical guarded
    rcases p with ⟨m,T,R⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨i,u,hi,hu,hh⟩ := ndWordTwoHasEarlier hp canonical guarded rfl Q hQ hl ⟨_,_,rfl⟩
      exact ⟨i,u,by omega,hu,hh⟩
    | mBR =>
      macro_cases hs into s <;> try contradiction
      have he := pushOL1SingleExposes _ _ hl
      have hL := ndBeforeBZeroToTwo _ _ _ hn hb he
      have ht : HasNakedDouble _ := ndInTail (.O,1) ((.W,0)::Q) (Or.inl hQ)
      exact ⟨j,_,by omega,hp,.prior _ (hL.symm ▸ ht)⟩
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,T',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change T=_ at hL
      subst T
      rcases ha with rfl | rfl <;> macro_cases hs into s <;> contradiction

#print axioms fOneWordTwoNeedsEarlierAOrNaked

inductive CWEntry (k : Nat) (L : List (TokL × Nat)) : Config → Prop
  | bare (R) : CWEntry k L ⟨.mEL,(.Z,0)::(.W,k)::L,R⟩
  | afterOne (R) : CWEntry k L ⟨.mEL,(.O,0)::(.Z,0)::(.W,k)::L,R⟩

private theorem pushTwoNotW (T : List (TokL × Nat)) (k : Nat) (L : List (TokL × Nat))
    (h : pushOL 2 T=(.W,k)::L) : False := by
  obtain ⟨d,U,hU⟩ := oPushPositive 1 T
  rw [hU] at h
  cases h

private theorem cWFromE (s t : Config) (k : Nat) (L : List (TokL × Nat))
    (hf : s.mode = .mCL → ¬ ThreeOrMore s.L)
    (hb : s.mode = .mBR → WordLeft s.L → StartsO s.R)
    (hs : stepMacro s = some t) (hm : t.mode = .mCL) (hl : t.L = (.W,k)::L) :
    CWEntry k L s := by
  rcases s with ⟨m,T,S⟩
  cases m with
  | mAR =>
    macro_cases hs into t <;> try contradiction
    exact (by obtain ⟨d,U,hU⟩ := oPushPositive 0 T; rw [hU] at hl; cases hl)
  | mBR =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (pushTwoNotW _ _ _ hl).elim
      | (obtain ⟨_,_,hS⟩ := hb rfl ⟨k,L,hl⟩; cases hS)
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals exact (hf rfl ⟨_,_,rfl⟩).elim
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | (dsimp only at hl; subst_vars; exact .bare _)
      | (dsimp only at hl; subst_vars; exact .afterOne _)
      | (simp at hl)
  | mFL => macro_cases hs into t <;> contradiction

inductive ENakedGrowthPayload (Q : List (TokL × Nat)) : List (TokL × Nat) → Prop
  | fold : ENakedGrowthPayload Q ((.O,3)::Q)
  | bareTwo : ENakedGrowthPayload Q ((.Z,1)::(.W,1)::Q)
  | afterOneTwo : ENakedGrowthPayload Q ((.O,0)::(.Z,1)::(.W,1)::Q)
  | bareWord (k : Nat) : k=1 ∨ k=2 → ENakedGrowthPayload Q ((.Z,0)::(.W,k)::Q)
  | afterOneWord (k : Nat) : k=1 ∨ k=2 → ENakedGrowthPayload Q ((.O,0)::(.Z,0)::(.W,k)::Q)

private theorem cWNeedsEarlierENakedSweep {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode=.mCL) (k : Nat) (Q : List (TokL × Nat)) (hk : k=1 ∨ k=2)
    (hl : s.L=(.W,k)::Q) :
    ∃ i u, i<n ∧ MacroAt i u ∧ CSweepTo (ENakedGrowthPayload Q) u := by
  cases h with
  | root => cases hm
  | @next j p s hp hs =>
    have hre := macroAtReach hp
    have hc := cWFromE p s k Q (cNoLongLeftFromRoot _ hre canonical guarded)
      (bWordLeftFromRoot _ hre) hs hm hl
    have he : p.mode=.mEL := by cases hc <;> rfl
    have hQ : ENakedGrowthPayload Q p.L := by
      cases hc with
      | bare R => exact .bareWord k hk
      | afterOne R => exact .afterOneWord k hk
    obtain ⟨i,hi,u,hu,hC⟩ := eEndpointEarlierCSweep hp he (EPeelsTo.now hQ) canonical guarded
    exact ⟨i,u,by omega,hu,hC⟩

inductive NakedSweepFrontier : Config → Prop
  | aClock (w : Nat) (Q R) : w≤1 → (w=0 ∨ StartsO R) → ShortOddZeroWord Q →
      NakedSweepFrontier ⟨.mAR,(.O,0)::Q,(.W,w)::R⟩
  | bFold (Q R) : ShortOddZeroWord Q →
      NakedSweepFrontier ⟨.mBR,(.O,1)::Q,(.O,0)::R⟩
  | cSweep (s : Config) (Q : List (TokL × Nat)) : ShortOddZeroWord Q →
      CSweepTo (ENakedGrowthPayload Q) s → NakedSweepFrontier s

theorem nakedDoubleNeedsSweepFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n) (hf : HasNakedDouble s.L) :
    ∃ i u, i<n ∧ MacroAt i u ∧ NakedSweepFrontier u := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    obtain ⟨j,hj,t,ht,hb⟩ := nakedDoubleNeedsEarlierBirth h canonical guarded hf
    have hoj : NoAShortObstructionBefore j := fun i hi u hu => ho i (by omega) u hu
    cases hb with
    | aFold Q R hQ => exact ⟨j,_,hj,ht,.aClock 0 Q R (by decide) (Or.inl rfl) hQ⟩
    | bFold Q R hQ => exact ⟨j,_,hj,ht,.bFold Q R hQ⟩
    | cShrink Q R hQ =>
      obtain ⟨i,u,hi,hu,hs⟩ := cWNeedsEarlierENakedSweep ht canonical guarded rfl 1 Q (Or.inl rfl) rfl
      exact ⟨i,u,by omega,hu,.cSweep u Q hQ hs⟩
    | eFold Q R hQ =>
      obtain ⟨i,hi,u,hu,hs⟩ := eEndpointEarlierCSweep ht rfl
        (EPeelsTo.now (ENakedGrowthPayload.fold (Q:=Q))) canonical guarded
      exact ⟨i,u,by omega,hu,.cSweep u Q hQ hs⟩
    | fShrink d Q R hQ =>
      obtain ⟨a,L,hL,ha⟩ := shortAFBeforeObstruction ht canonical guarded hoj (Or.inr rfl)
      have hd : d=a := by
        change ((TokL.O,d)::(.W,1)::Q) = (.O,a)::L at hL
        exact (Prod.mk.inj (List.cons.inj hL).1).2
      subst d
      rcases ha with rfl | rfl
      · obtain ⟨i,u,hi,hu,hU⟩ := fOneWordTwoNeedsEarlierAOrNaked ht canonical guarded hoj rfl Q hQ rfl
        cases hU with
        | prior u hnow =>
          obtain ⟨k,v,hk,hv,hv'⟩ := ih i (by omega) hu (fun l hl v hv => ho l (by omega) v hv) hnow
          exact ⟨k,v,by omega,hv,hv'⟩
        | self R hr => exact ⟨i,_,by omega,hu,.aClock 1 Q R (by decide) (Or.inr hr) hQ⟩
        | bareE R =>
          obtain ⟨k,hk,v,hv,hs⟩ := eEndpointEarlierCSweep hu rfl
            (EPeelsTo.now (ENakedGrowthPayload.bareTwo (Q:=Q))) canonical guarded
          exact ⟨k,v,by omega,hv,.cSweep v Q hQ hs⟩
        | afterOneE R =>
          obtain ⟨k,hk,v,hv,hs⟩ := eEndpointEarlierCSweep hu rfl
            (EPeelsTo.now (ENakedGrowthPayload.afterOneTwo (Q:=Q))) canonical guarded
          exact ⟨k,v,by omega,hv,.cSweep v Q hQ hs⟩
      · obtain ⟨i,u,hi,hu,hm,hL⟩ := fThreeWordNeedsEarlierC ht canonical guarded hoj rfl 1 Q rfl
        obtain ⟨k,v,hk,hv,hs⟩ := cWNeedsEarlierENakedSweep hu canonical guarded hm 2 Q (Or.inr rfl) hL
        exact ⟨k,v,by omega,hv,.cSweep v Q hQ hs⟩

#print axioms nakedDoubleNeedsSweepFrontier

theorem oddDoubleNeedsNakedSweepFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (ho : NoAShortObstructionBefore n) (hf : HasOddDouble s.L) :
    ∃ i u, i+1<n ∧ MacroAt i u ∧ NakedSweepFrontier u := by
  obtain ⟨j,hj,t,ht,hb⟩ := oddDoubleNeedsEarlierBirth h canonical guarded hf
  obtain ⟨i,u,hi,hu,hs⟩ := nakedDoubleNeedsSweepFrontier ht canonical guarded
    (fun k hk v hv => ho k (by omega) v hv) (oddDoubleBirthNeedsNaked t hb)
  exact ⟨i,u,by omega,hu,hs⟩

#print axioms oddDoubleNeedsNakedSweepFrontier

inductive ANakedClockInput (t b d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) : Config → Prop
  | bInsert : ANakedClockInput t b d L R
      ⟨.mBR,(.W,t)::(.Z,1)::(.W,b)::L,(.O,0)::(.Z,0)::(.W,d)::R⟩
  | eInsert : ANakedClockInput t b d L R
      ⟨.mEL,(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L,(.W,d)::R⟩

private theorem nakedShortZeroWrite (d w : Nat) (L Q : List (TokL × Nat))
    (hO : d=0 ∨ ¬OTop L)
    (h : pushZL (d+1) L=(.Z,0)::(.W,w)::Q) :
    d=0 ∧ L=(.W,w)::Q := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · cases d <;> cases h
  cases t with
  | W =>
    cases d with
    | zero => exact ⟨rfl,(List.cons.inj h).2⟩
    | succ d => cases h
  | Z =>
    cases d <;> cases h
  | O =>
    have hd : d=0 := hO.elim id fun hn => (hn ⟨_,_,rfl⟩).elim
    subst d
    rcases k with _ | _ | k
    · cases h
    · obtain ⟨a,T,hT⟩ := wLeftPositive 0 L
      change pushWL 1 L=_ at h
      rw [hT] at h
      cases h
    · cases h

private theorem eNakedShortWrite (d w : Nat) (L Q : List (TokL × Nat))
    (h : pushZ1L (tailOL d L)=(.Z,0)::(.W,w)::Q) :
    d=0 ∧ L=(.W,w)::Q := by
  obtain ⟨_,hL⟩ := nakedShortZeroWrite 0 w (tailOL d L) Q (Or.inl rfl) h
  cases d
  · exact ⟨rfl,hL⟩
  · cases hL

theorem aNakedClockNeedsBE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mAR) (t b d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.Z,0)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.W,d)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ ANakedClockInput t b d L R p := by
  obtain ⟨i,p,hi,hp,hmode,hs⟩ := aWordRightWithLeftTailComesFromBE h canonical guarded hm
    ((.Z,1)::(.W,b)::L) (.Z,0) (.W,t) hl d R hr
  have hre := macroAtReach hp
  have hbad := root_not_bad_b_zero_write _ hre canonical guarded
  rcases p with ⟨m,T,S⟩
  rcases hmode with hmP | hmP
  · change m=.mBR at hmP
    subst m
    macro_cases hs into s <;> try contradiction
    all_goals first
      | (simp at hr; done)
      | (simp at hl; done)
      | (dsimp only at hr
         rw [hr] at hp hbad
         have aux (w : Nat) (hb : ¬BadBZeroWrite ⟨.mBR,T,(.O,w)::(.Z,0)::(.W,d)::R⟩)
             (hx : pushOL 1 (pushZL (w+1) T)=(.O,0)::(.Z,0)::(.W,t)::(.Z,1)::(.W,b)::L) :
             w=0 ∧ T=(.W,t)::(.Z,1)::(.W,b)::L := by
           have hO : w=0 ∨ ¬OTop T := by
             cases w with
             | zero => exact Or.inl rfl
             | succ w => exact Or.inr fun ho => hb ⟨rfl,ho,_,_,rfl⟩
           exact nakedShortZeroWrite _ _ _ _ hO (pushOL1SingleExposes _ _ hx)
         obtain ⟨rfl,rfl⟩ := aux _ hbad hl
         exact ⟨i,_,hi,hp,.bInsert⟩)
  · change m=.mEL at hmP
    subst m
    macro_cases hs into s <;> try contradiction
    all_goals first
      | (obtain ⟨j,U,hU⟩ := startsO_pushOne _
         dsimp only at hr
         rw [hr] at hU
         cases hU)
      | (dsimp only at hr
         rw [hr] at hp
         obtain ⟨rfl,rfl⟩ := eNakedShortWrite _ _ _ _ (pushOL1SingleExposes _ _ hl)
         exact ⟨i,_,hi,hp,.eInsert⟩)

#print axioms aNakedClockNeedsBE

private theorem ndPushOROne (S R : List (TokR × Nat)) (d : Nat)
    (h : pushOR 1 S=(.O,0)::(.Z,0)::(.W,d)::R) :
    S=(.Z,0)::(.W,d)::R := by
  rcases S with _ | ⟨⟨t,k⟩,S⟩
  · cases h
  cases t with
  | O => cases h
  | Z => exact (List.cons.inj h).2
  | W => exact (List.cons.inj h).2

private theorem ndAddWord (j : Nat) (L : List (TokL × Nat)) :
    pushWL j (pushWL 1 L)=pushWL (j+1) L := by
  cases j with
  | zero => rfl
  | succ j =>
    rcases L with _ | ⟨⟨t,k⟩,L⟩
    · simp [pushWL]
    cases t with
    | W => simp [pushWL] <;> omega
    | Z => simp [pushWL]
    | O => simp [pushWL]

private theorem ndNoWordOnPushO (d k : Nat) (L T : List (TokL × Nat))
    (h : pushOL (d+1) L=(.W,k)::T) : False := by
  obtain ⟨a,U,hU⟩ := oPushPositive d L
  rw [hU] at h
  cases h

theorem bNakedClockNeedsAOddWord {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mBR) (t b d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.W,t)::(.Z,1)::(.W,b)::L) (hr : s.R=(.O,0)::(.Z,0)::(.W,d)::R) :
    ∃ i p a j, i+1=n ∧ MacroAt i p ∧ p.mode=.mAR ∧
      p.L=(.O,0)::tailWL a ((.Z,1)::(.W,b)::L) ∧ p.R=(.W,j)::(.Z,0)::(.W,d)::R ∧
      j%2=0 ∧ t+1=a+(j+1) := by
  cases h with
  | root => cases hl
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hAO := aAtLeastTwoHasRightOFromRoot _ hre guarded
    have hAL := aLeftFromRoot _ hre
    have hG := guarded _ hre
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals try exact (ndNoWordOnPushO 0 _ _ _ hl).elim
      rename_i _ j Rt hj
      have hR := ndPushOROne _ _ _ hr
      subst Rt
      obtain ⟨a,U,hU⟩ := hAL rfl
      cases a with
      | zero =>
        change T=(.O,0)::U at hU
        subst T
        have hje : j%2=0 := by simpa using hj
        change pushWL (2*(j/2)) (pushWL 1 U)=(.W,t)::(.Z,1)::(.W,b)::L at hl
        rw [ndAddWord] at hl
        have he : 2*(j/2)+1=j+1 := by omega
        rw [he] at hl
        obtain ⟨a,ht,hU⟩ := pushMoreWordInverse (j+1) (t+1) U
          ((.Z,1)::(.W,b)::L) (by omega) hl (by simp [WordLeft])
        exact ⟨i,_,a,j,rfl,hp,rfl,congrArg (fun T => (.O,0)::T) hU,rfl,hje,ht⟩
      | succ a =>
        obtain ⟨b,U,hV⟩ := hAO rfl ⟨a,U,hU⟩
        cases hV
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first | exact (ndNoWordOnPushO 1 _ _ _ hl).elim | (simp at hl)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      have hS := ndPushOROne _ _ _ hr
      obtain ⟨a,T,hT⟩ := cGuardRightO _ _ hG
      change S=(.O,a)::T at hT
      rw [hT] at hS
      cases hS
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      macro_cases hs into s <;> try contradiction
      all_goals first | exact (ndNoWordOnPushO 0 _ _ _ hl).elim | exact (ndNoWordOnPushO 2 _ _ _ hl).elim | (simp at hl)

#print axioms bNakedClockNeedsAOddWord

inductive ESmallClockInput (h : Nat) (Q : List (TokL × Nat)) (R : List (TokR × Nat)) : Config → Prop
  | bare : h=1 → ESmallClockInput h Q R ⟨.mEL,(.W,0)::(.O,1)::Q,(.W,0)::R⟩
  | reset (k : Nat) (Rt : List (TokR × Nat)) : R=(.Z,0)::(.W,k)::Rt →
      ESmallClockInput h Q R ⟨.mEL,(.O,0)::(.W,h)::(.O,1)::Q,(.W,k)::Rt⟩

theorem eNakedClockNeedsSmallStrip {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mEL) (hW : Nat) (Q : List (TokL × Nat)) (R : List (TokR × Nat))
    (hsmall : hW≤1) (hl : s.L=(.O,1)::Q) (hr : s.R=(.W,hW)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ ESmallClockInput hW Q R p := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hre canonical guarded
    have hv := (canonical _ hre).1
    have hEW := eRightFromRoot p hre guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR => macro_cases hs into s <;> contradiction
    | mBR => macro_cases hs into s <;> contradiction
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hcno rfl ⟨_,_,rfl⟩).elim
        | (dsimp only at hl
           rw [hl] at hv
           exact (adjacentL _ _ _ hv).elim)
    | mEL =>
      obtain ⟨k,Rt,hR⟩ := hEW rfl
      change S=(.W,k)::Rt at hR
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (rename_i _ e LL
           dsimp only at hl
           rw [hl] at hp
           change (.W,k+e+1)::Rt=(.W,hW)::R at hr
           have hsum := (Prod.mk.inj (List.cons.inj hr).1).2
           have htail := (List.cons.inj hr).2
           have he : e=0 := by omega
           have hk : k=0 := by omega
           have hh : hW=1 := by omega
           subst e k Rt
           exact ⟨i,_,rfl,hp,.bare hh⟩)
        | (dsimp only at hl
           rw [hl] at hp
           change (.W,_)::(.Z,0)::(.W,k)::Rt=(.W,hW)::R at hr
           have hj := (Prod.mk.inj (List.cons.inj hr).1).2
           have htail := (List.cons.inj hr).2
           subst_vars
           exact ⟨i,_,rfl,hp,.reset k Rt rfl⟩)
    | mFL => macro_cases hs into s <;> contradiction

#print axioms eNakedClockNeedsSmallStrip

private theorem eSingletonWordNoResetNeedsC {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mEL) (Q : List (TokL × Nat)) (R : List (TokR × Nat))
    (hz : ¬ ZeroRight R) (hl : s.L=Q) (hr : s.R=(.W,0)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ p.mode=.mCL ∧ p.L=(.O,1)::Q ∧
      pushZ1R (pushOR 1 p.R)=(.W,0)::R := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hre canonical guarded
    have hEW := eRightFromRoot p hre guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR => macro_cases hs into s <;> contradiction
    | mBR => macro_cases hs into s <;> contradiction
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hcno rfl ⟨_,_,rfl⟩).elim
        | exact ⟨i,_,rfl,hp,rfl,congrArg (fun T => (.O,1)::T) hl,hr⟩
    | mEL =>
      obtain ⟨k,Rt,hR⟩ := hEW rfl
      change S=(.W,k)::Rt at hR
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (change (.W,_+_+1)::Rt=(.W,0)::R at hr; cases hr)
        | (change (.W,_)::(.Z,0)::(.W,k)::Rt=(.W,0)::R at hr
           exact (hz ⟨0,_,(List.cons.inj hr).2.symm⟩).elim)
    | mFL => macro_cases hs into s <;> contradiction

theorem eNakedClockNoResetNeedsC {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mEL) (hW : Nat) (Q : List (TokL × Nat)) (R : List (TokR × Nat))
    (hsmall : hW≤1) (hz : ¬ZeroRight R) (hl : s.L=(.O,1)::Q) (hr : s.R=(.W,hW)::R) :
    hW=1 ∧ ∃ i p, i+2=n ∧ MacroAt i p ∧ p.mode=.mCL ∧
      p.L=(.O,1)::(.W,0)::(.O,1)::Q ∧ pushZ1R (pushOR 1 p.R)=(.W,0)::R := by
  obtain ⟨j,u,hj,hu,hInput⟩ := eNakedClockNeedsSmallStrip h canonical guarded hm hW Q R hsmall hl hr
  cases hInput with
  | bare hh =>
    obtain ⟨i,p,hi,hp,hc,hL,hR⟩ :=
      eSingletonWordNoResetNeedsC hu canonical guarded rfl _ R hz rfl rfl
    exact ⟨hh,i,p,by omega,hp,hc,hL,hR⟩
  | reset k Rt hR => exact (hz ⟨0,_,hR⟩).elim

#print axioms eNakedClockNoResetNeedsC

private theorem cWOneORightInverse (S R : List (TokR × Nat)) (j : Nat)
    (ho : StartsO S) (hv : validSideR S=true)
    (h : pushZ1R (pushOR 1 S)=(.W,0)::(.O,j)::R) :
    S=(.O,j+1)::R := by
  obtain ⟨k,T,rfl⟩ := ho
  cases k with
  | zero =>
    change pushWR 1 T=_ at h
    rcases T with _ | ⟨⟨t,d⟩,T⟩
    · cases h
    cases t with
    | O => exact (adjacentR 0 d T hv).elim
    | W => cases h
    | Z => cases h
  | succ k =>
    change (.W,0)::(.O,k)::T=(.W,0)::(.O,j)::R at h
    cases h
    rfl

inductive ANakedWTwoClockPrior (t b j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) : Nat → Config → Prop
  | oddSweep (a k : Nat) : k%2=0 → a%2=0 → t+1=a+(k+1) →
      ANakedWTwoClockPrior t b j L R 2
        ⟨.mAR,(.O,0)::tailWL a ((.Z,1)::(.W,b)::L),
          (.W,k)::(.Z,0)::(.W,1)::(.O,j)::R⟩
  | bareC : ANakedWTwoClockPrior t b j L R 3
        ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L,(.O,j+1)::R⟩

theorem aNakedWTwoClockNeedsOddSweepOrC {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mAR) (t b j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,0)::(.Z,0)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.W,1)::(.O,j)::R) :
    ∃ i p d, i+d=n ∧ MacroAt i p ∧ ANakedWTwoClockPrior t b j L R d p := by
  obtain ⟨i,p,hi,hp,hP⟩ := aNakedClockNeedsBE h canonical guarded hm t b 1 L ((.O,j)::R) hl hr
  cases hP with
  | bInsert =>
    obtain ⟨k,u,a,l,hk,hu,hm,hL,hR,hl',ha⟩ :=
      bNakedClockNeedsAOddWord hp canonical guarded rfl t b 1 L ((.O,j)::R) rfl rfl
    have he : a%2=0 := by omega
    rcases u with ⟨m,T,S⟩
    change m=.mAR at hm
    change T=_ at hL
    change S=_ at hR
    subst m T S
    exact ⟨k,_,2,by omega,hu,.oddSweep a l hl' he ha⟩
  | eInsert =>
    have hz : ¬ ZeroRight ((.O,j)::R) := by
      rintro ⟨_,_,h⟩
      cases h
    obtain ⟨_,k,u,hk,hu,hm,hL,hR⟩ :=
      eNakedClockNoResetNeedsC hp canonical guarded rfl 1 _ ((.O,j)::R) (by decide) hz rfl rfl
    have hre := macroAtReach hu
    have hG := guarded _ hre
    rw [hm] at hG
    have hO := cGuardRightO _ _ hG
    have hS := cWOneORightInverse _ _ _ hO (canonical _ hre).2 hR
    rcases u with ⟨m,T,S⟩
    change m=.mCL at hm
    change T=_ at hL
    change S=_ at hS
    subst m T S
    exact ⟨k,_,3,by omega,hu,.bareC⟩

#print axioms aNakedWTwoClockNeedsOddSweepOrC

private theorem ndNoLongOneAfterZ (z e d : Nat) (R S : List (TokR × Nat))
    (hP : pureR ((.Z,z)::R)=true)
    (h : pushOR 1 (tailZR e R)=(.O,d+1)::S) : False := by
  cases e with
  | succ e => cases h
  | zero =>
    rcases R with _ | ⟨⟨t,k⟩,R⟩
    · cases h
    cases t with
    | O => simp [startsOR] at hP
    | W => cases h
    | Z => cases h

private theorem ndBLongZPure (L : List (TokL × Nat)) (d e : Nat) (R : List (TokR × Nat))
    (h : RightLanguage ⟨.mBR,L,(.O,d)::(.Z,e+2)::R⟩) :
    pureR ((.Z,e+2)::R)=true := by
  cases h with
  | pure _ hP => exact hP

theorem cNoResetClockNeedsBWord {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mCL) (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::L) (hr : s.R=(.O,k+1)::R) :
    ∃ i p w S, i+1=n ∧ MacroAt i p ∧ p.mode=.mBR ∧ p.L=(.O,1)::L ∧ p.R=(.W,w)::S ∧
      pushOR 3 (tailWR w S)=(.O,k+1)::R := by
  obtain ⟨i,p,hi,hp,hP⟩ := cTwoEntryHasEarlierAB h canonical guarded hm L hl
  have hs := macroAtStepTo hp (hi.symm ▸ h)
  have hright := rightLanguageBeforeObstruction hp canonical guarded (fun j hj u hu => ho j (by omega) u hu)
  cases hP with
  | fromA d S =>
    have hP := pureAList _ _ hright
    simp only [stepMacro,Option.some.injEq] at hs
    have hh := (congrArg GLCState.R hs).trans hr
    exact (ndNoLongOneAfterZ _ _ _ _ _ hP hh).elim
  | fromBWrite d e K S hL =>
    have hP := ndBLongZPure K d e S hright
    simp only [stepMacro,Option.some.injEq] at hs
    have hh := (congrArg GLCState.R hs).trans hr
    exact (ndNoLongOneAfterZ _ _ _ _ _ hP hh).elim
  | fromBNonOne S hn =>
    rcases S with _ | ⟨⟨t,w⟩,S⟩
    · simp only [stepMacro,Option.some.injEq] at hs
      have hh := (congrArg GLCState.R hs).trans hr
      cases hh
    cases t with
    | O => cases hn
    | Z =>
      exact (bRootRightNotZero _ (macroAtReach hp) canonical rfl ⟨w,S,rfl⟩).elim
    | W =>
      simp only [stepMacro,Option.some.injEq] at hs
      exact ⟨i,_,w,S,hi,hp,rfl,rfl,rfl,(congrArg GLCState.R hs).trans hr⟩

#print axioms cNoResetClockNeedsBWord

private theorem ndBeforeZeroToOneFour (d : Nat) (L Q : List (TokL × Nat))
    (hv : validSideL L=true) (hO : d=0 ∨ ¬OTop L)
    (h : pushZL (d+1) L=(.W,0)::(.O,1)::Q) :
    d=0 ∧ L=(.O,3)::Q := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · cases d <;> cases h
  cases t with
  | W => cases d <;> cases h
  | Z => cases d <;> cases h
  | O =>
    have hd : d=0 := hO.elim id fun hn => (hn ⟨_,_,rfl⟩).elim
    subst d
    rcases k with _ | _ | k
    · cases h
    · rcases L with _ | ⟨⟨t,k⟩,L⟩
      · cases h
      cases t with
      | O => exact (adjacentL 1 k L hv).elim
      | Z => cases h
      | W => cases h
    · change (.W,0)::(.O,k)::L=(.W,0)::(.O,1)::Q at h
      cases h
      exact ⟨rfl,rfl⟩

private theorem ndAOneWordRightNotZero {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mAR) (L : List (TokL × Nat)) (a : TokL × Nat) (hl : s.L=(.O,0)::(.W,0)::a::L)
    (d : Nat) (R : List (TokR × Nat)) (hr : s.R=(.Z,d)::R) : False := by
  obtain ⟨i,j,p,hi,hp,hPM,hR,hj,hs⟩ :=
    aZeroRightWithLeftTailComesFromA h canonical guarded hm L (.W,0) a hl d R hr
  have hre := macroAtReach hp
  obtain ⟨k,T,hL⟩ := aLeftFromRoot p hre hPM
  have hk : k=0 := by
    cases k with
    | zero => rfl
    | succ k =>
      obtain ⟨b,U,hU⟩ := aAtLeastTwoHasRightOFromRoot p hre guarded hPM ⟨k,T,hL⟩
      rw [hR] at hU
      cases hU
  subst k
  rcases p with ⟨m,S,U⟩
  change m=.mAR at hPM
  change S=_ at hL
  change U=_ at hR
  subst m S U
  have hh : (j%2 == 0)=false := by simp [hj]
  simp only [stepMacro,hh,Bool.false_eq_true,ite_false,Option.some.injEq] at hs
  have he := pushOL1SingleExposes _ _ ((congrArg GLCState.L hs).trans hl)
  obtain ⟨z,V,hV⟩ := wPushAgainLong (2*(j/2)) T
  change pushWL (2*(j/2)+1) (pushWL 1 T)=(.W,0)::a::L at he
  rw [hV] at he
  cases he

private theorem ndRightPushOneNotWord (X R : List (TokR × Nat)) (w : Nat)
    (h : pushOR 1 X=(.W,w)::R) : False := by
  obtain ⟨a,U,hU⟩ := startsO_pushOne X
  rw [h] at hU
  cases hU

theorem bNoResetClockNeedsEarlierB {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mBR) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (w : Nat)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::L) (hr : s.R=(.W,w)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mBR,(.O,3)::L,(.O,0)::(.Z,1)::(.W,w)::R⟩ := by
  cases h with
  | root => cases hr
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hG := guarded _ hre
    have hv := (canonical _ hre).1
    have hAL := aLeftFromRoot _ hre
    have hAO := aAtLeastTwoHasRightOFromRoot _ hre guarded
    have hbad := root_not_bad_b_zero_write _ hre canonical guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | exact (ndRightPushOneNotWord _ _ _ hr).elim
        | (have he := pushOL1TwoExposes _ _ hl
           dsimp only at hr
           rw [he,hr] at hp
           exact (ndAOneWordRightNotZero hp canonical guarded rfl _ (.O,1) rfl 0 _ rfl).elim)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ndRightPushOneNotWord _ _ _ hr).elim
        | (dsimp only at hr
           rw [hr] at hp hbad
           have aux (d : Nat) (hb : ¬BadBZeroWrite ⟨.mBR,T,(.O,d)::(.Z,1)::(.W,w)::R⟩)
               (hx : pushOL 2 (pushZL (d+1) T)=(.O,1)::(.W,0)::(.O,1)::L) :
               d=0 ∧ T=(.O,3)::L := by
             have hO : d=0 ∨ ¬OTop T := by
               cases d with
               | zero => exact Or.inl rfl
               | succ d => exact Or.inr fun ho => hb ⟨rfl,ho,_,_,rfl⟩
             exact ndBeforeZeroToOneFour _ _ _ hv hO (pushTwoExactTail _ _ hx)
           obtain ⟨rfl,rfl⟩ := aux _ hbad hl
           exact ⟨i,rfl,hp⟩)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      exact (ndRightPushOneNotWord _ _ _ hr).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      macro_cases hs into s <;> try contradiction
      all_goals exact (ndRightPushOneNotWord _ _ _ hr).elim

#print axioms bNoResetClockNeedsEarlierB

theorem cNoResetClockNeedsEarlierBOneZero {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mCL) (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::L) (hr : s.R=(.O,k+1)::R) :
    ∃ i w S, i+2=n ∧ MacroAt i ⟨.mBR,(.O,3)::L,(.O,0)::(.Z,1)::(.W,w)::S⟩ ∧
      pushOR 3 (tailWR w S)=(.O,k+1)::R := by
  obtain ⟨j,p,w,S,hj,hp,hM,hL,hR,hr'⟩ := cNoResetClockNeedsBWord h canonical guarded ho hm k _ R hl hr
  obtain ⟨i,hi,hu⟩ := bNoResetClockNeedsEarlierB hp canonical guarded hM L S w hL hR
  exact ⟨i,w,S,by omega,hu,hr'⟩

#print axioms cNoResetClockNeedsEarlierBOneZero

private theorem fFourLeftComesFromWordOne (L T : List (TokL × Nat)) (R : List (TokR × Nat))
    (s : Config) (hv : validSideL ((.O,0)::L)=true)
    (hs : stepMacro ⟨.mFL,(.O,0)::L,R⟩=some s) (hl : s.L=(.O,3)::T) :
    L=(.W,0)::(.O,0)::T := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · simp [stepMacro] at hs
    subst s
    simp at hl
  cases t with
  | O => simp [stepMacro] at hs
  | W =>
    simp [stepMacro] at hs
    subst s
    cases k with
    | succ k => simp [tailWL,pushOL] at hl
    | zero =>
      rcases L with _ | ⟨⟨t,k⟩,L⟩
      · simp [tailWL,pushOL] at hl
      cases t with
      | W => simp [tailWL,pushOL] at hl
      | Z => simp [tailWL,pushOL] at hl
      | O =>
        simp [tailWL,pushOL] at hl
        obtain ⟨hk,rfl⟩ := hl
        have h0 : k=0 := by omega
        simp [h0]
  | Z =>
    simp [stepMacro] at hs
    subst s
    cases k with
    | succ k => simp [tailZL,pushOL] at hl
    | zero =>
      rcases L with _ | ⟨⟨t,k⟩,L⟩
      · simp [tailZL,pushOL] at hl
      cases t with
      | W => simp [tailZL,pushOL] at hl
      | Z => simp [tailZL,pushOL] at hl
      | O =>
        simp [tailZL,pushOL] at hl
        obtain ⟨hk,rfl⟩ := hl
        have hk' : k=2 := by omega
        subst k
        simp [validSideL] at hv

theorem bFourWithLongZeroRightNeedsFOne {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (T : List (TokL × Nat)) (e : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,3)::T) (hr : s.R=(.O,0)::(.Z,e+1)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::T,(.Z,e+1)::R⟩ := by
  cases h with
  | root => simp [macroRoot] at hr
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hreach := macroAtReach hp
    have hb := rightLanguageBeforeObstruction hp canonical guarded hprefix
    have hv := (canonical _ hreach).1
    have hg := guarded _ hreach
    have hO : OTop s.L := ⟨3,T,hl⟩
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr
           rw [hr] at hb
           exact (badZORightAtA _ _ _ _ hb).elim)
        | exact (aWordLeftNonO _ _ hO).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [OTop] at hO; done)
        | (dsimp only at hr
           rw [hr] at hb
           exact (badSecondZORightAtB _ _ _ _ _ hb).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      dsimp only at hl
      rw [hl] at hv
      exact (adjacentL _ _ _ hv).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,L',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change L = _ at hL
      subst L
      have hn : startsOR S=false := by
        rcases S with _ | ⟨⟨t,j⟩,Rt⟩
        · rfl
        cases t with
        | Z => rfl
        | W => rfl
        | O => exact (fGuardNoRightO _ _ _ hg).elim
      rcases ha with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 L' S s rfl hs
        have hS := pushOneOnNonOInv S _ hn (hproj.symm.trans hr)
        have hL := fFourLeftComesFromWordOne L' T S s hv hs hl
        subst S L'
        exact ⟨k,rfl,hp⟩
      · obtain ⟨_,hproj⟩ := fRightProj 2 L' S s rfl hs
        change s.R=pushOR 1 (push01PairsR 1 S) at hproj
        rw [fPairWrite _ hn,hr] at hproj
        simp at hproj

#print axioms bFourWithLongZeroRightNeedsFOne

theorem cNoResetClockNeedsEarlierAWordOne {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mCL) (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::L) (hr : s.R=(.O,k+1)::R) :
    ∃ i w S, i+4=n ∧ MacroAt i
      ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::L,(.O,0)::(.Z,0)::(.W,w)::S⟩ ∧
      pushOR 3 (tailWR w S)=(.O,k+1)::R := by
  obtain ⟨j,w,S,hj,hB,hR⟩ := cNoResetClockNeedsEarlierBOneZero h canonical guarded ho hm k L R hl hr
  have hoj : NoAShortObstructionBefore j := fun i hi u hu => ho i (by omega) u hu
  obtain ⟨l,hl',hF⟩ := bFourWithLongZeroRightNeedsFOne hB canonical guarded hoj rfl L 0 ((.W,w)::S) rfl rfl
  have hol : NoAShortObstructionBefore l := fun i hi u hu => ho i (by omega) u hu
  obtain ⟨i,hi,hA⟩ := fLongRightZeroNeedsA hF canonical guarded hol rfl _ 0 ((.W,w)::S) rfl rfl
  exact ⟨i,w,S,by omega,hA,hR⟩

#print axioms cNoResetClockNeedsEarlierAWordOne
private theorem ndBeforeZeroToOneThree (d : Nat) (L Q : List (TokL × Nat))
    (hv : validSideL L=true) (hO : d=0 ∨ ¬OTop L)
    (h : pushZL (d+1) L=(.W,0)::(.O,0)::Q) :
    d=0 ∧ L=(.O,2)::Q := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · cases d <;> cases h
  cases t with
  | W => cases d <;> cases h
  | Z => cases d <;> cases h
  | O =>
    have hd : d=0 := hO.elim id fun hn => (hn ⟨_,_,rfl⟩).elim
    subst d
    rcases k with _ | _ | k
    · cases h
    · rcases L with _ | ⟨⟨t,k⟩,L⟩
      · cases h
      cases t with
      | O => exact (adjacentL 1 k L hv).elim
      | Z => cases h
      | W => cases h
    · change (.W,0)::(.O,k)::L=(.W,0)::(.O,0)::Q at h
      cases h
      exact ⟨rfl,rfl⟩

private theorem ndTailZToWord (z w : Nat) (K T : List (TokL × Nat))
    (h : tailZL z K=(.W,w)::T) : z=0 ∧ K=(.W,w)::T := by
  cases z
  · exact ⟨rfl,h⟩
  · cases h

theorem aNoResetWordOneNeedsBPair {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hm : s.mode=.mAR) (L : List (TokL × Nat)) (w : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.W,0)::(.O,0)::L) (hr : s.R=(.O,0)::(.Z,0)::(.W,w)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mBR,(.O,2)::L,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,w)::R⟩ := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hre canonical guarded
    have hcZ := cNoZeroLeftFromRoot p hre canonical guarded
    have he := eRightFromRoot p hre guarded
    have hv := (canonical _ hre).1
    have hbad := root_not_bad_b_zero_write _ hre canonical guarded
    have hWide := hwide i (by omega) p hp
    have hAL := aLeftFromRoot p hre
    have hAO := aAtLeastTwoHasRightOFromRoot p hre guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      rename_i _ j Rt hj
      obtain ⟨a,U,hU⟩ := hAL rfl
      cases a with
      | zero =>
        change T=(.O,0)::U at hU
        subst T
        have hL := pushOL1SingleExposes _ _ hl
        obtain ⟨k,V,hV⟩ := wPushAgainLong (2*(j/2)) U
        change pushWL (2*(j/2)+1) (pushWL 1 U)=(.W,0)::(.O,0)::L at hL
        rw [hV] at hL
        cases hL
      | succ a =>
        obtain ⟨b,U,hV⟩ := hAO rfl ⟨a,U,hU⟩
        cases hV
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (simp at hl; done)
        | (dsimp only at hr
           rw [hr] at hp hbad
           have aux (c : Nat)
               (hb : ¬BadBZeroWrite ⟨.mBR,T,(.O,c)::(.Z,0)::(.O,0)::(.Z,0)::(.W,w)::R⟩)
               (hx : pushOL 1 (pushZL (c+1) T)=(.O,0)::(.W,0)::(.O,0)::L) :
               c=0 ∧ T=(.O,2)::L := by
             have hO : c=0 ∨ ¬OTop T := by
               cases c with
               | zero => exact Or.inl rfl
               | succ c => exact Or.inr fun ho => hb ⟨rfl,ho,_,_,rfl⟩
             exact ndBeforeZeroToOneThree _ _ _ hv hO (pushOL1SingleExposes _ _ hx)
           obtain ⟨rfl,rfl⟩ := aux _ hbad hl
           exact ⟨i,rfl,hp⟩)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hcno rfl ⟨_,_,rfl⟩).elim
        | exact (hcZ rfl ⟨_,_,rfl⟩).elim
        | exact (pushOL3NotSingle _ _ hl).elim
        | (simp at hl)
    | mEL =>
      obtain ⟨k,U,hU⟩ := he rfl
      change S=(.W,k)::U at hU
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [pushOR] at hr; done)
        | (obtain ⟨rfl,rfl⟩ := ndTailZToWord _ _ _ _ (pushOL1SingleExposes _ _ hl)
           exact (hWide (Or.inr (Or.inl trivial))).elim)
    | mFL => macro_cases hs into s <;> contradiction

#print axioms aNoResetWordOneNeedsBPair
/-- W_m Z2 W_b with odd actual m at least three. -/
def LargeOddWordTail (L : List (TokL × Nat)) : Prop :=
  match L with
  | (.W,t)::(.Z,1)::(.W,_)::_ => t % 2 = 0 ∧ 2≤t
  | _ => False

def LargeOddEWordTop (L : List (TokL × Nat)) : Prop :=
  match L with
  | (.Z,_)::T => LargeOddWordTail T
  | _ => False

def HasLargeOddEWord : List (TokL × Nat) → Prop
  | [] => False
  | x::T => LargeOddEWordTop (x::T) ∨ HasLargeOddEWord T

private theorem largeEWordTail (x : TokL × Nat) (L : List (TokL × Nat)) :
    HasLargeOddEWord L → HasLargeOddEWord (x::L) := Or.inr

@[simp] private theorem largeEWordO (d : Nat) (L : List (TokL × Nat)) :
    HasLargeOddEWord ((.O,d)::L) ↔ HasLargeOddEWord L := by
  change (False ∨ _) ↔ _
  simp

@[simp] private theorem largeEWordW (d : Nat) (L : List (TokL × Nat)) :
    HasLargeOddEWord ((.W,d)::L) ↔ HasLargeOddEWord L := by
  change (False ∨ _) ↔ _
  simp

private theorem largeEWordZ (d : Nat) (L : List (TokL × Nat)) :
    HasLargeOddEWord ((.Z,d)::L) ↔ LargeOddWordTail L ∨ HasLargeOddEWord L := Iff.rfl

private theorem largeEWordPushO (d : Nat) (L : List (TokL × Nat)) :
    HasLargeOddEWord (pushOL d L) ↔ HasLargeOddEWord L := by
  cases d
  · exact Iff.rfl
  · cases L with
    | nil => simp [pushOL,HasLargeOddEWord]
    | cons h L =>
      obtain ⟨t,k⟩ := h
      cases t <;> simp [pushOL]

private theorem largeEWordPushW (d : Nat) (L : List (TokL × Nat)) :
    HasLargeOddEWord (pushWL d L) → HasLargeOddEWord L := by
  cases d
  · exact id
  · cases L with
    | nil => simp [pushWL,HasLargeOddEWord]
    | cons h L =>
      obtain ⟨t,k⟩ := h
      cases t <;> simp [pushWL]

private theorem largeEWordTailW (d k : Nat) (L : List (TokL × Nat)) :
    HasLargeOddEWord (tailWL k L) → HasLargeOddEWord ((.W,d)::L) := by
  cases k <;> simp [tailWL]

private theorem largeEWordShrink (d k : Nat) (L : List (TokL × Nat))
    (h : HasLargeOddEWord (tailZL d L)) : HasLargeOddEWord ((.Z,k)::L) := by
  cases d
  · exact Or.inr h
  · exact (largeEWordZ k L).mpr ((largeEWordZ _ L).mp h)

private theorem largeEWordSingleZero (L : List (TokL × Nat))
    (h : HasLargeOddEWord (pushZ1L L)) : HasLargeOddEWord L ∨ LargeOddWordTail L := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · exact h.elim
  cases t with
  | W =>
    exact h.elim Or.inr (fun hh => Or.inl hh)
  | Z =>
    exact Or.inl ((largeEWordZ k L).mpr ((largeEWordZ (k+1) L).mp h))
  | O =>
    left
    rcases k with _ | _ | k
    · exact (largeEWordO 0 L).mpr (h.elim (by simp [LargeOddEWordTop,LargeOddWordTail]) (largeEWordO 0 L).mp)
    · exact (largeEWordO 1 L).mpr (largeEWordPushW 1 L h)
    · exact (largeEWordO (k+2) L).mpr ((largeEWordO k L).mp ((largeEWordW 0 _).mp h))

private theorem largeEWordManyZeros (d : Nat) (L : List (TokL × Nat))
    (hn : ¬ OTop L) (h : HasLargeOddEWord (pushZL (d+2) L)) :
    HasLargeOddEWord L ∨ LargeOddWordTail L := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · exact h.elim
  cases t with
  | W => exact ((largeEWordZ _ _).mp h).elim Or.inr Or.inl
  | Z => exact Or.inl ((largeEWordZ _ _).mpr ((largeEWordZ _ _).mp h))
  | O => exact (hn ⟨_,_,rfl⟩).elim

private theorem largeEWordAWrite (L : List (TokL × Nat)) (ha : OTop L)
    (h : HasLargeOddEWord (pushZ1L (pushOL 1 L))) : HasLargeOddEWord L := by
  rcases largeEWordSingleZero _ h with hi|hi
  · exact (largeEWordPushO 1 L).mp hi
  · obtain ⟨k,S,rfl⟩ := ha
    simp [pushOL,LargeOddWordTail] at hi

inductive LargeOddEWordBirth : Config → Prop
  | bInsert (d L R) : LargeOddWordTail L → LargeOddEWordBirth ⟨.mBR,L,(.O,d)::R⟩
  | eInsert (L R) : LargeOddWordTail L → LargeOddEWordBirth ⟨.mEL,(.O,1)::L,R⟩

private theorem largeEWordBWrite (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hb : ¬ BadBZeroWrite ⟨.mBR,L,(.O,d)::R⟩)
    (h : HasLargeOddEWord (pushZL (d+1) L)) :
    HasLargeOddEWord L ∨ LargeOddEWordBirth ⟨.mBR,L,(.O,d)::R⟩ := by
  cases d with
  | zero => exact (largeEWordSingleZero L h).imp id (.bInsert 0 L R)
  | succ d =>  exact (largeEWordManyZeros d L (fun ho => hb ⟨rfl,ho,_,_,rfl⟩) h).imp id (.bInsert (d+1) L R)

private theorem largeEWordEWrite (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : HasLargeOddEWord (pushZ1L (tailOL d L))) :
    HasLargeOddEWord ((.O,d+1)::L) ∨ LargeOddEWordBirth ⟨.mEL,(.O,d+1)::L,R⟩ := by
  rcases largeEWordSingleZero _ h with hi|hi <;> cases d <;> simp [tailOL,LargeOddWordTail] at hi
  · exact Or.inl ((largeEWordO _ _).mpr hi)
  · exact Or.inl ((largeEWordO _ _).mpr hi)
  · exact Or.inr (.eInsert L R hi)

theorem oneStepLargeOddEWordBirth (s t : Config)
    (ha : s.mode = .mAR → OTop s.L)
    (hc : s.mode = .mCL → ¬ ZeroLeft s.L ∧ ¬ ThreeOrMore s.L)
    (hb : ¬ BadBZeroWrite s)
    (hs : stepMacro s = some t) (ht : HasLargeOddEWord t.L) :
    HasLargeOddEWord s.L ∨ LargeOddEWordBirth s := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact ht
      | exact (largeEWordPushO 1 _).mp ht
      | exact largeEWordAWrite _ (ha rfl) (largeEWordPushW _ _ ht)
      | exact largeEWordAWrite _ (ha rfl) (largeEWordPushW _ _ ((largeEWordPushO 1 _).mp ht))
  | mBR =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl ht
      | exact largeEWordBWrite _ _ _ hb ((largeEWordPushO 1 _).mp ht)
      | exact largeEWordBWrite _ _ _ hb ((largeEWordPushO 2 _).mp ht)
      | (simp [HasLargeOddEWord,LargeOddEWordTop] at ht; done)
  | mCL =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact ((hc rfl).1 ⟨_,_,rfl⟩).elim
      | exact ((hc rfl).2 ⟨_,_,rfl⟩).elim
      | exact largeEWordTail _ _ ht
      | exact largeEWordTailW _ _ _ ((largeEWordPushO 3 _).mp ht)
      | (simp [HasLargeOddEWord,LargeOddEWordTop] at ht; done)
  | mEL =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl ht
      | exact Or.inl (largeEWordTail _ _ ht)
      | exact Or.inl (largeEWordTail _ _ (largeEWordTail _ _ ht))
      | exact Or.inl (largeEWordShrink _ _ _ ((largeEWordPushO 1 _).mp ht))
      | exact Or.inl (largeEWordTail _ _ (largeEWordShrink _ _ _ ((largeEWordPushO 1 _).mp ht)))
      | exact largeEWordEWrite _ _ _ ((largeEWordPushO 1 _).mp ht)
      | (simp [HasLargeOddEWord,LargeOddEWordTop] at ht; done)
  | mFL =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl (largeEWordTail _ _ ht)
      | exact Or.inl (largeEWordTail _ _ (largeEWordShrink _ _ _ ((largeEWordPushO 1 _).mp ht)))
      | exact Or.inl (largeEWordTail _ _ (largeEWordTailW _ _ _ ((largeEWordPushO 3 _).mp ht)))
      | (simp [HasLargeOddEWord,LargeOddEWordTop] at ht; done)

#print axioms oneStepLargeOddEWordBirth

theorem largeOddEWordNeedsEarlierBirth {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L = true ∧ validSideR u.R = true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hf : HasLargeOddEWord s.L) :
    ∃ i < n, ∃ t, MacroAt i t ∧ LargeOddEWordBirth t := by
  induction h with
  | root => exact ((largeEWordO _ _).mp hf).elim
  | @next k u v hu hs ih =>
    have hr := macroAtReach hu
    rcases oneStepLargeOddEWordBirth u v (aLeftFromRoot _ hr)
      (fun hm => ⟨cNoZeroLeftFromRoot _ hr canonical guarded hm,cNoLongLeftFromRoot _ hr canonical guarded hm⟩)
      (root_not_bad_b_zero_write _ hr canonical guarded) hs hf with h | h
    · obtain ⟨i,hi,t,ht,hb⟩ := ih h
      exact ⟨i,by omega,t,ht,hb⟩
    · exact ⟨k,by omega,u,hu,h⟩

#print axioms largeOddEWordNeedsEarlierBirth

private theorem ndFZCannotLeaveThree (e : Nat) (L T : List (TokL × Nat))
    (hv : validSideL ((.Z,e)::L)=true)
    (h : pushOL 1 (tailZL e L)=(.O,2)::T) : False := by
  cases e with
  | succ e => cases h
  | zero =>
    rcases L with _ | ⟨⟨t,k⟩,L⟩
    · cases h
    cases t with
    | W => cases h
    | Z => cases h
    | O =>
      have he := (Prod.mk.inj (List.cons.inj h).1).2
      change k+1=2 at he
      have hk : k=1 := by omega
      subst k
      simp [validSideL] at hv

private theorem fPairWithThreeWordInverse (a w : Nat) (L T : List (TokL × Nat)) (R : List (TokR × Nat))
    (s : Config) (ha : a=0 ∨ a=2) (hv : validSideL ((.O,a)::L)=true)
    (hs : stepMacro ⟨.mFL,(.O,a)::L,R⟩=some s)
    (hl : s.L=(.O,2)::(.W,w)::T) : L=(.W,w+1)::T := by
  rcases ha with rfl | rfl <;> macro_cases hs into s <;>
    first
    | (simp at hl; done)
    | exact (ndFZCannotLeaveThree _ _ _ (by simpa [validSideL] using hv) hl).elim
    | exact cWordToThreeWord _ _ _ _ (by simpa [validSideL] using hv) hl

theorem bThreeWordPairNeedsFOrigins {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (w : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,2)::(.W,w)::T) (hr : s.R=(.O,0)::(.Z,0)::(.O,0)::R) :
    ∃ i, i+1=n ∧
      (MacroAt i ⟨.mFL,(.O,0)::(.W,w+1)::T,(.Z,0)::(.O,0)::R⟩ ∨
       MacroAt i ⟨.mFL,(.O,2)::(.W,w+1)::T,R⟩) := by
  cases h with
  | root => simp [macroRoot] at hr
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hreach := macroAtReach hp
    have hRL := rightLanguageBeforeObstruction hp canonical guarded hprefix
    have hv := (canonical _ hreach).1
    have hg := guarded _ hreach
    have hO : OTop s.L := ⟨2,_,hl⟩
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr
           rw [hr] at hRL
           exact (badZORightAtA _ _ _ _ hRL).elim)
        | exact (aWordLeftNonO _ _ hO).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [OTop] at hO; done)
        | (dsimp only at hr
           rw [hr] at hRL
           exact (badSecondZORightAtB _ _ _ _ _ hRL).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      dsimp only at hl
      rw [hl] at hv
      exact (adjacentL _ _ _ hv).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,L',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change L = _ at hL
      subst L
      have hn : startsOR S=false := by
        rcases S with _ | ⟨⟨t,j⟩,Rt⟩
        · rfl
        cases t with
        | Z => rfl
        | W => rfl
        | O => exact (fGuardNoRightO _ _ _ hg).elim
      have hLt := fPairWithThreeWordInverse a w L' T S s ha hv hs hl
      subst L'
      rcases ha with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 _ S s rfl hs
        have hS := pushOneOnNonOInv S _ hn (hproj.symm.trans hr)
        subst S
        exact ⟨k,rfl,Or.inl hp⟩
      · obtain ⟨_,hproj⟩ := fRightProj 2 _ S s rfl hs
        change s.R=pushOR 1 (push01PairsR 1 S) at hproj
        rw [fPairWrite _ hn,hr] at hproj
        have hS := (List.cons.inj (List.cons.inj (List.cons.inj hproj).2).2).2
        subst S
        exact ⟨k,rfl,Or.inr hp⟩

#print axioms bThreeWordPairNeedsFOrigins

theorem fThreeWordPairNeedsBareE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mFL) (w d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,2)::(.W,w)::L) (hr : s.R=(.Z,0)::(.W,d)::R) :
    ∃ i, i+3=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,w+1)::L,(.W,d)::R⟩ := by
  obtain ⟨j,hj,hA⟩ := fThreeRightZeroWordNeedsA h canonical guarded ho hm _ d R hl hr
  cases hA with
  | @next k c _ hc hs =>
    have hre := macroAtReach hc
    obtain ⟨hmode,hL⟩ := aThreeWordFromC c _ w L
      (fun h => ⟨cNoZeroLeftFromRoot c hre canonical guarded h,cNoLongLeftFromRoot c hre canonical guarded h⟩)
      (canonical _ hre).1 hs rfl rfl
    have hR : c.R=(.O,0)::(.W,d)::R := by
      rcases c with ⟨m,T,S⟩
      change m=.mCL at hmode
      change T=_ at hL
      subst m T
      simp only [stepMacro,Option.some.injEq] at hs
      exact congrArg GLCState.R hs
    cases hc with
    | root => cases hmode
    | @next i e c he hstep =>
      have hre := macroAtReach he
      have hB := bWordLeftFromRoot e hre
      have hC := cNoLongLeftFromRoot e hre canonical guarded
      have hE := eRightFromRoot e hre guarded
      have hEP := cWFromE e c (w+1) L hC hB hstep hmode hL
      cases hEP with
      | bare Rt =>
        simp only [stepMacro,Option.some.injEq] at hstep
        have hR' := (congrArg GLCState.R hstep).trans hR
        have hR'' := pushRightOneInv _ _ hR'
        subst Rt
        exact ⟨i,by omega,he⟩
      | afterOne Rt =>
        obtain ⟨u,T,hU⟩ := hE rfl
        change Rt=(.W,u)::T at hU
        subst Rt
        simp only [stepMacro,Option.some.injEq] at hstep
        have hR' := (congrArg GLCState.R hstep).trans hR
        cases hR'

#print axioms fThreeWordPairNeedsBareE

private theorem ndRightPushZOneO (S R : List (TokR × Nat)) (b : Nat)
    (h : pushZ1R S=(.Z,0)::(.O,0)::(.Z,0)::(.W,b)::R) :
    S=(.O,0)::(.Z,0)::(.W,b)::R := by
  rcases S with _ | ⟨⟨t,k⟩,S⟩
  · cases h
  cases t with
  | W => cases h
  | Z => cases h
  | O =>
    rcases k with _ | _ | k
    · exact (List.cons.inj h).2
    · obtain ⟨w,T,hT⟩ := wPushPositive 0 S
      change pushWR 1 S=_ at h
      rw [hT] at h
      cases h
    · cases h

private theorem ndTailORToOneZWord (c b : Nat) (S R : List (TokR × Nat))
    (hv : validSideR ((.O,c)::S)=true)
    (h : tailOR c S=(.O,0)::(.Z,0)::(.W,b)::R) :
    c=1 ∧ S=(.Z,0)::(.W,b)::R := by
  rcases c with _ | _ | c
  · change S=_ at h
    subst S
    exact (adjacentR 0 0 _ hv).elim
  · exact ⟨rfl,(List.cons.inj h).2⟩
  · cases h

private theorem ndTailWRToZWord (w b : Nat) (S R : List (TokR × Nat))
    (h : tailWR w S=(.Z,0)::(.W,b)::R) :
    w=0 ∧ S=(.Z,0)::(.W,b)::R := by
  cases w
  · exact ⟨rfl,h⟩
  · cases h

private theorem ndAddSmallZeroLongWord (c w : Nat) (L Q : List (TokL × Nat))
    (hO : c=0 ∨ ¬OTop L) (hQ : ¬ WordLeft Q)
    (h : pushZL (c+1) L=(.W,w+1)::Q) :
    c=0 ∧ L=(.O,1)::(.W,w)::Q := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · cases c <;> cases h
  cases t with
  | W => cases c <;> cases h
  | Z => cases c <;> cases h
  | O =>
    have hc : c=0 := hO.elim id fun hn => (hn ⟨_,_,rfl⟩).elim
    subst c
    rcases k with _ | _ | k
    · cases h
    · obtain ⟨a,ha,ha'⟩ := pushMoreWordInverse 1 (w+2) L Q (by decide) h hQ
      have hW : a=w+1 := by omega
      subst a
      exact ⟨rfl,congrArg (fun T => (.O,1)::T) ha'⟩
    · cases h

theorem fOneWordPairClockOrigins {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mFL) (w b : Nat) (Q : List (TokL × Nat)) (R : List (TokR × Nat))
    (hQ : ¬ WordLeft Q)
    (hl : s.L=(.O,0)::(.W,w+1)::Q) (hr : s.R=(.Z,0)::(.O,0)::(.Z,0)::(.W,b)::R) :
    ∃ i, i+1=n ∧
      (MacroAt i ⟨.mAR,(.O,0)::(.W,w+1)::Q,(.O,1)::(.Z,0)::(.W,b)::R⟩ ∨
       MacroAt i ⟨.mBR,(.O,1)::(.W,w)::Q,(.O,0)::(.W,0)::(.Z,0)::(.W,b)::R⟩) := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hprefix : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hre := macroAtReach hp
    have hv := (canonical _ hre).2
    have hb := root_not_bad_b_zero_write _ hre canonical guarded
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨rfl,rfl⟩ := ndTailORToOneZWord _ _ _ _ hv (ndRightPushZOneO _ R b hr)
      change L=_ at hl
      subst L
      exact ⟨i,rfl,Or.inl hp⟩
    | mBR =>
      macro_cases hs into s <;> try contradiction
      have he := ndPushOROne _ _ _ (ndRightPushZOneO _ R b hr)
      obtain ⟨rfl,rfl⟩ := ndTailWRToZWord _ _ _ _ he
      have aux (c : Nat) (T : List (TokL × Nat))
          (hb : ¬BadBZeroWrite ⟨.mBR,T,(.O,c)::(.W,0)::(.Z,0)::(.W,b)::R⟩)
          (hl : pushOL 1 (pushZL (c+1) T)=(.O,0)::(.W,w+1)::Q) :
          c=0 ∧ T=(.O,1)::(.W,w)::Q := by
        have hO : c=0 ∨ ¬OTop T := by
          cases c with
          | zero => exact Or.inl rfl
          | succ c => exact Or.inr fun ho => hb ⟨rfl,ho,_,_,rfl⟩
        exact ndAddSmallZeroLongWord _ _ _ _ hO hQ (pushOL1SingleExposes _ _ hl)
      obtain ⟨rfl,hT⟩ := aux _ _ hb hl
      rw [hT] at hp
      exact ⟨i,rfl,Or.inr hp⟩
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,L',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change L=_ at hL
      subst L
      rcases ha with rfl | rfl <;> macro_cases hs into s <;> contradiction

#print axioms fOneWordPairClockOrigins

inductive NoResetOlderInput (t b d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) : Nat → Config → Prop
  | sourceA : NoResetOlderInput t b d L R 3
      ⟨.mAR,(.O,0)::(.W,t+1)::(.Z,1)::(.W,b)::L,(.O,1)::(.Z,0)::(.W,d)::R⟩
  | sourceB : NoResetOlderInput t b d L R 3
      ⟨.mBR,(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L,(.O,0)::(.W,0)::(.Z,0)::(.W,d)::R⟩
  | sourceE : NoResetOlderInput t b d L R 5
      ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::R⟩

theorem aNoResetWordOneNeedsThreeOlderInputs {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hm : s.mode=.mAR) (t b d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.W,0)::(.O,0)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,0)::(.Z,0)::(.W,d)::R) :
    ∃ i u a, i+a=n ∧ MacroAt i u ∧ NoResetOlderInput t b d L R a u := by
  obtain ⟨i,hi,hB⟩ := aNoResetWordOneNeedsBPair h canonical guarded hwide hm _ d R hl hr
  have hoi : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
  obtain ⟨j,hj,hF | hF⟩ := bThreeWordPairNeedsFOrigins hB canonical guarded hoi rfl t _ ((.Z,0)::(.W,d)::R) rfl rfl
  · have hoj : NoAShortObstructionBefore j := fun k hk u hu => ho k (by omega) u hu
    obtain ⟨k,hk,hA | hB⟩ := fOneWordPairClockOrigins hF canonical guarded hoj rfl t d _ R
      (by simp [WordLeft]) rfl rfl
    · exact ⟨k,_,3,by omega,hA,.sourceA⟩
    · exact ⟨k,_,3,by omega,hB,.sourceB⟩
  · have hoj : NoAShortObstructionBefore j := fun k hk u hu => ho k (by omega) u hu
    obtain ⟨k,hk,hE⟩ := fThreeWordPairNeedsBareE hF canonical guarded hoj rfl (t+1) d _ R rfl rfl
    exact ⟨k,_,5,by omega,hE,.sourceE⟩

theorem largerOddNoResetEPayload (t b : Nat) (L : List (TokL × Nat)) (ht : t%2=0) :
    HasLargeOddEWord ((.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L) :=
  Or.inl ⟨by omega, by omega⟩

#print axioms aNoResetWordOneNeedsThreeOlderInputs
#print axioms largerOddNoResetEPayload

theorem cNoResetClockNeedsThreeOlderInputs {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    ∃ i u a d S, i+a+4=n ∧ MacroAt i u ∧ NoResetOlderInput t b d L S a u ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R := by
  obtain ⟨j,d,S,hj,hA,hR⟩ := cNoResetClockNeedsEarlierAWordOne h canonical guarded ho hm k _ R hl hr
  have hoj : NoAShortObstructionBefore j := fun i hi u hu => ho i (by omega) u hu
  have hwidej : MacroPrefixAvoids j (fun u => HasWideZeroWord u.L) := fun i hi u hu => hwide i (by omega) u hu
  obtain ⟨i,u,a,hi,hu,hinput⟩ := aNoResetWordOneNeedsThreeOlderInputs hA canonical guarded hoj hwidej rfl t b d L S rfl rfl
  exact ⟨i,u,a,d,S,by omega,hu,hinput,hR⟩

#print axioms cNoResetClockNeedsThreeOlderInputs

inductive LargeOddWriterAC : Config → Prop
  | viaA (a j b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      a%2=0 → j%2=0 → 3≤a+j+1 →
      LargeOddWriterAC ⟨.mAR,(.O,0)::tailWL a ((.Z,1)::(.W,b)::L),(.W,j)::R⟩
  | viaC (t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      t%2=0 → 2≤t →
      LargeOddWriterAC ⟨.mCL,(.O,0)::(.W,t)::(.Z,1)::(.W,b)::L,R⟩

theorem largeOddBWriterNeedsAC {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mBR) (t b : Nat) (L : List (TokL × Nat)) (ht : t%2=0) (hlarge : 2≤t)
    (hl : s.L=(.W,t)::(.Z,1)::(.W,b)::L) :
    ∃ i u, i+1=n ∧ MacroAt i u ∧ LargeOddWriterAC u := by
  cases h with
  | root => cases hl
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hAO := aAtLeastTwoHasRightOFromRoot _ hre guarded
    have hAL := aLeftFromRoot _ hre
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals try exact (ndNoWordOnPushO 0 _ _ _ hl).elim
      rename_i _ j Rt hj
      obtain ⟨a,U,hU⟩ := hAL rfl
      cases a with
      | zero =>
        change T=(.O,0)::U at hU
        subst T
        have hje : j%2=0 := by simpa using hj
        change pushWL (2*(j/2)) (pushWL 1 U)=(.W,t)::(.Z,1)::(.W,b)::L at hl
        rw [ndAddWord] at hl
        have he : 2*(j/2)+1=j+1 := by omega
        rw [he] at hl
        obtain ⟨a,hsum,hU⟩ := pushMoreWordInverse (j+1) (t+1) U
          ((.Z,1)::(.W,b)::L) (by omega) hl (by simp [WordLeft])
        subst U
        exact ⟨i,_,rfl,hp,.viaA a j b L Rt (by omega) hje (by omega)⟩
      | succ a =>
        obtain ⟨b,U,hV⟩ := hAO rfl ⟨a,U,hU⟩
        cases hV
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first | exact (ndNoWordOnPushO 1 _ _ _ hl).elim | (simp at hl)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      dsimp only at hl
      rw [hl] at hp
      exact ⟨i,_,rfl,hp,.viaC t b L S ht hlarge⟩
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      macro_cases hs into s <;> try contradiction
      all_goals first | exact (ndNoWordOnPushO 0 _ _ _ hl).elim | exact (ndNoWordOnPushO 2 _ _ _ hl).elim | (simp at hl)

def EBigOddAnchorPayload (L : List (TokL × Nat)) : Prop :=
  ∃ T, L=(.O,1)::T ∧ LargeOddWordTail T

inductive LargeOddAnchorFrontier : Config → Prop
  | bInput (s : Config) : LargeOddWriterAC s → LargeOddAnchorFrontier s
  | eSweep (s : Config) : CSweepTo EBigOddAnchorPayload s → LargeOddAnchorFrontier s

private theorem largeOddWordTailShape (L : List (TokL × Nat)) (h : LargeOddWordTail L) :
    ∃ t b T, L=(.W,t)::(.Z,1)::(.W,b)::T ∧ t%2=0 ∧ 2≤t := by
  unfold LargeOddWordTail at h
  split at h
  · exact ⟨_,_,_,rfl,h.1,h.2⟩
  · exact h.elim

theorem largeOddAnchorNeedsEarlierFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hf : HasLargeOddEWord s.L) :
    ∃ i u, i+1<n ∧ MacroAt i u ∧ LargeOddAnchorFrontier u := by
  obtain ⟨j,hj,p,hp,hB⟩ := largeOddEWordNeedsEarlierBirth h canonical guarded hf
  cases hB with
  | bInsert d L R hL =>
    obtain ⟨t,b,T,he,ht,hlarge⟩ := largeOddWordTailShape L hL
    obtain ⟨i,u,hi,hu,hAC⟩ := largeOddBWriterNeedsAC hp canonical guarded rfl t b T ht hlarge he
    exact ⟨i,u,by omega,hu,.bInput _ hAC⟩
  | eInsert L R hL =>
    obtain ⟨i,hi,u,hu,hC⟩ := eEndpointEarlierCSweep hp rfl
      (EPeelsTo.now (show EBigOddAnchorPayload _ from ⟨L,rfl,hL⟩)) canonical guarded
    exact ⟨i,u,by omega,hu,.eSweep _ hC⟩

#print axioms largeOddAnchorNeedsEarlierFrontier

inductive ANakedWTwoClockSupport (t b j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) : Config → Prop
  | large (s : Config) : LargeOddWriterAC s → ANakedWTwoClockSupport t b j L R s
  | small (s : Config) : t=0 → WordSelfRouteInput 0 0 1 b L ((.O,j)::R) s →
      ANakedWTwoClockSupport t b j L R s
  | noReset : ANakedWTwoClockSupport t b j L R
      ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L,(.O,j+1)::R⟩

theorem aNakedWTwoClockNeedsCoupledSupport {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mAR) (t b j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,0)::(.Z,0)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.W,1)::(.O,j)::R) :
    ∃ i u, i<n ∧ MacroAt i u ∧ ANakedWTwoClockSupport t b j L R u := by
  obtain ⟨i,u,d,hi,hu,hInput⟩ := aNakedWTwoClockNeedsOddSweepOrC h canonical guarded hm t b j L R ht hl hr
  cases hInput with
  | bareC => exact ⟨i,_,by omega,hu,.noReset⟩
  | oddSweep a k hk ha hsum =>
    by_cases hz : t=0
    · have ha' : a=0 := by omega
      have hk' : k=0 := by omega
      subst a k
      obtain ⟨l,p,hl',hp,hP⟩ := aSelfSweepRouteNeedsWordInput hu canonical guarded rfl 0 0 1 b L
        ((.O,j)::R) rfl rfl
      exact ⟨l,p,by omega,hp,.small _ hz hP⟩
    · have hlarge : 3≤a+k+1 := by omega
      exact ⟨i,_,by omega,hu,.large _ (.viaA a k b L ((.Z,0)::(.W,1)::(.O,j)::R) ha hk hlarge)⟩

#print axioms aNakedWTwoClockNeedsCoupledSupport

/-- The older A input of a no-reset clock is itself an even-W sweep.
The count under the leading O is reduced by the entire even right word
when pulled back; no lower bound on the remaining left count is assumed. -/
theorem aOlderClockNeedsEvenSweep {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mAR) (t b d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,0)::(.W,t+1)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,1)::(.Z,0)::(.W,d)::R) :
    ∃ i u a j, i+1=n ∧ MacroAt i u ∧ u.mode=.mAR ∧
      u.L=(.O,0)::tailWL a ((.Z,1)::(.W,b)::L) ∧ u.R=(.W,j)::(.O,1)::(.Z,0)::(.W,d)::R ∧
      a%2=0 ∧ j%2=1 ∧ t+2=a+(j+1) := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hre canonical guarded
    have hzno := cNoZeroLeftFromRoot p hre canonical guarded
    have hAO := aAtLeastTwoHasRightOFromRoot p hre guarded
    have hAL := aLeftFromRoot p hre
    have hEW := eRightFromRoot p hre guarded
    have hRV := rightLanguageBeforeObstruction hp canonical guarded (fun j hj u hu => ho j (by omega) u hu)
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      rename_i _ j Rt hj
      obtain ⟨a,U,hU⟩ := hAL rfl
      cases a with
      | zero =>
        change T=(.O,0)::U at hU
        subst T
        have hn : ¬ j%2=0 := by simpa using hj
        have hje : j%2=1 := by omega
        have hL := pushOL1SingleExposes _ _ hl
        change pushWL (2*(j/2)+1) (pushWL 1 U)=(.W,t+1)::(.Z,1)::(.W,b)::L at hL
        rw [wordAddLoop _ _ hje] at hL
        obtain ⟨a,hsum,hU⟩ := pushMoreWordInverse (j+1) (t+2) U
          ((.Z,1)::(.W,b)::L) (by omega) hL (by simp [WordLeft])
        subst U
        dsimp only at hr
        subst Rt
        exact ⟨i,_,a,j,rfl,hp,rfl,rfl,rfl,by omega,hje,hsum⟩
      | succ a =>
        obtain ⟨b,U,hV⟩ := hAO rfl ⟨a,U,hU⟩
        cases hV
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr
           rw [hr] at hRV
           exact (bZThenLongOImpossible _ 0 _ _ hRV).elim)
        | (simp at hl)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hcno rfl ⟨_,_,rfl⟩).elim
        | exact (hzno rfl ⟨_,_,rfl⟩).elim
        | exact (pushOL3NotSingle _ _ hl).elim
        | (simp at hl)
    | mEL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact ((ePushOneOrZeroCannotLong _ _ 0 (hEW rfl)).1 hr).elim
        | exact ((ePushOneOrZeroCannotLong _ _ 0 (hEW rfl)).2 hr).elim
        | (obtain ⟨w,T,hT⟩ := hEW rfl
           change S = _ at hT
           subst S
           simp at hr)
    | mFL => macro_cases hs into s <;> contradiction

#print axioms aOlderClockNeedsEvenSweep

theorem bOlderClockNeedsFOne {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (T : List (TokL × Nat)) (d : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::T) (hr : s.R=(.O,0)::(.W,0)::(.Z,0)::(.W,d)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::T,(.W,0)::(.Z,0)::(.W,d)::R⟩ := by
  cases h with
  | root => simp [macroRoot] at hr
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hreach := macroAtReach hp
    have hb := rightLanguageBeforeObstruction hp canonical guarded hprefix
    have hv := (canonical _ hreach).1
    have hg := guarded _ hreach
    have hO : OTop s.L := ⟨1,T,hl⟩
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr
           rw [hr] at hb
           exact (badZORightAtA _ _ _ _ hb).elim)
        | exact (aWordLeftNonO _ _ hO).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [OTop] at hO; done)
        | (dsimp only at hr
           rw [hr] at hb
           exact (badSecondZORightAtB _ _ _ _ _ hb).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      dsimp only at hl
      rw [hl] at hv
      exact (adjacentL _ _ _ hv).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,L',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change L = _ at hL
      subst L
      have hn : startsOR S=false := by
        rcases S with _ | ⟨⟨t,j⟩,Rt⟩
        · rfl
        cases t with
        | Z => rfl
        | W => rfl
        | O => exact (fGuardNoRightO _ _ _ hg).elim
      rcases ha with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 L' S s rfl hs
        have hS := pushOneOnNonOInv S _ hn (hproj.symm.trans hr)
        have hL := fTwoLeftComesFromX L' T S s hv hs hl
        subst S L'
        exact ⟨k,rfl,hp⟩
      · obtain ⟨_,hproj⟩ := fRightProj 2 L' S s rfl hs
        change s.R=pushOR 1 (push01PairsR 1 S) at hproj
        rw [fPairWrite _ hn,hr] at hproj
        simp at hproj

#print axioms bOlderClockNeedsFOne

private theorem oneWordOverZeroRightInverse (T R : List (TokR × Nat)) (d : Nat)
    (h : pushWR 1 T=(.W,0)::(.Z,0)::(.W,d)::R) :
    T=(.Z,0)::(.W,d)::R := by
  rcases T with _ | ⟨⟨t,k⟩,T⟩
  · cases h
  cases t with
  | W => cases h
  | Z => exact (List.cons.inj h).2
  | O => cases h

private theorem aWriteOneWordOverZero (c d : Nat) (T R : List (TokR × Nat))
    (hv : validSideR ((.O,c)::T)=true)
    (h : pushZ1R (tailOR c T)=(.W,0)::(.Z,0)::(.W,d)::R) :
    c=2 ∧ T=(.Z,0)::(.W,d)::R := by
  rcases c with _ | _ | _ | c
  · exact (writeZeroOnNonOneIsNoW T (notOAfterO 0 T hv) ⟨0,_,h⟩).elim
  · cases h
  · exact ⟨rfl,oneWordOverZeroRightInverse _ _ _ h⟩
  · cases h

private theorem bWriteOneWordOverZero (e d : Nat) (T R : List (TokR × Nat))
    (h : pushZ1R (pushOR 1 (tailWR e T))=(.W,0)::(.Z,0)::(.W,d)::R) :
    e=0 ∧ T=(.O,0)::(.Z,0)::(.W,d)::R := by
  cases e with
  | succ e => cases h
  | zero =>
    change pushZ1R (pushOR 1 T)=_ at h
    rcases T with _ | ⟨⟨t,k⟩,T⟩
    · cases h
    cases t with
    | W => cases h
    | Z => cases h
    | O =>
      cases k with
      | zero => exact ⟨rfl,congrArg (fun U => (.O,0)::U) (oneWordOverZeroRightInverse _ _ _ h)⟩
      | succ k => cases h

private theorem bWriteOneOnOneBeforeX (c : Nat) (T Q : List (TokL × Nat))
    (hO : c=0 ∨ ¬OTop T)
    (h : pushZL (c+1) T=(.Z,0)::(.O,0)::Q) :
    c=0 ∧ T=(.O,0)::Q := by
  rcases T with _ | ⟨⟨t,k⟩,T⟩
  · cases c <;> cases h
  cases t with
  | W => cases c <;> cases h
  | Z => cases c <;> cases h
  | O =>
    have hc : c=0 := hO.elim id fun hn => (hn ⟨_,_,rfl⟩).elim
    subst c
    rcases k with _ | _ | k
    · exact ⟨rfl,(List.cons.inj h).2⟩
    · obtain ⟨w,U,hU⟩ := wLeftPositive 0 T
      change pushWL 1 T=_ at h
      rw [hU] at h
      cases h
    · cases h

theorem fOlderClockNeedsBInput {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mFL) (Q : List (TokL × Nat)) (d : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.Z,0)::(.O,0)::Q) (hr : s.R=(.W,0)::(.Z,0)::(.W,d)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mBR,(.O,0)::Q,(.O,0)::(.W,0)::(.O,0)::(.Z,0)::(.W,d)::R⟩ := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hprefix : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hre := macroAtReach hp
    have hv := (canonical _ hre).2
    have hb := root_not_bad_b_zero_write _ hre canonical guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨rfl,rfl⟩ := aWriteOneWordOverZero _ _ _ _ hv hr
      exact (aOneZTailNoLongRight hp canonical guarded hprefix rfl _ 0 1 _ hl rfl).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨rfl,rfl⟩ := bWriteOneWordOverZero _ _ _ _ hr
      have aux (c : Nat) (T : List (TokL × Nat))
          (hb : ¬BadBZeroWrite ⟨.mBR,T,(.O,c)::(.W,0)::(.O,0)::(.Z,0)::(.W,d)::R⟩)
          (hx : pushOL 1 (pushZL (c+1) T)=(.O,0)::(.Z,0)::(.O,0)::Q) :
          c=0 ∧ T=(.O,0)::Q := by
        have hO : c=0 ∨ ¬OTop T := by
          cases c with
          | zero => exact Or.inl rfl
          | succ c => exact Or.inr fun ho => hb ⟨rfl,ho,_,_,rfl⟩
        exact bWriteOneOnOneBeforeX _ _ _ hO (pushOL1SingleExposes _ _ hx)
      obtain ⟨rfl,hT⟩ := aux _ _ hb hl
      rw [hT] at hp
      exact ⟨i,rfl,hp⟩
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,L',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change T=_ at hL
      subst T
      rcases ha with rfl | rfl <;> macro_cases hs into s <;> contradiction

#print axioms fOlderClockNeedsBInput

theorem bOlderClockNeedsEarlierBInput {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (Q : List (TokL × Nat)) (d : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::Q) (hr : s.R=(.O,0)::(.W,0)::(.Z,0)::(.W,d)::R) :
    ∃ i, i+2=n ∧ MacroAt i ⟨.mBR,(.O,0)::Q,(.O,0)::(.W,0)::(.O,0)::(.Z,0)::(.W,d)::R⟩ := by
  obtain ⟨j,hj,hF⟩ := bOlderClockNeedsFOne h canonical guarded ho hm Q d R hl hr
  have hoj : NoAShortObstructionBefore j := fun i hi u hu => ho i (by omega) u hu
  obtain ⟨i,hi,hB⟩ := fOlderClockNeedsBInput hF canonical guarded hoj rfl Q d R rfl rfl
  exact ⟨i,by omega,hB⟩

#print axioms bOlderClockNeedsEarlierBInput

theorem bOlderNestedClockNeedsFOne {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (T : List (TokL × Nat)) (t d : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.W,t)::T) (hr : s.R=(.O,0)::(.W,0)::(.O,0)::(.Z,0)::(.W,d)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mFL,(.O,0)::(.Z,0)::(.W,t)::T,(.W,0)::(.O,0)::(.Z,0)::(.W,d)::R⟩ := by
  cases h with
  | root => simp [macroRoot] at hr
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hreach := macroAtReach hp
    have hb := rightLanguageBeforeObstruction hp canonical guarded hprefix
    have hv := (canonical _ hreach).1
    have hg := guarded _ hreach
    have hO : OTop s.L := ⟨0,_,hl⟩
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr
           rw [hr] at hb
           exact (badZORightAtA _ _ _ _ hb).elim)
        | exact (aWordLeftNonO _ _ hO).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [OTop] at hO; done)
        | (dsimp only at hr
           rw [hr] at hb
           exact (badSecondZORightAtB _ _ _ _ _ hb).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      dsimp only at hl
      rw [hl] at hv
      exact (adjacentL _ _ _ hv).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,L',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change L = _ at hL
      subst L
      have hn : startsOR S=false := by
        rcases S with _ | ⟨⟨t,j⟩,Rt⟩
        · rfl
        cases t with
        | Z => rfl
        | W => rfl
        | O => exact (fGuardNoRightO _ _ _ hg).elim
      rcases ha with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 L' S s rfl hs
        have hS := pushOneOnNonOInv S _ hn (hproj.symm.trans hr)
        have hL := fPairWithOneWordInverse 0 t L' T S s (Or.inl rfl) hs hl
        subst S L'
        exact ⟨k,rfl,hp⟩
      · obtain ⟨_,hproj⟩ := fRightProj 2 L' S s rfl hs
        change s.R=pushOR 1 (push01PairsR 1 S) at hproj
        rw [fPairWrite _ hn,hr] at hproj
        simp at hproj

#print axioms bOlderNestedClockNeedsFOne

private theorem pushOneWordToOneO (T R : List (TokR × Nat))
    (h : pushWR 1 T=(.W,0)::(.O,0)::R) :
    T=(.O,0)::R := by
  rcases T with _ | ⟨⟨t,k⟩,T⟩
  · cases h
  cases t with
  | W => cases h
  | Z => cases h
  | O => exact (List.cons.inj h).2

private theorem aWriteOneWordBeforeOne (c : Nat) (T R : List (TokR × Nat))
    (hv : validSideR ((.O,c)::T)=true)
    (h : pushZ1R (tailOR c T)=(.W,0)::(.O,0)::R) :
    c=3 ∧ T=R := by
  rcases c with _ | _ | _ | c
  · exact (writeZeroOnNonOneIsNoW T (notOAfterO 0 T hv) ⟨0,_,h⟩).elim
  · cases h
  · have hT := pushOneWordToOneO _ _ h
    subst T
    exact (adjacentR 2 0 _ hv).elim
  · change (.W,0)::(.O,c)::T=(.W,0)::(.O,0)::R at h
    cases h
    exact ⟨rfl,rfl⟩

private theorem bWriteOneWordBeforeOne (e : Nat) (T R : List (TokR × Nat))
    (hv : validSideR ((.W,e)::T)=true)
    (h : pushZ1R (pushOR 1 (tailWR e T))=(.W,0)::(.O,0)::R) :
    e=0 ∧ T=(.O,1)::R := by
  cases e with
  | succ e => cases h
  | zero =>
    change pushZ1R (pushOR 1 T)=_ at h
    rcases T with _ | ⟨⟨t,k⟩,T⟩
    · cases h
    cases t with
    | W => cases h
    | Z => cases h
    | O =>
      cases k with
      | zero =>
        have hT := pushOneWordToOneO _ _ h
        subst T
        have htail : validSideR ((.O,0)::(.O,0)::R)=true := by simpa [validSideR] using hv
        exact (adjacentR 0 0 _ htail).elim
      | succ k =>
        change (.W,0)::(.O,k)::T=(.W,0)::(.O,0)::R at h
        cases h
        exact ⟨rfl,rfl⟩

private theorem fOlderNestedClockNeedsWordHeadB {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mFL) (T : List (TokL × Nat)) (t : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.Z,0)::(.W,t)::T) (hr : s.R=(.W,0)::(.O,0)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mBR,(.W,t)::T,(.O,0)::(.W,0)::(.O,1)::R⟩ := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hprefix : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hre := macroAtReach hp
    have hv := (canonical _ hre).2
    have hb := root_not_bad_b_zero_write _ hre canonical guarded
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨rfl,rfl⟩ := aWriteOneWordBeforeOne _ _ _ hv hr
      exact (aOneZTailNoLongRight hp canonical guarded hprefix rfl _ 0 2 _ hl rfl).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      have hR (c e : Nat) (U : List (TokR × Nat))
          (hv : validSideR ((.O,c)::(.W,e)::U)=true)
          (hr : pushZ1R (pushOR 1 (tailWR e U))=(.W,0)::(.O,0)::R) :=
        bWriteOneWordBeforeOne e U R (by simpa [validSideR] using hv) hr
      obtain ⟨rfl,rfl⟩ := hR _ _ _ hv hr
      have aux (c : Nat) (V : List (TokL × Nat))
          (hb : ¬BadBZeroWrite ⟨.mBR,V,(.O,c)::(.W,0)::(.O,1)::R⟩)
          (hx : pushOL 1 (pushZL (c+1) V)=(.O,0)::(.Z,0)::(.W,t)::T) : c=0 ∧ V=(.W,t)::T := by
        have hO : c=0 ∨ ¬OTop V := by
          cases c with
          | zero => exact Or.inl rfl
          | succ c => exact Or.inr fun ha => hb ⟨rfl,ha,_,_,rfl⟩
        exact bZWriteBeforeFZWord c t V T hO hx
      obtain ⟨rfl,hT⟩ := aux _ _ hb hl
      rw [hT] at hp
      exact ⟨i,rfl,hp⟩
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,L',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change L=_ at hL
      subst L
      rcases ha with rfl | rfl <;> macro_cases hs into s <;> contradiction

#print axioms fOlderNestedClockNeedsWordHeadB

theorem bNontrivialWordHeadCannotRightOneWord {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mBR) (t w : Nat) (a : TokL × Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.W,t)::a::L) (hr : s.R=(.O,0)::(.W,w)::R) : False := by
  cases h with
  | root => cases hl
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hv := (canonical _ hre).2
    have hg := guarded _ hre
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ndNoWordOnPushO 0 _ _ _ hl).elim
        | (have hS := pushRightOneInv _ _ hr
           rw [hS] at hv
           exact (adjacentWordR _ _ _ hv).elim)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first | exact (ndNoWordOnPushO 1 _ _ _ hl).elim | (simp at hl)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      have hS := pushRightOneInv _ _ hr
      have hB := cGuardRightO _ _ hg
      change ∃ d Rt, S=(.O,d)::Rt at hB
      rw [hS] at hB
      obtain ⟨d,Rt,hR⟩ := hB
      cases hR
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      macro_cases hs into s <;> try contradiction
      all_goals first | exact (ndNoWordOnPushO 0 _ _ _ hl).elim | exact (ndNoWordOnPushO 2 _ _ _ hl).elim | (simp at hl)

theorem noOlderBClockOnShortPrefix {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (t b d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,0)::(.W,0)::(.Z,0)::(.W,d)::R) : False := by
  obtain ⟨j,hj,hB⟩ := bOlderClockNeedsEarlierBInput h canonical guarded ho hm _ d R hl hr
  have hoj : NoAShortObstructionBefore j := fun k hk u hu => ho k (by omega) u hu
  obtain ⟨k,hk,hF⟩ := bOlderNestedClockNeedsFOne hB canonical guarded hoj rfl _ t d R rfl rfl
  have hok : NoAShortObstructionBefore k := fun l hl u hu => ho l (by omega) u hu
  obtain ⟨l,hl',hB'⟩ := fOlderNestedClockNeedsWordHeadB hF canonical guarded hok rfl _ t _ rfl rfl
  exact bNontrivialWordHeadCannotRightOneWord hB' canonical guarded rfl t 0 (.Z,1) _ _ rfl rfl

inductive NoResetOlderSurvivor (t b d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) : Nat → Config → Prop
  | evenSweep (a j : Nat) : a%2=0 → j%2=1 → t+2=a+(j+1) →
      NoResetOlderSurvivor t b d L R 4
        ⟨.mAR,(.O,0)::tailWL a ((.Z,1)::(.W,b)::L),(.W,j)::(.O,1)::(.Z,0)::(.W,d)::R⟩
  | largeE : NoResetOlderSurvivor t b d L R 5
      ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::R⟩

theorem cNoResetClockNeedsTwoOlderInputs {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    ∃ i u a d S, i+a+4=n ∧ MacroAt i u ∧ NoResetOlderSurvivor t b d L S a u ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R := by
  obtain ⟨i,u,a,d,S,hi,hu,hInput,hR⟩ :=
    cNoResetClockNeedsThreeOlderInputs h canonical guarded ho hwide hm k t b L R hl hr
  have hoi : NoAShortObstructionBefore i := fun j hj v hv => ho j (by omega) v hv
  cases hInput with
  | sourceA =>
    obtain ⟨j,v,a,k,hj,hv,hA,hL,hRight,ha,hk,hsum⟩ :=
      aOlderClockNeedsEvenSweep hu canonical guarded hoi rfl t b d L S ht rfl rfl
    rcases v with ⟨m,V,W⟩
    change m=.mAR at hA
    change V=_ at hL
    change W=_ at hRight
    subst m V W
    exact ⟨j,_,4,d,S,by omega,hv,.evenSweep a k ha hk hsum,hR⟩
  | sourceB =>
    exact (noOlderBClockOnShortPrefix hu canonical guarded hoi rfl t b d L S rfl rfl).elim
  | sourceE =>
    exact ⟨i,_,5,d,S,by omega,hu,.largeE,hR⟩

#print axioms noOlderBClockOnShortPrefix
#print axioms cNoResetClockNeedsTwoOlderInputs

inductive EvenClockWordHeadInput (t h w : Nat) (Q : List (TokL × Nat)) (R : List (TokR × Nat)) : Config → Prop
  | bInsertZero : t=0 →
      EvenClockWordHeadInput t h w Q R ⟨.mBR,(.W,w)::Q,(.O,1)::(.Z,0)::(.W,h)::R⟩
  | bAddWord (p : Nat) : t=p+1 →
      EvenClockWordHeadInput t h w Q R ⟨.mBR,(.O,1)::tailWL p ((.Z,1)::(.W,w)::Q),(.O,0)::(.Z,0)::(.W,h)::R⟩
  | eInsertZero : t=0 →
      EvenClockWordHeadInput t h w Q R ⟨.mEL,(.O,1)::(.Z,0)::(.W,w)::Q,(.W,h)::R⟩
  | eAddWord (p : Nat) : t=p+1 →
      EvenClockWordHeadInput t h w Q R ⟨.mEL,(.O,3)::tailWL p ((.Z,1)::(.W,w)::Q),(.W,h)::R⟩

theorem aEvenClockWordHeadNeedsInput {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mAR) (t hW w : Nat) (Q : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::tailWL t ((.Z,1)::(.W,w)::Q))
    (hr : s.R=(.W,hW)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ EvenClockWordHeadInput t hW w Q R p := by
  obtain ⟨a,c,T,hT⟩ := zeroWordHasTwoEntries t w Q
  have hL : s.L=(.O,0)::a::c::T := hl.trans (congrArg (fun T => (.O,0)::T) hT)
  obtain ⟨i,p,hi,hp,hmode,hs⟩ := aWordRightWithLeftTailComesFromBE h canonical guarded hm T a c hL hW _ hr
  have hreach := macroAtReach hp
  have hbad := root_not_bad_b_zero_write _ hreach canonical guarded
  have hz := bZeroLeftFromRoot _ hreach guarded
  have he := eRightFromRoot _ hreach guarded
  have hv := (canonical _ hreach).1
  rcases p with ⟨m,L,S⟩
  rcases hmode with hmP | hmP
  · change m=.mBR at hmP
    subst m
    macro_cases hs into s <;> try contradiction
    all_goals first
      | (simp at hr; done)
      | (rw [hT] at hl
         simp at hl
         done)
      | (dsimp only at hr
         rw [hr] at hp hbad hz
         have hAux (d : Nat)
             (hb : ¬BadBZeroWrite ⟨.mBR,L,(.O,d)::(.Z,0)::(.W,hW)::R⟩)
             (hz : (.mBR : ListCounterMode)=.mBR → ZeroLeft L →
                ∃ n Rt, (.O,d)::(.Z,0)::(.W,hW)::R = (.O,n+1)::Rt)
             (hl : pushOL 1 (pushZL (d+1) L) = (.O,0)::tailWL t ((.Z,1)::(.W,w)::Q)) :
             (t=0 ∧ d=1 ∧ L=(.W,w)::Q) ∨ ∃ p, t=p+1 ∧ d=0 ∧ L=(.O,1)::tailWL p ((.Z,1)::(.W,w)::Q) := by
           have hO : d=0 ∨ ¬OTop L := by
             cases d with
             | zero => exact Or.inl rfl
             | succ d => exact Or.inr fun ho => hb ⟨rfl,ho,_,_,rfl⟩
           have hZ : d=0 → ¬ZeroLeft L := by
             rintro rfl h
             obtain ⟨n,S,hS⟩ := hz rfl h
             simp at hS
           exact bWriteSelfRouteInverse d t w L Q hO hZ hl
         rcases hAux _ hbad hz hl with ⟨ht,rfl,rfl⟩ | ⟨p,ht,rfl,rfl⟩
         · exact ⟨i,_,hi,hp,.bInsertZero ht⟩
         · exact ⟨i,_,hi,hp,.bAddWord p ht⟩)
  · change m=.mEL at hmP
    subst m
    macro_cases hs into s <;> try contradiction
    all_goals first
      | exact (pushOneNeverRightZero _ _ _ hr).elim
      | (obtain ⟨j,U,hU⟩ := startsO_pushOne _
         dsimp only at hr
         rw [hr] at hU
         cases hU)
      | (dsimp only at hr
         rw [hr] at hp
         rcases eWriteSelfRouteInverse _ t w _ Q hv hl with ⟨ht,rfl,rfl⟩ | ⟨p,ht,rfl,rfl⟩
         · exact ⟨i,_,hi,hp,.eInsertZero ht⟩
         · exact ⟨i,_,hi,hp,.eAddWord p ht⟩)

#print axioms aEvenClockWordHeadNeedsInput

theorem bWithRightPairZeroWordNeedsFOne {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (T : List (TokL × Nat)) (w : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::T) (hr : s.R=(.O,0)::(.Z,0)::(.W,w)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::T,(.Z,0)::(.W,w)::R⟩ := by
  cases h with
  | root => simp [macroRoot] at hr
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hreach := macroAtReach hp
    have hb := rightLanguageBeforeObstruction hp canonical guarded hprefix
    have hv := (canonical _ hreach).1
    have hg := guarded _ hreach
    have hO : OTop s.L := ⟨1,T,hl⟩
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr
           rw [hr] at hb
           exact (badZORightAtA _ _ _ _ hb).elim)
        | exact (aWordLeftNonO _ _ hO).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [OTop] at hO; done)
        | (dsimp only at hr
           rw [hr] at hb
           exact (badSecondZORightAtB _ _ _ _ _ hb).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      dsimp only at hl
      rw [hl] at hv
      exact (adjacentL _ _ _ hv).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,L',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change L = _ at hL
      subst L
      have hn : startsOR S=false := by
        rcases S with _ | ⟨⟨t,j⟩,Rt⟩
        · rfl
        cases t with
        | Z => rfl
        | W => rfl
        | O => exact (fGuardNoRightO _ _ _ hg).elim
      rcases ha with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 L' S s rfl hs
        have hS := pushOneOnNonOInv S _ hn (hproj.symm.trans hr)
        have hL := fTwoLeftComesFromX L' T S s hv hs hl
        subst S L'
        exact ⟨k,rfl,hp⟩
      · obtain ⟨_,hproj⟩ := fRightProj 2 L' S s rfl hs
        change s.R=pushOR 1 (push01PairsR 1 S) at hproj
        rw [fPairWrite _ hn,hr] at hproj
        simp at hproj

private theorem restoreLongerWordAny (e d : Nat) (Rt R : List (TokR × Nat))
    (hv : validSideR ((.W,e)::Rt)=true)
    (h : pushZ1R (pushOR 1 (tailWR e Rt))=(.Z,0)::(.O,0)::(.W,d)::R) :
    e=d+1 ∧ Rt=R := by
  have he := restoreAfterZPushOneAny _ _ h
  cases e with
  | zero =>
    change Rt=_ at he
    subst Rt
    exact (adjacentWordR _ _ _ hv).elim
  | succ e =>
    change (.W,e)::Rt=(.W,d)::R at he
    cases he
    exact ⟨rfl,rfl⟩

theorem noFOneZeroWordRightPairWord {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mFL) (w d : Nat) (a : TokL × Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.Z,0)::(.W,w)::a::L) (hr : s.R=(.Z,0)::(.O,0)::(.W,d)::R) : False := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hreach := macroAtReach hp
    have hv := (canonical _ hreach).2
    have hbad := root_not_bad_b_zero_write _ hreach canonical guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨rfl,rfl⟩ := restoreLongerOneAny _ _ _ hv hr
      exact aOneZTailNoLongRight hp canonical guarded hprefix rfl _ 0 0 _ hl rfl
    | mBR =>
      macro_cases hs into s <;> try contradiction
      have aux (c e : Nat) (T : List (TokL × Nat)) (Rt : List (TokR × Nat))
          (hbad : ¬BadBZeroWrite ⟨.mBR,T,(.O,c)::(.W,e)::Rt⟩)
          (hv : validSideR ((.O,c)::(.W,e)::Rt)=true)
          (hL : pushOL 1 (pushZL (c+1) T)=(.O,0)::(.Z,0)::(.W,w)::a::L)
          (hR : pushZ1R (pushOR 1 (tailWR e Rt))=(.Z,0)::(.O,0)::(.W,d)::R) :
          c=0 ∧ T=(.W,w)::a::L ∧ e=d+1 ∧ Rt=R := by
        have hno : c=0 ∨ ¬OTop T := by
          cases c with
          | zero => exact Or.inl rfl
          | succ c => exact Or.inr fun ht => hbad ⟨rfl,ht,_,_,rfl⟩
        obtain ⟨rfl,rfl⟩ := bZWriteBeforeFZWord c w T _ hno hL
        obtain ⟨rfl,rfl⟩ := restoreLongerWordAny e d Rt R (by simpa [validSideR] using hv) hR
        exact ⟨rfl,rfl,rfl,rfl⟩
      obtain ⟨rfl,hT,rfl,rfl⟩ := aux _ _ _ _ hbad hv hl hr
      exact bNontrivialWordHeadCannotRightOneWord hp canonical guarded rfl w (d+1) a L _ hT rfl
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨k',S',he,hS⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change T=_ at he
      subst T
      rcases hS with rfl | rfl <;> macro_cases hs into s <;> contradiction


private theorem pushZeroAfterOneNeverZeroWord (S R : List (TokR × Nat)) (w : Nat) :
    pushZ1R (pushOR 1 S) ≠ (.Z,0)::(.W,w)::R := by
  intro h
  rcases S with _ | ⟨⟨t,k⟩,S⟩
  · cases h
  cases t with
  | W => cases h
  | Z => cases h
  | O =>
    cases k with
    | zero => exact (pushOneWNeverZ _ _ _ h).elim
    | succ k => cases h

theorem fOneRightZeroWordNeedsA {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mFL) (L : List (TokL × Nat)) (w : Nat) (R : List (TokR × Nat))
    (hl : s.L=L) (hr : s.R=(.Z,0)::(.W,w)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mAR,L,(.O,0)::(.W,w)::R⟩ := by
  cases h with
  | root => cases hm
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨rfl,rfl⟩ := restoreRightOneBeforeWord _ w _ R hr
      change T=_ at hl
      subst T
      exact ⟨k,rfl,hp⟩
    | mBR =>
      macro_cases hs into s <;> try contradiction
      exact (pushZeroAfterOneNeverZeroWord _ _ _ hr).elim
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,T',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change T=_ at hL
      subst T
      rcases ha with rfl | rfl <;> macro_cases hs into s <;> contradiction

theorem noEvenSweepPositiveBInput {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hm : s.mode=.mBR) (p b w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (hp : p%2=1)
    (hl : s.L=(.O,1)::tailWL p ((.Z,1)::(.W,b)::L))
    (hr : s.R=(.O,0)::(.Z,0)::(.W,w)::R) : False := by
  cases p with
  | zero => omega
  | succ t =>
    obtain ⟨i,hi,hF⟩ := bWithRightPairZeroWordNeedsFOne h canonical guarded ho hm _ w R hl hr
    have hoi : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    obtain ⟨j,hj,hA⟩ := fOneRightZeroWordNeedsA hF canonical guarded hoi rfl _ w R rfl rfl
    have hoj : NoAShortObstructionBefore j := fun k hk u hu => ho k (by omega) u hu
    have hpj : MacroPrefixAvoids j (fun u => HasPairObstruction u.L) := fun k hk u hu => hpair k (by omega) u hu
    obtain ⟨k,hk,hB⟩ := aOneXAtOneRightNeedsBPair hA canonical guarded hoj hpj rfl _ ((.W,w)::R) rfl rfl
    have hok : NoAShortObstructionBefore k := fun l hl u hu => ho l (by omega) u hu
    obtain ⟨l,hl',hF' | hF'⟩ := bOneWordPairNeedsFOrigins hB canonical guarded hok rfl t _ ((.W,w)::R) rfl rfl
    · have hol : NoAShortObstructionBefore l := fun m hm u hu => ho m (by omega) u hu
      exact noFOneZeroWordRightPairWord hF' canonical guarded hol rfl t w (.Z,1) _ R rfl rfl
    · have hol : NoAShortObstructionBefore l := fun m hm u hu => ho m (by omega) u hu
      exact fThreeCannotHaveRightWord hF' canonical guarded hol rfl _ rfl ⟨w,R,rfl⟩

#print axioms noEvenSweepPositiveBInput

inductive NoResetNineOlderInput (t b d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) : Config → Prop
  | zeroB : NoResetNineOlderInput t b d L R
      ⟨.mBR,(.W,b)::L,(.O,1)::(.Z,0)::(.W,t+1)::(.O,1)::(.Z,0)::(.W,d)::R⟩
  | zeroE : NoResetNineOlderInput t b d L R
      ⟨.mEL,(.O,1)::(.Z,0)::(.W,b)::L,(.W,t+1)::(.O,1)::(.Z,0)::(.W,d)::R⟩
  | wordE (p j : Nat) : p%2=1 → j%2=1 → t+2=p+1+(j+1) →
      NoResetNineOlderInput t b d L R
        ⟨.mEL,(.O,3)::tailWL p ((.Z,1)::(.W,b)::L),(.W,j)::(.O,1)::(.Z,0)::(.W,d)::R⟩
  | largeE : NoResetNineOlderInput t b d L R
      ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::R⟩

theorem cNoResetClockNeedsNineOlderInput {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    ∃ i u d S, i+9=n ∧ MacroAt i u ∧ NoResetNineOlderInput t b d L S u ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R := by
  obtain ⟨i,u,a,d,S,hi,hu,hInput,hR⟩ :=
    cNoResetClockNeedsTwoOlderInputs h canonical guarded ho hwide hm k t b L R ht hl hr
  cases hInput with
  | largeE => exact ⟨i,_,d,S,by omega,hu,.largeE,hR⟩
  | evenSweep a j ha hj hsum =>
    obtain ⟨l,v,hl',hv,hV⟩ :=
      aEvenClockWordHeadNeedsInput hu canonical guarded rfl a j b L ((.O,1)::(.Z,0)::(.W,d)::S) rfl rfl
    cases hV with
    | bInsertZero ha' =>
      have hj' : j=t+1 := by omega
      subst j
      exact ⟨l,_,d,S,by omega,hv,.zeroB,hR⟩
    | eInsertZero ha' =>
      have hj' : j=t+1 := by omega
      subst j
      exact ⟨l,_,d,S,by omega,hv,.zeroE,hR⟩
    | bAddWord p hp =>
      have hol : NoAShortObstructionBefore l := fun m hm u hu => ho m (by omega) u hu
      have hpl : MacroPrefixAvoids l (fun u => HasPairObstruction u.L) := fun m hm u hu => hpair m (by omega) u hu
      exact (noEvenSweepPositiveBInput hv canonical guarded hol hpl rfl p b j L _ (by omega) rfl rfl).elim
    | eAddWord p hp =>
      exact ⟨l,_,d,S,by omega,hv,.wordE p j (by omega) hj (by omega),hR⟩

#print axioms cNoResetClockNeedsNineOlderInput

theorem eNonresetOHeadNeedsBareWord {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mEL) (q w v : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,q)::L) (hr : s.R=(.W,w)::(.O,v)::R) :
    ∃ i p g j, i+1=n ∧ MacroAt i p ∧ p.mode=.mEL ∧
      p.L=(.W,j)::(.O,q)::L ∧ p.R=(.W,g)::(.O,v)::R ∧ w=g+j+1 := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hre canonical guarded
    have hv := (canonical _ hre).1
    have hEW := eRightFromRoot p hre guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR => macro_cases hs into s <;> contradiction
    | mBR => macro_cases hs into s <;> contradiction
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hcno rfl ⟨_,_,rfl⟩).elim
        | (dsimp only at hl
           rw [hl] at hv
           exact (adjacentL _ _ _ hv).elim)
    | mEL =>
      obtain ⟨g,Rt,hR⟩ := hEW rfl
      change S=(.W,g)::Rt at hR
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (rename_i _ e LL
           dsimp only at hl
           rw [hl] at hp
           change (.W,g+e+1)::Rt=(.W,w)::(.O,v)::R at hr
           have hsum := (Prod.mk.inj (List.cons.inj hr).1).2
           have htail := (List.cons.inj hr).2
           subst Rt
           exact ⟨i,_,g,e,rfl,hp,rfl,rfl,rfl,hsum.symm⟩)
        | (change (.W,_)::(.Z,0)::(.W,g)::Rt=(.W,w)::(.O,v)::R at hr
           cases hr)
    | mFL => macro_cases hs into s <;> contradiction

theorem eNonresetWordHeadNeedsC {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mEL) (j w v : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.W,j)::L) (hr : s.R=(.W,w)::(.O,v)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ p.mode=.mCL ∧ p.L=(.O,1)::(.W,j)::L ∧
      pushZ1R (pushOR 1 p.R)=(.W,w)::(.O,v)::R := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hre canonical guarded
    have hv := (canonical _ hre).1
    have hEW := eRightFromRoot p hre guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR => macro_cases hs into s <;> contradiction
    | mBR => macro_cases hs into s <;> contradiction
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hcno rfl ⟨_,_,rfl⟩).elim
        | exact ⟨i,_,rfl,hp,rfl,congrArg (fun T => (.O,1)::T) hl,hr⟩
    | mEL =>
      obtain ⟨g,Rt,hR⟩ := hEW rfl
      change S=(.W,g)::Rt at hR
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (change (.W,_)::(.Z,0)::(.W,g)::Rt=(.W,w)::(.O,v)::R at hr; cases hr)
        | (dsimp only at hl
           rw [hl] at hv
           simp [validSideL] at hv)
    | mFL => macro_cases hs into s <;> contradiction

inductive CBeforeOlderBareEStrip (g v : Nat) (R : List (TokR × Nat)) : List (TokR × Nat) → Prop
  | longO : g=0 → CBeforeOlderBareEStrip g v R ((.O,v+1)::R)
  | word (p : Nat) : g=p+1 → CBeforeOlderBareEStrip g v R ((.O,0)::(.W,p)::(.O,v)::R)

private theorem cBeforeOlderBareEInverse (g v : Nat) (T R : List (TokR × Nat))
    (ho : StartsO T) (hv : validSideR T=true)
    (hr : pushZ1R (pushOR 1 T)=(.W,g)::(.O,v)::R) :
    CBeforeOlderBareEStrip g v R T := by
  obtain ⟨d,S,rfl⟩ := ho
  cases d with
  | zero =>
    change pushWR 1 S=(.W,g)::(.O,v)::R at hr
    rcases S with _ | ⟨⟨t,k⟩,S⟩
    · cases hr
    cases t with
    | O => exact (adjacentR 0 k _ hv).elim
    | Z => cases hr
    | W =>
      change (.W,k+1)::S = _ at hr
      have hg := (Prod.mk.inj (List.cons.inj hr).1).2
      have hS := (List.cons.inj hr).2
      subst S
      exact .word k hg.symm
  | succ d =>
    change (.W,0)::(.O,d)::S=(.W,g)::(.O,v)::R at hr
    obtain ⟨hg,hrest⟩ := List.cons.inj hr
    cases hg
    cases hrest
    exact .longO rfl

theorem eOlderWordClockNeedsEarlierC {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mEL) (q w v : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,q)::L) (hr : s.R=(.W,w)::(.O,v)::R) :
    ∃ i p g j, i+2=n ∧ MacroAt i p ∧ p.mode=.mCL ∧
      p.L=(.O,1)::(.W,j)::(.O,q)::L ∧ CBeforeOlderBareEStrip g v R p.R ∧ w=g+j+1 := by
  obtain ⟨j,u,g,m,hj,hu,hm',hL,hR,hsum⟩ :=
    eNonresetOHeadNeedsBareWord h canonical guarded hm q w v L R hl hr
  obtain ⟨i,p,hi,hp,hC,hLeft,hRight⟩ :=
    eNonresetWordHeadNeedsC hu canonical guarded hm' m g v _ R hL hR
  have hre := macroAtReach hp
  have hG := guarded _ hre
  rw [hC] at hG
  have hO := cGuardRightO _ _ hG
  have hRight' := cBeforeOlderBareEInverse g v _ R hO (canonical _ hre).2 hRight
  exact ⟨i,p,g,m,by omega,hp,hC,hLeft,hRight',hsum⟩

#print axioms eOlderWordClockNeedsEarlierC

inductive NoResetEarlierWideClock (t b d : Nat) (L : List (TokL × Nat)) (S : List (TokR × Nat)) :
    Nat → Config → Prop
  | zeroB : NoResetEarlierWideClock t b d L S 9
      ⟨.mBR,(.W,b)::L,(.O,1)::(.Z,0)::(.W,t+1)::(.O,1)::(.Z,0)::(.W,d)::S⟩
  | largeE : NoResetEarlierWideClock t b d L S 9
      ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩
  | zeroC (g j : Nat) (R : List (TokR × Nat)) : t+1=g+j+1 →
      CBeforeOlderBareEStrip g 1 ((.Z,0)::(.W,d)::S) R →
      NoResetEarlierWideClock t b d L S 11
        ⟨.mCL,(.O,1)::(.W,j)::(.O,1)::(.Z,0)::(.W,b)::L,R⟩
  | wordC (p g j : Nat) (R : List (TokR × Nat)) : p%2=1 → (g+j+1)%2=1 →
      t+2=p+1+(g+j+1+1) → CBeforeOlderBareEStrip g 1 ((.Z,0)::(.W,d)::S) R →
      NoResetEarlierWideClock t b d L S 11
        ⟨.mCL,(.O,1)::(.W,j)::(.O,3)::tailWL p ((.Z,1)::(.W,b)::L),R⟩

theorem cNoResetClockNeedsEarlierWideClock {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    ∃ i u a d S, i+a=n ∧ MacroAt i u ∧ NoResetEarlierWideClock t b d L S a u ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R := by
  obtain ⟨i,u,d,S,hi,hu,hInput,hR⟩ :=
    cNoResetClockNeedsNineOlderInput h canonical guarded ho hwide hpair hm k t b L R ht hl hr
  cases hInput with
  | zeroB => exact ⟨i,_,9,d,S,hi,hu,.zeroB,hR⟩
  | largeE => exact ⟨i,_,9,d,S,hi,hu,.largeE,hR⟩
  | zeroE =>
    obtain ⟨l,v,g,j,hl',hv,hC,hLeft,hRight,hSum⟩ :=
      eOlderWordClockNeedsEarlierC hu canonical guarded rfl 1 (t+1) 1 _ ((.Z,0)::(.W,d)::S) rfl rfl
    rcases v with ⟨m,T,U⟩
    change m=.mCL at hC
    change T=_ at hLeft
    subst m T
    exact ⟨l,_,11,d,S,by omega,hv,.zeroC g j U hSum hRight,hR⟩
  | wordE p w hp hw hsum =>
    obtain ⟨l,v,g,j,hl',hv,hC,hLeft,hRight,hSum⟩ :=
      eOlderWordClockNeedsEarlierC hu canonical guarded rfl 3 w 1 _ ((.Z,0)::(.W,d)::S) rfl rfl
    rcases v with ⟨m,T,U⟩
    change m=.mCL at hC
    change T=_ at hLeft
    subst m T
    exact ⟨l,_,11,d,S,by omega,hv,.wordC p g j U hp (by omega) (by omega) hRight,hR⟩

#print axioms cNoResetClockNeedsEarlierWideClock

private def zeroClockRightDfa (r : Fin 22) (d : Nat) : Fin 22 :=
  dfaStepRec
    (dfaStepRec
      (dfaStepRec (dfaStepRec (dfaStepRec (dfaStepRec r .W d) .Z 0) .O 1) .W 1) .Z 0) .O 0

private theorem zeroClockARejectsCore : ∀ l : Fin 8, ∀ r : Fin 22, ∀ d e : Bool,
    accMode .mAR l (dfaStepRec (zeroClockRightDfa r (if d then 0 else 1)) .W (if e then 0 else 1)) = false := by
  decide

private theorem zeroClockARejects (L : List (TokL × Nat)) (e t d : Nat) (R : List (TokR × Nat)) :
    accMode .mAR (dfaL L)
      (dfaR ((.W,e)::(.O,0)::(.Z,0)::(.W,t+1)::(.O,1)::(.Z,0)::(.W,d)::R)) = false := by
  cases d <;> cases e
  · exact zeroClockARejectsCore _ _ true true
  · exact zeroClockARejectsCore _ _ true false
  · exact zeroClockARejectsCore _ _ false true
  · exact zeroClockARejectsCore _ _ false false

private theorem zeroClockEmptyBRejectsCore : ∀ r : Fin 22, ∀ d : Bool, ∀ c : Fin 4,
    accMode .mBR 0
      (dfaStepRec (dfaStepRec (zeroClockRightDfa r (if d then 0 else 1)) .W 1) .O c.val) = false := by
  decide

private theorem zeroClockEmptyBRejects (c e t d : Nat) (R : List (TokR × Nat)) :
    accMode .mBR 0
      (dfaR ((.O,c)::(.W,e+1)::(.O,0)::(.Z,0)::(.W,t+1)::(.O,1)::(.Z,0)::(.W,d)::R)) = false := by
  have aux (x : Fin 22) (b : Bool) :
      accMode .mBR 0 (dfaStepRec (dfaStepRec (zeroClockRightDfa x (if b then 0 else 1)) .W 1) .O c) = false := by
    rcases c with _ | _ | c
    · exact zeroClockEmptyBRejectsCore _ b 0
    · exact zeroClockEmptyBRejectsCore _ b 1
    · by_cases h : c%2 == 0
      · simpa [dfaStepRec,h] using zeroClockEmptyBRejectsCore x b 2
      · have hh : (c%2 == 0)=false := Bool.eq_false_iff.mpr h
        simpa [dfaStepRec,hh] using zeroClockEmptyBRejectsCore x b 3
  cases d
  · exact aux _ true
  · exact aux _ false

private theorem pushRightTwoInv (S R : List (TokR × Nat))
    (h : pushOR 1 S=(.O,1)::R) : S=(.O,0)::R := by
  rcases S with _ | ⟨⟨t,k⟩,S⟩
  · cases h
  cases t with
  | W => cases h
  | Z => cases h
  | O =>
    cases k with
    | zero => exact congrArg (fun T => (.O,0)::T) (List.cons.inj h).2
    | succ k => cases h

theorem bZeroWideClockNeedsEarlierC {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mBR) (t b d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.W,b)::L)
    (hr : s.R=(.O,1)::(.Z,0)::(.W,t+1)::(.O,1)::(.Z,0)::(.W,d)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mCL,(.O,0)::(.W,b)::L,(.O,0)::(.Z,0)::(.W,t+1)::(.O,1)::(.Z,0)::(.W,d)::R⟩ := by
  cases h with
  | root => cases hl
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ndNoWordOnPushO 0 _ _ _ hl).elim
        | (have hS := pushRightTwoInv _ _ hr
           rw [hS] at hg
           rw [zeroClockARejects] at hg
           contradiction)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ndNoWordOnPushO 1 _ _ _ hl).elim
        | (have hS := pushRightTwoInv _ _ hr
           rw [hS] at hg
           have aux (c e : Nat) (he : ¬ (e % 2 == 0) = true)
               (hg : accMode .mBR 0 (dfaR ((.O,c)::(.W,e)::(.O,0)::(.Z,0)::(.W,t+1)::(.O,1)::(.Z,0)::(.W,d)::R))=true) : False := by
             cases e with
             | zero => simp at he
             | succ e => rw [zeroClockEmptyBRejects] at hg; contradiction
           exact (aux _ _ (by assumption) hg).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      have hS := pushRightTwoInv _ _ hr
      dsimp only at hl
      rw [hl,hS] at hp
      exact ⟨i,rfl,hp⟩
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      macro_cases hs into s <;> try contradiction
      all_goals first | exact (ndNoWordOnPushO 0 _ _ _ hl).elim | exact (ndNoWordOnPushO 2 _ _ _ hl).elim | (simp at hl)

#print axioms bZeroWideClockNeedsEarlierC

private theorem pushRightThreeNotOne (S R : List (TokR × Nat)) :
    pushOR 3 S ≠ (.O,0)::R := by
  intro h
  rcases S with _ | ⟨⟨t,k⟩,S⟩
  · cases h
  cases t <;> cases h

theorem cZeroWideClockNeedsEarlierE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mCL) (t b d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.W,b)::L)
    (hr : s.R=(.O,0)::(.Z,0)::(.W,t+1)::(.O,1)::(.Z,0)::(.W,d)::R) :
    ∃ i, i+1=n ∧ MacroAt i
      ⟨.mEL,(.O,0)::(.Z,0)::(.O,0)::(.W,b)::L,(.W,t+1)::(.O,1)::(.Z,0)::(.W,d)::R⟩ := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hAL := aLeftFromRoot _ hre
    have hcno := cNoLongLeftFromRoot _ hre canonical guarded
    have hEW := eRightFromRoot _ hre guarded
    have hBZ := bRootRightNotZero _ hre canonical
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      have hT := pushOL1SingleExposes _ _ hl
      exact (oNotWord _ (hAL rfl) ⟨b,L,hT⟩).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | exact (hBZ rfl ⟨_,_,rfl⟩).elim
        | exact (pushRightThreeNotOne _ _ hr).elim
        | (obtain ⟨X,hX⟩ := twoAfterZero _ _
           dsimp only at hl
           rw [hX] at hl
           simp at hl)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals exact (hcno rfl ⟨0,_,rfl⟩).elim
    | mEL =>
      obtain ⟨w,U,hU⟩ := hEW rfl
      change S=(.W,w)::U at hU
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [pushOR] at hr; done)
        | (simp at hl; done)
        | (dsimp only at hl
           rw [hl] at hp
           change (.O,0)::(.Z,0)::(.W,w)::U=_ at hr
           have hR := (List.cons.inj (List.cons.inj hr).2).2
           rw [hR] at hp
           exact ⟨i,rfl,hp⟩)
    | mFL => macro_cases hs into s <;> contradiction

theorem bZeroWideClockNeedsThirdEarlierC {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mBR) (t b d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.W,b)::L)
    (hr : s.R=(.O,1)::(.Z,0)::(.W,t+1)::(.O,1)::(.Z,0)::(.W,d)::R) :
    ∃ i p g j, i+4=n ∧ MacroAt i p ∧ p.mode=.mCL ∧
      p.L=(.O,1)::(.W,j)::(.O,0)::(.Z,0)::(.O,0)::(.W,b)::L ∧
      CBeforeOlderBareEStrip g 1 ((.Z,0)::(.W,d)::R) p.R ∧ t+1=g+j+1 := by
  obtain ⟨k,hk,hC⟩ := bZeroWideClockNeedsEarlierC h canonical guarded hm t b d L R hl hr
  obtain ⟨l,hl',hE⟩ := cZeroWideClockNeedsEarlierE hC canonical guarded rfl t b d L R rfl rfl
  obtain ⟨i,p,g,j,hi,hp,hC,hLeft,hRight,hSum⟩ :=
    eOlderWordClockNeedsEarlierC hE canonical guarded rfl 0 (t+1) 1 _ ((.Z,0)::(.W,d)::R) rfl rfl
  exact ⟨i,p,g,j,by omega,hp,hC,hLeft,hRight,hSum⟩

inductive NoResetEarlierCBoundary (t b d : Nat) (L : List (TokL × Nat)) (S : List (TokR × Nat)) :
    Nat → Config → Prop
  | zeroBviaC (g j : Nat) (R : List (TokR × Nat)) : t+1=g+j+1 →
      CBeforeOlderBareEStrip g 1 ((.Z,0)::(.W,d)::S) R →
      NoResetEarlierCBoundary t b d L S 13
        ⟨.mCL,(.O,1)::(.W,j)::(.O,0)::(.Z,0)::(.O,0)::(.W,b)::L,R⟩
  | largeE : NoResetEarlierCBoundary t b d L S 9
      ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩
  | zeroC (g j : Nat) (R : List (TokR × Nat)) : t+1=g+j+1 →
      CBeforeOlderBareEStrip g 1 ((.Z,0)::(.W,d)::S) R →
      NoResetEarlierCBoundary t b d L S 11
        ⟨.mCL,(.O,1)::(.W,j)::(.O,1)::(.Z,0)::(.W,b)::L,R⟩
  | wordC (p g j : Nat) (R : List (TokR × Nat)) : p%2=1 → (g+j+1)%2=1 →
      t+2=p+1+(g+j+1+1) → CBeforeOlderBareEStrip g 1 ((.Z,0)::(.W,d)::S) R →
      NoResetEarlierCBoundary t b d L S 11
        ⟨.mCL,(.O,1)::(.W,j)::(.O,3)::tailWL p ((.Z,1)::(.W,b)::L),R⟩

theorem cNoResetClockNeedsEarlierCBoundary {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    ∃ i u a d S, i+a=n ∧ MacroAt i u ∧ NoResetEarlierCBoundary t b d L S a u ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R := by
  obtain ⟨i,u,a,d,S,hi,hu,hInput,hR⟩ :=
    cNoResetClockNeedsEarlierWideClock h canonical guarded ho hwide hpair hm k t b L R ht hl hr
  cases hInput with
  | zeroB =>
    obtain ⟨l,v,g,j,hl',hv,hC,hLeft,hRight,hSum⟩ :=
      bZeroWideClockNeedsThirdEarlierC hu canonical guarded rfl t b d L S rfl rfl
    rcases v with ⟨m,T,U⟩
    change m=.mCL at hC
    change T=_ at hLeft
    subst m T
    exact ⟨l,_,13,d,S,by omega,hv,.zeroBviaC g j U hSum hRight,hR⟩
  | largeE => exact ⟨i,_,9,d,S,hi,hu,.largeE,hR⟩
  | zeroC g j T hsum hRight =>
    exact ⟨i,_,11,d,S,hi,hu,.zeroC g j T hsum hRight,hR⟩
  | wordC p g j T hp hj hsum hRight =>
    exact ⟨i,_,11,d,S,hi,hu,.wordC p g j T hp hj hsum hRight,hR⟩

#print axioms cZeroWideClockNeedsEarlierE
#print axioms cNoResetClockNeedsEarlierCBoundary

private theorem pushRightThreeOverZeroInverse (S R : List (TokR × Nat)) (d : Nat)
    (h : pushOR 3 S=(.O,2)::(.Z,0)::(.W,d)::R) :
    S=(.Z,0)::(.W,d)::R := by
  rcases S with _ | ⟨⟨t,k⟩,S⟩
  · cases h
  cases t with
  | O => cases h
  | W => exact (List.cons.inj h).2
  | Z => exact (List.cons.inj h).2

theorem cLongOlderSeedNeedsBOneWord {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mCL) (L : List (TokL × Nat)) (d : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::L) (hr : s.R=(.O,2)::(.Z,0)::(.W,d)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mBR,(.O,1)::L,(.W,0)::(.Z,0)::(.W,d)::R⟩ := by
  obtain ⟨i,p,w,S,hi,hp,hB,hL,hR,eq⟩ :=
    cNoResetClockNeedsBWord h canonical guarded ho hm 1 L ((.Z,0)::(.W,d)::R) hl hr
  obtain ⟨rfl,rfl⟩ := ndTailWRToZWord w d S R (pushRightThreeOverZeroInverse _ _ _ eq)
  rcases p with ⟨m,T,U⟩
  change m=.mBR at hB
  change T=_ at hL
  change U=_ at hR
  subst m T U
  exact ⟨i,hi,hp⟩

private theorem writeZeroBeforeWordOneOInverse (c j q : Nat) (T L : List (TokL × Nat))
    (hv : validSideL T=true) (hO : c=0 ∨ ¬OTop T)
    (h : pushZL (c+1) T=(.W,j)::(.O,q)::L) :
    c=0 ∧ ((j=0 ∧ T=(.O,q+2)::L) ∨ ∃ k, j=k+1 ∧ T=(.O,1)::(.W,k)::(.O,q)::L) := by
  rcases T with _ | ⟨⟨t,k⟩,T⟩
  · cases c <;> cases h
  cases t with
  | W => cases c <;> cases h
  | Z => cases c <;> cases h
  | O =>
    have hc : c=0 := hO.elim id fun hn => (hn ⟨_,_,rfl⟩).elim
    subst c
    rcases k with _ | _ | k
    · cases h
    · change pushWL 1 T = _ at h
      rcases T with _ | ⟨⟨t,k⟩,T⟩
      · cases h
      cases t with
      | W =>
        change (.W,k+1)::T=_ at h
        cases h
        exact ⟨rfl,Or.inr ⟨k,rfl,rfl⟩⟩
      | Z => cases h
      | O => exact (adjacentL 1 k _ hv).elim
    · change (.W,0)::(.O,k)::T=_ at h
      cases h
      exact ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩

inductive LongOlderSeedInput (j q d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    Nat → Config → Prop
  | aSweep (a v : Nat) : v%2=1 → j+1=a+(v+1) →
      LongOlderSeedInput j q d L R 2
        ⟨.mAR,(.O,0)::tailWL a ((.O,q)::L),(.W,v)::(.Z,0)::(.W,0)::(.Z,0)::(.W,d)::R⟩
  | bInsert : j=0 →
      LongOlderSeedInput j q d L R 1
        ⟨.mBR,(.O,q+2)::L,(.O,0)::(.Z,1)::(.W,0)::(.Z,0)::(.W,d)::R⟩
  | bAdd (p : Nat) : j=p+1 →
      LongOlderSeedInput j q d L R 1
        ⟨.mBR,(.O,1)::(.W,p)::(.O,q)::L,(.O,0)::(.Z,1)::(.W,0)::(.Z,0)::(.W,d)::R⟩

theorem bLongOlderSeedNeedsSweepOrWrite {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mBR) (j q d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.W,j)::(.O,q)::L)
    (hr : s.R=(.W,0)::(.Z,0)::(.W,d)::R) :
    ∃ i p a, i+a=n ∧ MacroAt i p ∧ LongOlderSeedInput j q d L R a p := by
  cases h with
  | root => cases hr
  | @next i u s hu hs =>
    have hre := macroAtReach hu
    have hg := guarded _ hre
    have hv := (canonical _ hre).1
    have hbad := root_not_bad_b_zero_write _ hre canonical guarded
    have hAL := aLeftFromRoot _ hre
    rcases u with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | exact (ndRightPushOneNotWord _ _ _ hr).elim
        | (have he := pushOL1TwoExposes _ _ hl
           dsimp only at hr
           rw [he,hr] at hu
           obtain ⟨l,v,p,hl',hp,hA,hRight,hv,hstep⟩ :=
             aZeroRightWithLeftTailComesFromA hu canonical guarded rfl L (.W,j) (.O,q) rfl
               0 ((.W,0)::(.Z,0)::(.W,d)::R) rfl
           have hreach := macroAtReach hp
           obtain ⟨a,U,hU⟩ := aLeftFromRoot p hreach hA
           have h0 : a=0 := by
             cases a with
             | zero => rfl
             | succ a =>
               obtain ⟨b,V,hV⟩ := aAtLeastTwoHasRightOFromRoot p hreach guarded hA ⟨a,U,hU⟩
               rw [hRight] at hV
               cases hV
           subst a
           rcases p with ⟨mode,P,Q⟩
           change mode=.mAR at hA
           change P=_ at hU
           change Q=_ at hRight
           subst mode P Q
           have hbool : (v%2 == 0)=false := by simp [hv]
           simp only [stepMacro,hbool,Bool.false_eq_true,ite_false,Option.some.injEq] at hstep
           have hL := pushOL1SingleExposes _ _ (congrArg GLCState.L hstep)
           change pushWL (2*(v/2)+1) (pushWL 1 U)=(.W,j)::(.O,q)::L at hL
           rw [wordAddLoop _ _ hv] at hL
           obtain ⟨a,hsum,hU⟩ := pushMoreWordInverse (v+1) (j+1) U
             ((.O,q)::L) (by omega) hL (by simp [WordLeft])
           subst U
           exact ⟨l,_,2,by omega,hp,.aSweep a v hv hsum⟩)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ndRightPushOneNotWord _ _ _ hr).elim
        | (dsimp only at hr
           rw [hr] at hu hbad
           have aux (c : Nat)
               (hb : ¬BadBZeroWrite ⟨.mBR,T,(.O,c)::(.Z,1)::(.W,0)::(.Z,0)::(.W,d)::R⟩)
               (hx : pushOL 2 (pushZL (c+1) T)=(.O,1)::(.W,j)::(.O,q)::L) :
               c=0 ∧ ((j=0 ∧ T=(.O,q+2)::L) ∨ ∃ k, j=k+1 ∧ T=(.O,1)::(.W,k)::(.O,q)::L) := by
             have hO : c=0 ∨ ¬OTop T := by
               cases c with
               | zero => exact Or.inl rfl
               | succ c => exact Or.inr fun ho => hb ⟨rfl,ho,_,_,rfl⟩
             exact writeZeroBeforeWordOneOInverse _ _ _ _ _ hv hO (pushTwoExactTail _ _ hx)
           obtain ⟨rfl,⟨h0,rfl⟩ | ⟨p,hp,rfl⟩⟩ := aux _ hbad hl
           · exact ⟨i,_,1,rfl,hu,.bInsert h0⟩
           · exact ⟨i,_,1,rfl,hu,.bAdd p hp⟩)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      exact (ndRightPushOneNotWord _ _ _ hr).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      macro_cases hs into s <;> try contradiction
      all_goals exact (ndRightPushOneNotWord _ _ _ hr).elim

theorem cLongOlderSeedNeedsSweepOrWrite {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mCL) (j q d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.W,j)::(.O,q)::L) (hr : s.R=(.O,2)::(.Z,0)::(.W,d)::R) :
    ∃ i p a, i+a+1=n ∧ MacroAt i p ∧ LongOlderSeedInput j q d L R a p := by
  obtain ⟨i,hi,hB⟩ := cLongOlderSeedNeedsBOneWord h canonical guarded ho hm _ d R hl hr
  obtain ⟨k,p,a,hk,hp,hS⟩ := bLongOlderSeedNeedsSweepOrWrite hB canonical guarded rfl j q d L R rfl rfl
  exact ⟨k,p,a,by omega,hp,hS⟩

#print axioms cLongOlderSeedNeedsSweepOrWrite

inductive ShortOlderSeedInput (j q w d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    Nat → Config → Prop
  | aSweep (a v : Nat) : v%2=1 → j+1=a+(v+1) →
      ShortOlderSeedInput j q w d L R 2
        ⟨.mAR,(.O,0)::tailWL a ((.O,q)::L),(.W,v)::(.Z,1)::(.W,w)::(.O,1)::(.Z,0)::(.W,d)::R⟩
  | bInsert : j=0 →
      ShortOlderSeedInput j q w d L R 1
        ⟨.mBR,(.O,q+2)::L,(.O,0)::(.Z,2)::(.W,w)::(.O,1)::(.Z,0)::(.W,d)::R⟩
  | bAdd (p : Nat) : j=p+1 →
      ShortOlderSeedInput j q w d L R 1
        ⟨.mBR,(.O,1)::(.W,p)::(.O,q)::L,(.O,0)::(.Z,2)::(.W,w)::(.O,1)::(.Z,0)::(.W,d)::R⟩

private theorem ndTailZRToWord (d w : Nat) (S R : List (TokR × Nat))
    (h : tailZR d S=(.W,w)::R) : d=0 ∧ S=(.W,w)::R := by
  cases d
  · exact ⟨rfl,h⟩
  · cases h

theorem aOlderSeedWithZRightNeedsEvenSweep {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mAR) (j q d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.W,j)::(.O,q)::L) (hr : s.R=(.Z,d)::R) :
    ∃ i p a v, i+1=n ∧ MacroAt i p ∧ p.mode=.mAR ∧ p.L=(.O,0)::tailWL a ((.O,q)::L) ∧
      p.R=(.W,v)::(.Z,d)::R ∧ v%2=1 ∧ j+1=a+(v+1) := by
  obtain ⟨i,v,u,hi,hu,hA,hRight,hv,hstep⟩ :=
    aZeroRightWithLeftTailComesFromA h canonical guarded hm L (.W,j) (.O,q) hl d R hr
  have hre := macroAtReach hu
  obtain ⟨k,U,hU⟩ := aLeftFromRoot u hre hA
  have h0 : k=0 := by
    cases k with
    | zero => rfl
    | succ k =>
      obtain ⟨b,V,hV⟩ := aAtLeastTwoHasRightOFromRoot u hre guarded hA ⟨k,U,hU⟩
      rw [hRight] at hV
      cases hV
  subst k
  rcases u with ⟨m,T,S⟩
  change m=.mAR at hA
  change T=_ at hU
  change S=_ at hRight
  subst m T S
  have hbool : (v%2 == 0)=false := by simp [hv]
  simp only [stepMacro,hbool,Bool.false_eq_true,ite_false,Option.some.injEq] at hstep
  have hL := pushOL1SingleExposes _ _ ((congrArg GLCState.L hstep).trans hl)
  change pushWL (2*(v/2)+1) (pushWL 1 U)=(.W,j)::(.O,q)::L at hL
  rw [wordAddLoop _ _ hv] at hL
  obtain ⟨a,hsum,hU⟩ := pushMoreWordInverse (v+1) (j+1) U
    ((.O,q)::L) (by omega) hL (by simp [WordLeft])
  subst U
  exact ⟨i,_,a,v,hi,hu,rfl,rfl,rfl,hv,hsum⟩

theorem cShortOlderSeedNeedsSweepOrWrite {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mCL) (j q w d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.W,j)::(.O,q)::L)
    (hr : s.R=(.O,0)::(.W,w)::(.O,1)::(.Z,0)::(.W,d)::R) :
    ∃ i p a, i+a=n ∧ MacroAt i p ∧ ShortOlderSeedInput j q w d L R a p := by
  obtain ⟨i,u,hi,hu,hType⟩ := cTwoEntryHasEarlierAB h canonical guarded hm _ hl
  have hstep := macroAtStepTo hu (hi.symm ▸ h)
  have hre := macroAtReach hu
  have hv := (canonical _ hre).1
  have hb := root_not_bad_b_zero_write _ hre canonical guarded
  cases hType with
  | fromA z S =>
    simp only [stepMacro,Option.some.injEq] at hstep
    have hr' := (congrArg GLCState.R hstep).trans hr
    obtain ⟨rfl,rfl⟩ := ndTailZRToWord _ _ _ _ (pushRightOneInv _ _ hr')
    obtain ⟨l,p,a,v,hl',hp,hA,hL,hRight,hv,hsum⟩ :=
      aOlderSeedWithZRightNeedsEvenSweep hu canonical guarded rfl j q 1 L _ rfl rfl
    rcases p with ⟨m,T,S⟩
    change m=.mAR at hA
    change T=_ at hL
    change S=_ at hRight
    subst m T S
    exact ⟨l,_,2,by omega,hp,.aSweep a v hv hsum⟩
  | fromBNonOne S hn =>
    rcases S with _ | ⟨⟨t,z⟩,S⟩
    · simp [stepMacro] at hstep
      subst s
      cases hr
    cases t with
    | O => cases hn
    | Z => exact (bRootRightNotZero _ hre canonical rfl ⟨z,S,rfl⟩).elim
    | W =>
      simp only [stepMacro,Option.some.injEq] at hstep
      exact (pushRightThreeNotOne _ _ ((congrArg GLCState.R hstep).trans hr)).elim
  | fromBWrite c z T S hL =>
    simp only [stepMacro,Option.some.injEq] at hstep
    have hr' := (congrArg GLCState.R hstep).trans hr
    obtain ⟨rfl,rfl⟩ := ndTailZRToWord _ _ _ _ (pushRightOneInv _ _ hr')
    have hO : c=0 ∨ ¬OTop T := by
      cases c with
      | zero => exact Or.inl rfl
      | succ c => exact Or.inr fun ho => hb ⟨rfl,ho,_,_,rfl⟩
    obtain ⟨rfl,⟨hj,rfl⟩ | ⟨p,hp,rfl⟩⟩ :=
      writeZeroBeforeWordOneOInverse c j q T L hv hO hL
    · exact ⟨i,_,1,hi,hu,.bInsert hj⟩
    · exact ⟨i,_,1,hi,hu,.bAdd p hp⟩

#print axioms cShortOlderSeedNeedsSweepOrWrite

private theorem ndRightPushThreeNotTwo (S R : List (TokR × Nat)) :
    pushOR 3 S ≠ (.O,1)::R := by
  intro h
  rcases S with _ | ⟨⟨t,k⟩,S⟩
  · cases h
  cases t <;> cases h

theorem cNoRightTwoBeforeShortObstruction {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mCL) (R : List (TokR × Nat)) (hr : s.R=(.O,1)::R) : False := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hre canonical guarded
    have hEW := eRightFromRoot p hre guarded
    have hBZ := bRootRightNotZero p hre canonical
    have hRV := rightLanguageBeforeObstruction hp canonical guarded (fun j hj u hu => ho j (by omega) u hu)
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      exact ndNoLongOneAfterZ _ _ 0 _ _ (pureAList _ _ hRV) hr
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | exact (hBZ rfl ⟨_,_,rfl⟩).elim
        | exact ndRightPushThreeNotTwo _ _ hr
        | exact ndNoLongOneAfterZ _ _ 0 _ _ (ndBLongZPure _ _ _ _ hRV) hr
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals exact (hcno rfl ⟨0,_,rfl⟩).elim
    | mEL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ePushOneOrZeroCannotLong _ _ 0 (hEW rfl)).1 hr
        | exact (ePushOneOrZeroCannotLong _ _ 0 (hEW rfl)).2 hr
    | mFL => macro_cases hs into s <;> contradiction

#print axioms cNoRightTwoBeforeShortObstruction

def ZeroWordR (R : List (TokR × Nat)) : Prop :=
  match R with
  | (.Z,0)::(.W,_)::_ => True
  | _ => False

def RightClockLong (R : List (TokR × Nat)) : Prop :=
  match R with
  | (.O,_+2)::T => ZeroWordR T
  | _ => False

def RightClockAtLeastTwo (R : List (TokR × Nat)) : Prop :=
  match R with
  | (.O,_+1)::T => ZeroWordR T
  | _ => False

def RightClockBehindTop (R : List (TokR × Nat)) : Prop :=
  match R with
  | (.W,_)::T => RightClockAtLeastTwo T
  | _ => False

def RightClockBehind : List (TokR × Nat) → Prop
  | [] => False
  | x::T => RightClockBehindTop (x::T) ∨ RightClockBehind T

def RightWideClock (R : List (TokR × Nat)) : Prop :=
  RightClockLong R ∨ RightClockBehind R

private theorem rightClockInTail (x : TokR × Nat) (R : List (TokR × Nat)) :
    RightClockBehind R → RightClockBehind (x::R) := Or.inr

@[simp] private theorem rightClockBehindO (k : Nat) (R : List (TokR × Nat)) :
    RightClockBehind ((.O,k)::R) ↔ RightClockBehind R := by
  change (False ∨ _) ↔ _
  simp

@[simp] private theorem rightClockBehindZ (k : Nat) (R : List (TokR × Nat)) :
    RightClockBehind ((.Z,k)::R) ↔ RightClockBehind R := by
  change (False ∨ _) ↔ _
  simp

private theorem rightClockBehindW (k : Nat) (R : List (TokR × Nat)) :
    RightClockBehind ((.W,k)::R) ↔ RightClockAtLeastTwo R ∨ RightClockBehind R := Iff.rfl

private theorem rightClockLongAtLeastTwo (R : List (TokR × Nat)) :
    RightClockLong R → RightClockAtLeastTwo R := by
  rcases R with _ | ⟨⟨t,k⟩,R⟩
  · exact id
  cases t <;> try exact id
  rcases k with _ | _ | k
  · exact id
  · exact False.elim
  · exact id

private theorem rightClockPushOBehind (d : Nat) (R : List (TokR × Nat)) :
    RightClockBehind (pushOR d R) ↔ RightClockBehind R := by
  cases d
  · exact Iff.rfl
  · rcases R with _ | ⟨⟨t,k⟩,R⟩
    · simp [pushOR,RightClockBehind,RightClockBehindTop]
    · cases t <;> simp [pushOR]

private theorem rightClockPushWBehind (d : Nat) (R : List (TokR × Nat))
    (h : RightClockBehind (pushWR d R)) :
    RightClockBehind R ∨ RightClockAtLeastTwo R := by
  cases d with
  | zero => exact Or.inl h
  | succ d =>
    rcases R with _ | ⟨⟨t,k⟩,R⟩
    · exact (h.elim id id).elim
    cases t with
    | W => exact Or.inl h
    | O => exact h.elim Or.inr Or.inl
    | Z => exact Or.inl (h.elim False.elim id)

private theorem rightClockBehindPushExistingW (d k : Nat) (R : List (TokR × Nat)) :
    RightClockBehind (pushWR d ((.W,k)::R)) ↔ RightClockBehind ((.W,k)::R) := by
  cases d <;> exact Iff.rfl

private theorem rightClockPushZNoLong (S : List (TokR × Nat)) : ¬ RightClockLong (pushZ1R S) := by
  rcases S with _ | ⟨⟨t,k⟩,S⟩
  · exact id
  cases t with
  | W => exact id
  | Z => exact id
  | O =>
    rcases k with _ | _ | k
    · exact id
    · obtain ⟨w,T,hT⟩ := wPushPositive 0 S
      change ¬ RightClockLong (pushWR 1 S)
      rw [hT]
      exact id
    · exact id

private theorem rightClockPushZBehind (S : List (TokR × Nat))
    (hv : validSideR S=true) (h : RightClockBehind (pushZ1R S)) : RightWideClock S := by
  rcases S with _ | ⟨⟨t,k⟩,S⟩
  · exact Or.inr h
  cases t with
  | W => exact Or.inr ((rightClockBehindZ _ _).mp h)
  | Z => exact Or.inr h
  | O =>
    rcases k with _ | _ | _ | k
    · exact Or.inr ((rightClockBehindZ _ _).mp h)
    · change RightClockBehind (pushWR 1 S) at h
      rcases rightClockPushWBehind 1 S h with hs | hs
      · exact Or.inr (rightClockInTail _ _ hs)
      · exfalso
        rcases S with _ | ⟨⟨t,k⟩,S⟩
        · exact hs.elim
        cases t with
        | W => exact hs.elim
        | Z => exact hs.elim
        | O => exact (adjacentR 1 k _ hv).elim
    · have h' : RightClockAtLeastTwo ((.O,0)::S) ∨ RightClockBehind ((.O,0)::S) := h
      exact Or.inr (h'.elim False.elim fun hv => (rightClockBehindO _ _).mpr ((rightClockBehindO _ _).mp hv))
    · have h' : RightClockAtLeastTwo ((.O,k+1)::S) ∨ RightClockBehind ((.O,k+1)::S) := h
      exact h'.elim Or.inl (fun hv => Or.inr ((rightClockBehindO _ _).mpr ((rightClockBehindO _ _).mp hv)))

private theorem rightClockPushZeroAfterOneBehind (S : List (TokR × Nat))
    (hv : validSideR S=true)
    (h : RightClockBehind (pushZ1R (pushOR 1 S))) : RightWideClock S := by
  rcases S with _ | ⟨⟨t,k⟩,S⟩
  · exact Or.inr ((rightClockBehindO _ _).mp ((rightClockBehindZ _ _).mp h))
  cases t with
  | W => exact Or.inr ((rightClockBehindO _ _).mp ((rightClockBehindZ _ _).mp h))
  | Z => exact Or.inr ((rightClockBehindO _ _).mp ((rightClockBehindZ _ _).mp h))
  | O =>
    rcases k with _ | _ | k
    · change RightClockBehind (pushWR 1 S) at h
      rcases rightClockPushWBehind 1 S h with hs | hs
      · exact Or.inr (rightClockInTail _ _ hs)
      · exfalso
        rcases S with _ | ⟨⟨t,k⟩,S⟩
        · exact hs.elim
        cases t with
        | W => exact hs.elim
        | Z => exact hs.elim
        | O => exact (adjacentR 0 k _ hv).elim
    · have h' : RightClockAtLeastTwo ((.O,0)::S) ∨ RightClockBehind ((.O,0)::S) := h
      exact Or.inr (h'.elim False.elim fun hv => (rightClockBehindO _ _).mpr ((rightClockBehindO _ _).mp hv))
    · have h' : RightClockAtLeastTwo ((.O,k+1)::S) ∨ RightClockBehind ((.O,k+1)::S) := h
      exact h'.elim Or.inl (fun hv => Or.inr ((rightClockBehindO _ _).mpr ((rightClockBehindO _ _).mp hv)))

private theorem rightClockOverWPushOne (d : Nat) (R : List (TokR × Nat))
    (h : RightWideClock (pushOR 1 R)) : RightClockBehind ((.W,d)::R) := by
  rcases h with h | h
  · have hs : RightClockAtLeastTwo R := by
      rcases R with _ | ⟨⟨t,k⟩,R⟩
      · exact h.elim
      cases t with
      | W => exact h.elim
      | Z => exact h.elim
      | O =>
        cases k with
        | zero => exact h.elim
        | succ k => exact h
    exact Or.inl hs
  · exact Or.inr ((rightClockPushOBehind _ _).mp h)

private theorem rightClockOverWExpose (d : Nat) (R : List (TokR × Nat))
    (h : RightWideClock R) : RightClockBehind ((.W,d)::R) := by
  rcases h with h | h
  · exact Or.inl (rightClockLongAtLeastTwo _ h)
  · exact Or.inr h

private theorem rightClockOverZExpose (d : Nat) (R : List (TokR × Nat))
    (hP : pureR ((.Z,d)::R)=true) (h : RightWideClock R) :
    RightClockBehind ((.Z,d)::R) := by
  rcases h with h | h
  · rcases R with _ | ⟨⟨t,k⟩,R⟩
    · exact h.elim
    cases t with
    | W => exact h.elim
    | Z => exact h.elim
    | O => simp [startsOR] at hP
  · exact Or.inr h

private theorem rightClockZTailPushOne (d k : Nat) (R : List (TokR × Nat))
    (hP : pureR ((.Z,k)::R)=true) (h : RightWideClock (pushOR 1 (tailZR d R))) :
    RightClockBehind ((.Z,k)::R) := by
  rcases h with h | h
  · cases d with
    | succ d => exact h.elim
    | zero =>
      rcases R with _ | ⟨⟨t,n⟩,R⟩
      · exact h.elim
      cases t with
      | W => exact h.elim
      | Z => exact h.elim
      | O => simp [startsOR] at hP
  · have h' := (rightClockPushOBehind _ _).mp h
    cases d with
    | zero => exact Or.inr h'
    | succ d => exact Or.inr ((rightClockBehindZ _ _).mp h')

private theorem rightClockATailWrite (d : Nat) (R : List (TokR × Nat))
    (hv : validSideR ((.O,d)::R)=true) (h : RightWideClock (pushZ1R (tailOR d R))) :
    RightWideClock ((.O,d)::R) := by
  rcases h with h | h
  · exact (rightClockPushZNoLong _ h).elim
  · cases d with
    | zero =>
      have hR : validSideR R=true := by
        cases R
        · rfl
        · rcases ‹TokR × Nat› with ⟨t,d⟩
          cases t <;> simp_all [validSideR]
      rcases rightClockPushZBehind R hR h with h | h
      · rcases R with _ | ⟨⟨t,k⟩,R⟩
        · exact h.elim
        cases t with
        | W => exact h.elim
        | Z => exact h.elim
        | O => exact (adjacentR 0 k _ hv).elim
      · exact Or.inr ((rightClockBehindO _ _).mpr h)
    | succ d =>
      have hR : validSideR ((.O,d)::R)=true := by
        rcases R with _ | ⟨⟨t,k⟩,R⟩
        · rfl
        cases t <;> simp_all [validSideR]
      rcases rightClockPushZBehind _ hR h with h | h
      · rcases d with _ | _ | d
        · exact h.elim
        · exact h.elim
        · exact Or.inl h
      · exact Or.inr h

#print axioms rightClockATailWrite

private theorem rightClockValidTail (x : TokR × Nat) (R : List (TokR × Nat))
    (hv : validSideR (x::R)=true) : validSideR R=true := by
  rcases x with ⟨t,k⟩
  rcases R with _ | ⟨⟨u,j⟩,R⟩
  · rfl
  cases t <;> cases u <;> cases j <;> simp_all [validSideR]

private theorem rightClockValidTailW (e : Nat) (R : List (TokR × Nat))
    (hv : validSideR ((.W,e)::R)=true) : validSideR (tailWR e R)=true := by
  cases e with
  | zero => exact rightClockValidTail _ _ hv
  | succ e =>
    rcases R with _ | ⟨⟨t,k⟩,R⟩
    · rfl
    cases t <;> simpa [tailWR,validSideR] using hv

private theorem rightClockTailWBehind (e : Nat) (R : List (TokR × Nat))
    (h : RightWideClock (tailWR e R)) :
    RightClockBehind ((.W,e)::R) := by
  cases e with
  | zero => exact rightClockOverWExpose _ _ h
  | succ e => exact h.elim False.elim id

private theorem rightClockPushOneOnW (k : Nat) (R : List (TokR × Nat))
    (h : RightWideClock (pushOR 1 ((.W,k)::R))) : RightClockBehind ((.W,k)::R) :=
  h.elim False.elim (rightClockBehindO _ _).mp

private theorem rightClockPushOneOnZ (k : Nat) (R : List (TokR × Nat))
    (h : RightWideClock (pushOR 1 ((.Z,k)::R))) : RightClockBehind ((.Z,k)::R) :=
  h.elim False.elim (rightClockBehindO _ _).mp

private theorem rightClockPushOneOnNonO (S : List (TokR × Nat)) (hn : startsOR S=false)
    (h : RightWideClock (pushOR 1 S)) : RightClockBehind S := by
  rcases S with _ | ⟨⟨t,k⟩,S⟩
  · exact h.elim False.elim ((rightClockBehindO _ _).mp)
  cases t with
  | O => cases hn
  | W => exact rightClockPushOneOnW k S h
  | Z => exact rightClockPushOneOnZ k S h

private theorem rightClockCAddingOne (S : List (TokR × Nat)) (hS : ∀ R, S≠(.O,1)::R)
    (h : RightWideClock (pushOR 1 S)) : RightWideClock S := by
  rcases h with h | h
  · left
    rcases S with _ | ⟨⟨t,k⟩,S⟩
    · exact h.elim
    cases t with
    | W => exact h.elim
    | Z => exact h.elim
    | O =>
      rcases k with _ | _ | k
      · exact h.elim
      · exact (hS _ rfl).elim
      · exact h
  · exact Or.inr ((rightClockPushOBehind _ _).mp h)

private theorem rightClockBGuardNoWordOneOneCore : ∀ l : Fin 8, ∀ r : Fin 22, ∀ d : Bool,
    accMode .mBR l (dfaStepRec (dfaStepRec (dfaStepRec (dfaStepRec r .W (if d then 0 else 1))
      .Z 0) .O 0) .W 0)=false := by decide

private theorem rightClockBGuardNoWordOneOne (L : List (TokL × Nat)) (d : Nat) (R : List (TokR × Nat)) :
    accMode .mBR (dfaL L) (dfaR ((.W,0)::(.O,0)::(.Z,0)::(.W,d)::R))=false := by
  cases d
  · exact rightClockBGuardNoWordOneOneCore _ _ true
  · exact rightClockBGuardNoWordOneOneCore _ _ false

def RightClockBPrecursor (s : Config) : Prop :=
  s.mode=.mBR ∧ ∃ w R, s.R=(.W,0)::(.Z,0)::(.W,w)::R

private theorem zeroWordRShape (R : List (TokR × Nat)) (h : ZeroWordR R) :
    ∃ w T, R=(.Z,0)::(.W,w)::T := by
  unfold ZeroWordR at h
  split at h
  · exact ⟨_,_,rfl⟩
  · exact h.elim

private theorem rightClockBReadWord (L : List (TokL × Nat)) (d : Nat) (R : List (TokR × Nat))
    (hg : accMode .mBR (dfaL L) (dfaR ((.W,d)::R))=true)
    (h : RightWideClock (pushOR 3 (tailWR d R))) :
    RightClockBehind ((.W,d)::R) ∨ ∃ w T, d=0 ∧ R=(.Z,0)::(.W,w)::T := by
  rcases h with h | h
  · cases d with
    | succ d => exact h.elim
    | zero =>
      rcases R with _ | ⟨⟨t,k⟩,R⟩
      · exact h.elim
      cases t with
      | W => exact h.elim
      | Z =>
        obtain ⟨w,T,he⟩ := zeroWordRShape _ h
        exact Or.inr ⟨w,T,rfl,he⟩
      | O =>
        cases k with
        | zero =>
          obtain ⟨w,T,rfl⟩ := zeroWordRShape R h
          rw [rightClockBGuardNoWordOneOne] at hg
          contradiction
        | succ k => exact Or.inl (Or.inl h)
  · have hh := (rightClockPushOBehind _ _).mp h
    cases d with
    | zero => exact Or.inl (Or.inr hh)
    | succ d => exact Or.inl hh

private theorem rightClockBOZOneExpose (c : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hRL : RightLanguage ⟨.mBR,L,(.O,c)::(.Z,0)::R⟩) (h : RightWideClock R) :
    RightClockBehind ((.O,c)::(.Z,0)::R) := by
  rcases h with h | h
  · rcases R with _ | ⟨⟨t,k⟩,R⟩
    · exact h.elim
    cases t with
    | Z => exact h.elim
    | W => exact h.elim
    | O =>
      rcases k with _ | _ | k
      · exact h.elim
      · exact h.elim
      · exact (bZThenLongOImpossible c (k+1) L R hRL).elim
  · exact rightClockInTail _ _ (rightClockInTail _ _ h)

private theorem rightClockBWriteWord (e : Nat) (Rt : List (TokR × Nat))
    (hv : validSideR ((.W,e)::Rt)=true) (h : RightWideClock (pushZ1R (pushOR 1 (tailWR e Rt)))) :
    RightClockBehind ((.W,e)::Rt) := by
  rcases h with h | h
  · exact (rightClockPushZNoLong _ h).elim
  · have h' := rightClockPushZeroAfterOneBehind (tailWR e Rt) (rightClockValidTailW e Rt hv) h
    exact rightClockTailWBehind _ _ h'

private theorem rightClockEReset (e w : Nat) (Rt : List (TokR × Nat))
    (h : RightWideClock (pushWR (e+1) (pushZ1R ((.W,w)::Rt)))) :
    RightClockBehind ((.W,w)::Rt) := by
  rcases h with h | h
  · exact h.elim
  · change RightClockBehind ((.W,e)::(.Z,0)::(.W,w)::Rt) at h
    exact h.elim False.elim (rightClockBehindZ _ _).mp

private theorem rightClockFSweepPair (S : List (TokR × Nat)) (hn : startsOR S=false)
    (h : RightWideClock (pushOR 1 (push01PairsR 1 S))) :
    RightClockBehind S := by
  rw [fPairWrite _ hn] at h
  rcases h with h | h
  · exact h.elim
  · simpa only [rightClockBehindO,rightClockBehindZ] using h

#print axioms rightClockBReadWord

private theorem rightClockBLongZExpose (c z : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hRL : RightLanguage ⟨.mBR,L,(.O,c)::(.Z,z+1)::R⟩) (h : RightWideClock R) :
    RightClockBehind ((.O,c)::(.Z,z+1)::R) := by
  cases hRL with
  | pure _ hp =>
    exact rightClockInTail _ _ (rightClockOverZExpose _ _ hp h)

private theorem rightClockBAfterLongZ (c z : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hRL : RightLanguage ⟨.mBR,L,(.O,c)::(.Z,z+2)::R⟩)
    (h : RightWideClock (pushOR 1 (tailZR z R))) : RightClockBehind ((.O,c)::(.Z,z+2)::R) :=
  rightClockInTail _ _ (rightClockZTailPushOne _ _ _ (ndBLongZPure _ _ _ _ hRL) h)

private theorem rightClockCPushZeroAfterOne (S : List (TokR × Nat))
    (hv : validSideR S=true) (h : RightWideClock (pushZ1R (pushOR 1 S))) :
    RightWideClock S :=
  h.elim (fun h => (rightClockPushZNoLong _ h).elim) (rightClockPushZeroAfterOneBehind _ hv)

set_option maxHeartbeats 4000000 in
theorem oneStepRightWideClockNeedsOldOrB (s t : Config)
    (canonical : validSideR s.R=true)
    (guarded : accMode s.mode (dfaL s.L) (dfaR s.R)=true)
    (hRL : RightLanguage s)
    (hC : s.mode=.mCL → ¬ ThreeOrMore s.L)
    (hC2 : s.mode=.mCL → ∀ R, s.R≠(.O,1)::R)
    (hE : s.mode=.mEL → WTop s.R)
    (hB : s.mode=.mBR → ¬ ZeroRight s.R)
    (hF : s.mode=.mFL → ∃ a L, s.L=(.O,a)::L ∧ (a=0 ∨ a=2))
    (hs : stepMacro s=some t) (h : RightWideClock t.R) :
    RightWideClock s.R ∨ RightClockBPrecursor s := by
  rcases s with ⟨m,L,S⟩
  cases m with
  | mAR =>
    left
    macro_cases hs into t
    all_goals dsimp only at h ⊢
    all_goals first
      | exact h.elim False.elim False.elim
      | exact Or.inr (rightClockOverZExpose _ _ (pureAList _ _ hRL) h)
      | exact Or.inr (rightClockZTailPushOne _ _ _ (pureAList _ _ hRL) h)
      | exact rightClockATailWrite _ _ canonical h
      | exact Or.inr (rightClockOverWPushOne _ _ h)
      | exact Or.inr (rightClockOverWExpose _ _ h)
  | mBR =>
    macro_cases hs into t
    all_goals dsimp only at h ⊢
    all_goals first
      | (simp [RightWideClock,RightClockLong,RightClockBehind,RightClockBehindTop] at h; done)
      | exact (hB rfl ⟨_,_,rfl⟩).elim
      | (rcases rightClockBReadWord _ _ _ guarded h with hh | ⟨w,T,rfl,rfl⟩
         · exact Or.inl (Or.inr hh)
         · exact Or.inr ⟨rfl,w,T,rfl⟩)
      | exact Or.inl (Or.inr (rightClockBOZOneExpose _ _ _ hRL h))
      | exact Or.inl (Or.inr (rightClockBLongZExpose _ _ _ _ hRL h))
      | exact Or.inl (Or.inr (rightClockBAfterLongZ _ _ _ _ hRL h))
      | exact Or.inl (Or.inr (rightClockInTail _ _ (rightClockOverWExpose _ _ h)))
      | exact Or.inl (Or.inr (rightClockInTail _ _ (rightClockOverWPushOne _ _ h)))
      | (have hv := rightClockValidTail _ _ canonical
         exact Or.inl (Or.inr (rightClockInTail _ _ (rightClockBWriteWord _ _ hv h))))
  | mCL =>
    left
    macro_cases hs into t
    all_goals dsimp only at h ⊢
    all_goals first
      | exact (hC rfl ⟨_,_,rfl⟩).elim
      | exact h
      | exact rightClockCAddingOne _ (hC2 rfl) h
      | exact rightClockCPushZeroAfterOne _ canonical h
  | mEL =>
    left
    obtain ⟨w,R,hR⟩ := hE rfl
    change S=(.W,w)::R at hR
    subst S
    macro_cases hs into t
    all_goals dsimp only at h ⊢
    all_goals first
      | exact h
      | exact Or.inr (rightClockPushOneOnW _ _ h)
      | exact Or.inr ((rightClockBehindPushExistingW _ _ _).mp (h.elim False.elim id))
      | exact Or.inr ((rightClockBehindZ _ _).mp (rightClockPushOneOnZ _ _ h))
      | exact Or.inr (rightClockEReset _ _ _ h)
  | mFL =>
    left
    obtain ⟨a,T,hL,ha⟩ := hF rfl
    change L=_ at hL
    subst L
    have hn : startsOR S=false := by
      rcases S with _ | ⟨⟨t,j⟩,Rt⟩
      · rfl
      cases t with
      | Z => rfl
      | W => rfl
      | O => exact (fGuardNoRightO _ _ _ guarded).elim
    rcases ha with rfl | rfl
    · obtain ⟨_,hr⟩ := fRightProj 0 T S _ rfl hs
      rw [hr] at h
      exact Or.inr (rightClockPushOneOnNonO _ hn h)
    · obtain ⟨_,hr⟩ := fRightProj 2 T S _ rfl hs
      rw [hr] at h
      exact Or.inr (rightClockFSweepPair _ hn h)

theorem rightWideClockNeedsEarlierB {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hW : RightWideClock s.R) :
    ∃ i p, i<n ∧ MacroAt i p ∧ RightClockBPrecursor p := by
  induction h with
  | root => exact hW.elim False.elim False.elim
  | @next k u v hu hs ih =>
    have hre := macroAtReach hu
    have hok : NoAShortObstructionBefore k := fun i hi p hp => ho i (by omega) p hp
    have hRL := rightLanguageBeforeObstruction hu canonical guarded hok
    have hC := cNoLongLeftFromRoot u hre canonical guarded
    have hC2 (hm : u.mode=.mCL) (R : List (TokR × Nat)) (hr : u.R=(.O,1)::R) :=
      cNoRightTwoBeforeShortObstruction hu canonical guarded hok hm R hr
    have hE := eRightFromRoot u hre guarded
    have hB := bRootRightNotZero u hre canonical
    have hF (hm : u.mode=.mFL) :=
      shortAFBeforeObstruction hu canonical guarded hok (Or.inr hm)
    rcases oneStepRightWideClockNeedsOldOrB u v (canonical _ hre).2 (guarded _ hre) hRL hC hC2 hE hB hF hs hW with h | h
    · obtain ⟨i,p,hi,hp,hB⟩ := ih hok h
      exact ⟨i,p,by omega,hp,hB⟩
    · exact ⟨k,u,by omega,hu,h⟩

#print axioms rightWideClockNeedsEarlierB

private theorem cBeforeOlderBareEStripWide (g w : Nat) (R S : List (TokR × Nat))
    (h : CBeforeOlderBareEStrip g 1 ((.Z,0)::(.W,w)::R) S) :
    RightWideClock S := by
  cases h with
  | longO hg => exact Or.inl trivial
  | word w hw => exact Or.inr (Or.inr (Or.inl trivial))

/-- The non-bare-E cases of the no-reset C branch share a right-side
ancestor. This implication does not exclude that ancestor from blank. -/
theorem cNoResetClockNeedsRightBOrLargeE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ RightClockBPrecursor p) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) := by
  obtain ⟨i,u,a,d,S,hi,hu,hInput,hR⟩ :=
    cNoResetClockNeedsEarlierCBoundary h canonical guarded ho hwide hpair hm k t b L R ht hl hr
  have hoi : NoAShortObstructionBefore i := fun j hj p hp => ho j (by
    cases hInput <;> omega) p hp
  have early (hi' : i<n) (hw : RightWideClock u.R) :
      ∃ j p, j<n ∧ MacroAt j p ∧ RightClockBPrecursor p := by
    obtain ⟨j,p,hj,hp,hB⟩ := rightWideClockNeedsEarlierB hu canonical guarded hoi hw
    exact ⟨j,p,by omega,hp,hB⟩
  cases hInput with
  | largeE => exact Or.inr ⟨i,d,S,hi,hu,hR⟩
  | zeroBviaC g j T hs hw =>
    exact Or.inl (early (by omega) (cBeforeOlderBareEStripWide g d S T hw))
  | zeroC g j T hs hw =>
    exact Or.inl (early (by omega) (cBeforeOlderBareEStripWide g d S T hw))
  | wordC p g j T hp hj hs hw =>
    exact Or.inl (early (by omega) (cBeforeOlderBareEStripWide g d S T hw))

#print axioms cNoResetClockNeedsRightBOrLargeE

inductive RightClockBInput : Config → Prop
  | viaA (w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      RightClockBInput ⟨.mAR,L,(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩
  | viaB (c w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      RightClockBInput ⟨.mBR,L,(.O,c)::(.Z,1)::(.W,0)::(.Z,0)::(.W,w)::R⟩

theorem rightClockBNeedsInput {n : Nat} {s : Config} (h : MacroAt n s) (hB : RightClockBPrecursor s) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ RightClockBInput p := by
  obtain ⟨hm,w,R,hr⟩ := hB
  cases h with
  | root => cases hr
  | @next i p s hp hs =>
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | exact (ndRightPushOneNotWord _ _ _ hr).elim
        | (dsimp only at hr; rw [hr] at hp; exact ⟨i,_,rfl,hp,.viaA _ _ _⟩)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ndRightPushOneNotWord _ _ _ hr).elim
        | (dsimp only at hr; rw [hr] at hp; exact ⟨i,_,rfl,hp,.viaB _ _ _ _⟩)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      exact (ndRightPushOneNotWord _ _ _ hr).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      macro_cases hs into s <;> try contradiction
      all_goals exact (ndRightPushOneNotWord _ _ _ hr).elim

#print axioms rightClockBNeedsInput

private def rightThreeTokenKey (r : Fin 22) (d : Nat) : Fin 22 :=
  dfaStepRec (dfaStepRec (dfaStepRec r .W d) .Z 0) .W 0

private def rightLongZeroKey (r : Fin 22) (d : Nat) : Fin 22 :=
  dfaStepRec (rightThreeTokenKey r d) .Z 1

private theorem rightLongZeroKeyBNeedsOneCore : ∀ l : Fin 8, ∀ r : Fin 22, ∀ d : Bool, ∀ c : Fin 3,
    accMode .mBR l (dfaStepRec (rightLongZeroKey r (if d then 0 else 1)) .O (c.val+1))=false := by decide

private theorem rightLongZeroKeyBNeedsOne (L : List (TokL × Nat)) (c d : Nat) (R : List (TokR × Nat))
    (h : accMode .mBR (dfaL L) (dfaR ((.O,c)::(.Z,1)::(.W,0)::(.Z,0)::(.W,d)::R))=true) : c=0 := by
  have aux (c : Nat) (r : Fin 22) (d : Bool) :
      accMode .mBR (dfaL L) (dfaStepRec (rightLongZeroKey r (if d then 0 else 1)) .O (c+1))=false := by
    rcases c with _ | _ | c
    · exact rightLongZeroKeyBNeedsOneCore _ r d 0
    · exact rightLongZeroKeyBNeedsOneCore _ r d 1
    · by_cases hc : (c+1)%2 == 0
      · simpa [dfaStepRec,hc] using rightLongZeroKeyBNeedsOneCore (dfaL L) r d 1
      · have hh : ((c+1)%2 == 0)=false := Bool.eq_false_iff.mpr hc
        simpa [dfaStepRec,hh] using rightLongZeroKeyBNeedsOneCore (dfaL L) r d 2
  cases c with
  | zero => rfl
  | succ c =>
    have h' : accMode .mBR (dfaL L) (dfaR ((.O,c+1)::(.Z,1)::(.W,0)::(.Z,0)::(.W,d)::R))=false := by
      cases d
      · exact aux c _ true
      · exact aux c _ false
    rw [h'] at h
    contradiction

private theorem rightLongZeroKeyABlockedCore : ∀ l : Fin 8, ∀ r : Fin 22, ∀ d e : Bool,
    accMode .mAR l (dfaStepRec (rightLongZeroKey r (if d then 0 else 1)) .W (if e then 0 else 1))=false := by decide

private theorem rightLongZeroKeyABlocked (L : List (TokL × Nat)) (d e : Nat) (R : List (TokR × Nat)) :
    accMode .mAR (dfaL L) (dfaR ((.W,e)::(.Z,1)::(.W,0)::(.Z,0)::(.W,d)::R))=false := by
  cases d <;> cases e
  · exact rightLongZeroKeyABlockedCore _ _ true true
  · exact rightLongZeroKeyABlockedCore _ _ true false
  · exact rightLongZeroKeyABlockedCore _ _ false true
  · exact rightLongZeroKeyABlockedCore _ _ false false

private theorem rightLongZeroKeyEmptyBBlockedCore : ∀ r : Fin 22, ∀ d : Bool, ∀ c : Fin 4,
    accMode .mBR 0 (dfaStepRec (dfaStepRec (rightLongZeroKey r (if d then 0 else 1)) .W 1) .O c.val)=false := by decide

private theorem rightLongZeroKeyEmptyBBlocked (c e d : Nat) (R : List (TokR × Nat)) :
    accMode .mBR 0 (dfaR ((.O,c)::(.W,e+1)::(.Z,1)::(.W,0)::(.Z,0)::(.W,d)::R))=false := by
  have aux (r : Fin 22) (d : Bool) :
      accMode .mBR 0 (dfaStepRec (dfaStepRec (rightLongZeroKey r (if d then 0 else 1)) .W 1) .O c)=false := by
    rcases c with _ | _ | c
    · exact rightLongZeroKeyEmptyBBlockedCore r d 0
    · exact rightLongZeroKeyEmptyBBlockedCore r d 1
    · by_cases h : c%2 == 0
      · simpa [dfaStepRec,h] using rightLongZeroKeyEmptyBBlockedCore r d 2
      · have hh : (c%2 == 0)=false := Bool.eq_false_iff.mpr h
        simpa [dfaStepRec,hh] using rightLongZeroKeyEmptyBBlockedCore r d 3
  cases d
  · exact aux _ true
  · exact aux _ false

set_option maxHeartbeats 2400000 in
theorem rightClockLongZeroBNeedsEarlierA {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (c w : Nat) (R : List (TokR × Nat))
    (hr : s.R=(.O,c)::(.Z,1)::(.W,0)::(.Z,0)::(.W,w)::R) :
    ∃ i p, i+2=n ∧ MacroAt i p ∧ p.mode=.mAR ∧ p.R=(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R := by
  have hCurrentGuard := guarded _ (macroAtReach h)
  rw [hm,hr] at hCurrentGuard
  have hc := rightLongZeroKeyBNeedsOne _ c w R hCurrentGuard
  subst c
  cases h with
  | root => cases hr
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hreach := macroAtReach hp
    have hRV := rightLanguageBeforeObstruction hp canonical guarded hprefix
    have hg := guarded _ hreach
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr
           rw [hr] at hRV
           exact (badZORightAtA _ _ _ _ hRV).elim)
        | (have hS := pushRightOneInv _ _ hr
           rw [hS] at hg
           rw [rightLongZeroKeyABlocked] at hg
           contradiction)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (dsimp only at hr
           rw [hr] at hRV
           exact (badSecondZORightAtB _ _ _ _ _ hRV).elim)
        | (have hS := pushRightOneInv _ _ hr
           rw [hS] at hg
           have aux (c e : Nat) (hne : ¬ (e%2 == 0)=true)
               (hg : accMode .mBR 0 (dfaR ((.O,c)::(.W,e)::(.Z,1)::(.W,0)::(.Z,0)::(.W,w)::R))=true) : False := by
             cases e with
             | zero => simp at hne
             | succ e => rw [rightLongZeroKeyEmptyBBlocked] at hg; contradiction
           exact (aux _ _ (by assumption) hg).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      have hS := pushRightOneInv _ _ hr
      have hc := cGuardRightO _ _ hg
      obtain ⟨a,T,ha⟩ := hc
      change S=_ at ha
      rw [hS] at ha
      cases ha
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,L',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change L = _ at hL
      subst L
      have hn : startsOR S=false := by
        rcases S with _ | ⟨⟨t,j⟩,Rt⟩
        · rfl
        cases t with
        | Z => rfl
        | W => rfl
        | O => exact (fGuardNoRightO _ _ _ hg).elim
      rcases ha with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 L' S s rfl hs
        have hS := pushOneOnNonOInv S _ hn (hproj.symm.trans hr)
        obtain ⟨i,hi,hA⟩ := fLongRightZeroNeedsA hp canonical guarded hprefix rfl _ 0 _ rfl hS
        exact ⟨i,_,by omega,hA,rfl,rfl⟩
      · obtain ⟨_,hproj⟩ := fRightProj 2 L' S s rfl hs
        change s.R=pushOR 1 (push01PairsR 1 S) at hproj
        rw [fPairWrite _ hn,hr] at hproj
        simp at hproj

theorem rightClockBNeedsOneOfTwoAHeads {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hB : RightClockBPrecursor s) :
    ∃ i p, i<n ∧ MacroAt i p ∧ p.mode=.mAR ∧
      ∃ w R, p.R=(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R ∨
             p.R=(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R := by
  obtain ⟨i,p,hi,hp,h⟩ := rightClockBNeedsInput h hB
  cases h with
  | viaA w L R => exact ⟨i,_,by omega,hp,rfl,w,R,Or.inl rfl⟩
  | viaB c w L R =>
    have hoi : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    obtain ⟨j,u,hj,hu,hm,hR⟩ := rightClockLongZeroBNeedsEarlierA hp canonical guarded hoi rfl c w R rfl
    exact ⟨j,u,by omega,hu,hm,w,R,Or.inr hR⟩

#print axioms rightClockLongZeroBNeedsEarlierA
#print axioms rightClockBNeedsOneOfTwoAHeads

inductive EOneWordZeroInput (w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) : Config → Prop
  | viaC : EOneWordZeroInput w L R ⟨.mCL,(.O,1)::L,(.O,0)::(.Z,0)::(.W,w)::R⟩
  | reset : EOneWordZeroInput w L R ⟨.mEL,(.O,0)::(.W,0)::L,(.W,w)::R⟩

private theorem cWriteOneWordZeroInverse (S R : List (TokR × Nat)) (w : Nat)
    (hO : StartsO S) (hr : pushZ1R (pushOR 1 S)=(.W,0)::(.Z,0)::(.W,w)::R) :
    S=(.O,0)::(.Z,0)::(.W,w)::R := by
  obtain ⟨a,T,rfl⟩ := hO
  cases a with
  | zero =>
    change pushWR 1 T=_ at hr
    exact congrArg (fun T => (.O,0)::T) (oneWordOverZeroRightInverse _ _ _ hr)
  | succ a => cases hr

theorem eOneWordZeroNeedsInitialOrReset {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mEL) (w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=L) (hr : s.R=(.W,0)::(.Z,0)::(.W,w)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ EOneWordZeroInput w L R p := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hre canonical guarded
    have hg := guarded _ hre
    have hEW := eRightFromRoot p hre guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR => macro_cases hs into s <;> contradiction
    | mBR => macro_cases hs into s <;> contradiction
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hcno rfl ⟨0,_,rfl⟩).elim
        | (have hS := cWriteOneWordZeroInverse _ _ _ (cGuardRightO _ _ hg) hr
           dsimp only at hS
           dsimp only at hl
           rw [hl,hS] at hp
           exact ⟨i,_,rfl,hp,.viaC⟩)
    | mEL =>
      obtain ⟨g,Rt,hR⟩ := hEW rfl
      change S=(.W,g)::Rt at hR
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (change (.W,_+_+1)::Rt=(.W,0)::(.Z,0)::(.W,w)::R at hr; cases hr)
        | (dsimp only at hl
           rw [hl] at hp
           change (.W,_)::(.Z,0)::(.W,g)::Rt=(.W,0)::(.Z,0)::(.W,w)::R at hr
           have h0 := (Prod.mk.inj (List.cons.inj hr).1).2
           have htail := (List.cons.inj (List.cons.inj hr).2).2
           cases htail
           subst_vars
           exact ⟨i,_,rfl,hp,.reset⟩)
    | mFL => macro_cases hs into s <;> contradiction

#print axioms eOneWordZeroNeedsInitialOrReset

private theorem aZeroThreeWordRejectsCore : ∀ l : Fin 8, ∀ r : Fin 22, ∀ d : Bool,
    accMode .mAR l (dfaStepRec (dfaStepRec r .W (if d then 0 else 1)) .Z 2)=false := by decide

private theorem aZeroThreeWordRejects (L : List (TokL × Nat)) (w : Nat) (R : List (TokR × Nat)) :
    accMode .mAR (dfaL L) (dfaR ((.Z,2)::(.W,w)::R))=false := by
  cases w
  · exact aZeroThreeWordRejectsCore _ _ true
  · exact aZeroThreeWordRejectsCore _ _ false

private theorem bOZeroFourWordRejectsCore : ∀ l : Fin 8, ∀ r : Fin 22, ∀ d : Bool, ∀ c : Fin 4,
    accMode .mBR l (dfaStepRec (dfaStepRec (dfaStepRec r .W (if d then 0 else 1)) .Z 3) .O c.val)=false := by decide

private theorem bOZeroFourWordRejects (L : List (TokL × Nat)) (c w : Nat) (R : List (TokR × Nat)) :
    accMode .mBR (dfaL L) (dfaR ((.O,c)::(.Z,3)::(.W,w)::R))=false := by
  have aux (r : Fin 22) (d : Bool) :
      accMode .mBR (dfaL L) (dfaStepRec (dfaStepRec (dfaStepRec r .W (if d then 0 else 1)) .Z 3) .O c)=false := by
    rcases c with _ | _ | c
    · exact bOZeroFourWordRejectsCore _ r d 0
    · exact bOZeroFourWordRejectsCore _ r d 1
    · by_cases h : c%2 == 0
      · simpa [dfaStepRec,h] using bOZeroFourWordRejectsCore (dfaL L) r d 2
      · have hh : (c%2 == 0)=false := Bool.eq_false_iff.mpr h
        simpa [dfaStepRec,hh] using bOZeroFourWordRejectsCore (dfaL L) r d 3
  cases w
  · exact aux _ true
  · exact aux _ false

private theorem ndTailZRToOneZero (a c w : Nat) (T R : List (TokR × Nat))
    (hv : validSideR ((.Z,c)::T)=true) (hr : tailZR a T=(.Z,0)::(.W,w)::R) :
    a=1 ∧ T=(.W,w)::R := by
  rcases a with _ | _ | a
  · change T=_ at hr
    subst T
    exact (adjacentZeroR c 0 _ hv).elim
  · exact ⟨rfl,(List.cons.inj hr).2⟩
  · cases hr

theorem cTwoLeftCannotRightOneZeroWord {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mCL) (w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::L) (hr : s.R=(.O,0)::(.Z,0)::(.W,w)::R) : False := by
  obtain ⟨i,u,hi,hu,hInput⟩ := cTwoEntryHasEarlierAB h canonical guarded hm L hl
  have hstep := macroAtStepTo hu (hi.symm ▸ h)
  have hre := macroAtReach hu
  have hv := (canonical _ hre).2
  have hg := guarded _ hre
  cases hInput with
  | fromA d S =>
    simp only [stepMacro,Option.some.injEq] at hstep
    have hr' := (congrArg GLCState.R hstep).trans hr
    obtain ⟨rfl,rfl⟩ := ndTailZRToOneZero _ _ _ _ _ hv (pushRightOneInv _ _ hr')
    exact Bool.noConfusion ((aZeroThreeWordRejects _ _ _).symm.trans hg)
  | fromBNonOne S hn =>
    rcases S with _ | ⟨⟨t,z⟩,S⟩
    · simp [stepMacro] at hstep
      subst s
      cases hr
    cases t with
    | O => cases hn
    | Z => exact (bRootRightNotZero _ hre canonical rfl ⟨z,S,rfl⟩).elim
    | W =>
      simp only [stepMacro,Option.some.injEq] at hstep
      exact (pushRightThreeNotOne _ _ ((congrArg GLCState.R hstep).trans hr))
  | fromBWrite c z T S hL =>
    simp only [stepMacro,Option.some.injEq] at hstep
    have hr' := (congrArg GLCState.R hstep).trans hr
    have hv' : validSideR ((.Z,z+2)::S)=true := rightClockValidTail (.O,c) _ hv
    obtain ⟨rfl,rfl⟩ := ndTailZRToOneZero _ _ _ _ _ hv' (pushRightOneInv _ _ hr')
    exact Bool.noConfusion ((bOZeroFourWordRejects _ _ _ _).symm.trans hg)

theorem eOneWordZeroNeedsReset {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mEL) (w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=L) (hr : s.R=(.W,0)::(.Z,0)::(.W,w)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mEL,(.O,0)::(.W,0)::L,(.W,w)::R⟩ := by
  obtain ⟨i,p,hi,hp,hP⟩ := eOneWordZeroNeedsInitialOrReset h canonical guarded hm w L R hl hr
  cases hP with
  | viaC => exact (cTwoLeftCannotRightOneZeroWord hp canonical guarded rfl w L R rfl rfl).elim
  | reset => exact ⟨i,hi,hp⟩

#print axioms eOneWordZeroNeedsReset
private def keyAOneZ (r : Fin 22) (d : Bool) : Fin 22 :=
  dfaStepRec (rightThreeTokenKey r (if d then 0 else 1)) .Z 0

private theorem keyAOneZAWCore : ∀ l : Fin 8, ∀ r : Fin 22, ∀ d e : Bool,
    accMode .mAR l (dfaStepRec (dfaStepRec (keyAOneZ r d) .O 0) .W (if e then 0 else 1))=false := by decide

private theorem keyAOneZAW (L : List (TokL × Nat)) (v w : Nat) (R : List (TokR × Nat)) :
    accMode .mAR (dfaL L) (dfaR ((.W,v)::(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R))=false := by
  cases w <;> cases v
  · exact keyAOneZAWCore _ _ true true
  · exact keyAOneZAWCore _ _ true false
  · exact keyAOneZAWCore _ _ false true
  · exact keyAOneZAWCore _ _ false false

private theorem keyAOneZEmptyBCore : ∀ r : Fin 22, ∀ d e : Bool, ∀ c : Fin 4,
    accMode .mBR 0 (dfaStepRec (dfaStepRec (dfaStepRec (keyAOneZ r d) .O 0) .W (if e then 0 else 1)) .O c.val)=false := by decide

private theorem keyAOneZEmptyB (c v w : Nat) (R : List (TokR × Nat)) :
    accMode .mBR 0 (dfaR ((.O,c)::(.W,v)::(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R))=false := by
  have aux (r : Fin 22) (d e : Bool) :
      accMode .mBR 0 (dfaStepRec (dfaStepRec (dfaStepRec (keyAOneZ r d) .O 0) .W (if e then 0 else 1)) .O c)=false := by
    rcases c with _ | _ | c
    · exact keyAOneZEmptyBCore r d e 0
    · exact keyAOneZEmptyBCore r d e 1
    · by_cases h : c%2 == 0
      · simpa [dfaStepRec,h] using keyAOneZEmptyBCore r d e 2
      · have hh : (c%2 == 0)=false := Bool.eq_false_iff.mpr h
        simpa [dfaStepRec,hh] using keyAOneZEmptyBCore r d e 3
  cases w <;> cases v
  · exact aux _ true true
  · exact aux _ true false
  · exact aux _ false true
  · exact aux _ false false

inductive AOneZeroKeyInput (w : Nat) (R : List (TokR × Nat)) : Config → Prop
  | viaB (c : Nat) (L : List (TokL × Nat)) :
    AOneZeroKeyInput w R ⟨.mBR,L,(.O,c)::(.Z,0)::(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩
  | viaC (L : List (TokL × Nat)) :
    AOneZeroKeyInput w R ⟨.mCL,L,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩
  | viaE (z : Nat) (L : List (TokL × Nat)) :
    AOneZeroKeyInput w R ⟨.mEL,(.O,0)::(.Z,z+1)::L,(.W,0)::(.Z,0)::(.W,w)::R⟩

set_option maxHeartbeats 2600000 in
theorem aOneZeroKeyNeedsBCE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mAR) (w : Nat) (R : List (TokR × Nat))
    (hr : s.R=(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ AOneZeroKeyInput w R p := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hC := cNoLongLeftFromRoot p hre canonical guarded
    have hCZ := cNoZeroLeftFromRoot p hre canonical guarded
    have hEW := eRightFromRoot p hre guarded
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals
        dsimp only at hr
        rw [hr] at hg
        rw [keyAOneZAW] at hg
        contradiction
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr; rw [hr] at hp; exact ⟨i,_,rfl,hp,.viaB _ _⟩)
        | (dsimp only at hr
           rw [hr] at hg
           exact Bool.noConfusion ((keyAOneZEmptyB _ _ _ _).symm.trans hg))
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hC rfl ⟨_,_,rfl⟩).elim
        | exact (hCZ rfl ⟨_,_,rfl⟩).elim
        | (dsimp only at hr; rw [hr] at hp; exact ⟨i,_,rfl,hp,.viaC _⟩)
    | mEL =>
      obtain ⟨g,Rt,hR⟩ := hEW rfl
      change S=(.W,g)::Rt at hR
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [pushOR] at hr; done)
        | (change (.O,0)::(.Z,0)::(.W,g)::Rt=_ at hr
           have htail := (List.cons.inj (List.cons.inj hr).2).2
           rw [htail] at hp
           exact ⟨i,_,rfl,hp,.viaE _ _⟩)
    | mFL => macro_cases hs into s <;> contradiction

#print axioms aOneZeroKeyNeedsBCE
set_option maxHeartbeats 2600000 in
theorem cOneZeroKeyNeedsEShortZero {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mCL) (w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=L) (hr : s.R=(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R) :
    ∃ i T, i+1=n ∧ MacroAt i
      ⟨.mEL,(.O,0)::T,(.W,0)::(.Z,0)::(.W,w)::R⟩ ∧
        ((T=[] ∧ L=[]) ∨ T=(.Z,0)::L) := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hv := (canonical _ hre).2
    have hC := cNoLongLeftFromRoot p hre canonical guarded
    have hBZ := bRootRightNotZero p hre canonical
    have hEW := eRightFromRoot p hre guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals
        have hR := pushRightOneInv _ _ hr
        obtain ⟨rfl,rfl⟩ := ndTailZRToOneZero _ _ _ _ _ hv hR
        rw [aZeroThreeWordRejects] at hg
        contradiction
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | exact (hBZ rfl ⟨_,_,rfl⟩).elim
        | exact (pushRightThreeNotOne _ _ hr).elim
        | (have hR := pushRightOneInv _ _ hr
           have hv' := rightClockValidTail _ _ hv
           obtain ⟨rfl,rfl⟩ := ndTailZRToOneZero _ _ _ _ _ hv' hR
           rw [bOZeroFourWordRejects] at hg
           contradiction)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals exact (hC rfl ⟨_,_,rfl⟩).elim
    | mEL =>
      obtain ⟨g,Rt,hR⟩ := hEW rfl
      change S=(.W,g)::Rt at hR
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [pushOR] at hr; done)
        | (change (.O,0)::(.Z,0)::(.W,g)::Rt=_ at hr
           have htail := (List.cons.inj (List.cons.inj hr).2).2
           rw [htail] at hp
           first
             | (have hL : L=[] := hl.symm
                subst L
                exact ⟨i,[],rfl,hp,Or.inl ⟨rfl,rfl⟩⟩)
             | (dsimp only at hl
                rw [hl] at hp
                exact ⟨i,_,rfl,hp,Or.inr rfl⟩))
    | mFL => macro_cases hs into s <;> contradiction

#print axioms cOneZeroKeyNeedsEShortZero
private theorem keyPairUnderWordAtA (L : List (TokL × Nat)) (v : Nat) (Q : List (TokR × Nat))
    (h : RightLanguage ⟨.mAR,L,(.W,v)::(.Z,0)::(.O,0)::Q⟩) : False := by
  cases h with
  | pure _ hp => simp [pureR] at hp

private theorem keyPairUnderOAndWordAtB (L : List (TokL × Nat)) (c v : Nat) (Q : List (TokR × Nat))
    (h : RightLanguage ⟨.mBR,L,(.O,c)::(.W,v)::(.Z,0)::(.O,0)::Q⟩) : False := by
  cases h with
  | pure _ hp => simp [pureR] at hp

set_option maxHeartbeats 2600000 in
theorem bRightPairNeedsFOrigins {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (Q : List (TokR × Nat))
    (hr : s.R=(.O,0)::(.Z,0)::(.O,0)::Q) :
    ∃ i L, i+1=n ∧
      (MacroAt i ⟨.mFL,(.O,0)::L,(.Z,0)::(.O,0)::Q⟩ ∨
       MacroAt i ⟨.mFL,(.O,2)::L,Q⟩) := by
  cases h with
  | root => cases hr
  | @next k p s hp hs =>
    have hprefix : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have hreach := macroAtReach hp
    have hRL := rightLanguageBeforeObstruction hp canonical guarded hprefix
    have hg := guarded _ hreach
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr
           rw [hr] at hRL
           exact (badZORightAtA _ _ _ _ hRL).elim)
        | (have hS := pushRightOneInv _ _ hr
           rw [hS] at hRL
           exact (keyPairUnderWordAtA _ _ _ hRL).elim)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (dsimp only at hr
           rw [hr] at hRL
           exact (badSecondZORightAtB _ _ _ _ _ hRL).elim)
        | (have hS := pushRightOneInv _ _ hr
           rw [hS] at hRL
           exact (keyPairUnderOAndWordAtB _ _ _ _ hRL).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      have hS := pushRightOneInv _ _ hr
      obtain ⟨a,T,ha⟩ := cGuardRightO _ _ hg
      change S=_ at ha
      rw [hS] at ha
      cases ha
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,L',hL,ha⟩ := shortAFBeforeObstruction hp canonical guarded hprefix (Or.inr rfl)
      change L = _ at hL
      subst L
      have hn : startsOR S=false := by
        rcases S with _ | ⟨⟨t,j⟩,Rt⟩
        · rfl
        cases t with
        | Z => rfl
        | W => rfl
        | O => exact (fGuardNoRightO _ _ _ hg).elim
      rcases ha with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 L' S s rfl hs
        have hS := pushOneOnNonOInv S _ hn (hproj.symm.trans hr)
        subst S
        exact ⟨k,L',rfl,Or.inl hp⟩
      · obtain ⟨_,hproj⟩ := fRightProj 2 L' S s rfl hs
        change s.R=pushOR 1 (push01PairsR 1 S) at hproj
        rw [fPairWrite _ hn,hr] at hproj
        have hS := (List.cons.inj (List.cons.inj (List.cons.inj hproj).2).2).2
        subst S
        exact ⟨k,L',rfl,Or.inr hp⟩

#print axioms bRightPairNeedsFOrigins
private theorem rightBPairHeadOne (L : List (TokL × Nat)) (c : Nat) (R : List (TokR × Nat))
    (h : RightLanguage ⟨.mBR,L,(.O,c)::(.Z,0)::(.O,0)::R⟩) : c=0 := by
  cases h with
  | pure _ hp => simp [pureR] at hp
  | bPair => rfl

theorem aOneZeroKeyNeedsFOrEReset {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mAR) (w : Nat) (R : List (TokR × Nat))
    (hr : s.R=(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R) :
    (∃ i L, i+2=n ∧
       (MacroAt i ⟨.mFL,(.O,0)::L,(.Z,0)::(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩ ∨
        MacroAt i ⟨.mFL,(.O,2)::L,(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩)) ∨
    (∃ i z L, i+2=n ∧ MacroAt i
      ⟨.mEL,(.O,0)::(.W,0)::(.O,0)::(.Z,z+1)::L,(.W,w)::R⟩) ∨
    (∃ i L, i+3=n ∧ MacroAt i
      ⟨.mEL,(.O,0)::(.W,0)::(.O,0)::L,(.W,w)::R⟩ ∧
        (L=[] ∨ ∃ T, L=(.Z,0)::T)) := by
  obtain ⟨i,p,hi,hp,hP⟩ := aOneZeroKeyNeedsBCE h canonical guarded hm w R hr
  cases hP with
  | viaB c L =>
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hc := rightBPairHeadOne L c _ (rightLanguageBeforeObstruction hp canonical guarded hpre)
    subst c
    obtain ⟨j,T,hj,hF⟩ := bRightPairNeedsFOrigins hp canonical guarded hpre rfl _ rfl
    exact Or.inl ⟨j,T,by omega,hF⟩
  | viaC L =>
    obtain ⟨j,T,hj,hE,hT⟩ := cOneZeroKeyNeedsEShortZero hp canonical guarded rfl w L R rfl rfl
    obtain ⟨k,hk,hE'⟩ := eOneWordZeroNeedsReset hE canonical guarded rfl w _ R rfl rfl
    exact Or.inr (Or.inr ⟨k,T,by omega,hE',hT.elim (fun h => Or.inl h.1) (fun h => Or.inr ⟨L,h⟩)⟩)
  | viaE z L =>
    obtain ⟨j,hj,hE⟩ := eOneWordZeroNeedsReset hp canonical guarded rfl w _ R rfl rfl
    exact Or.inr (Or.inl ⟨j,z,L,by omega,hE⟩)

#print axioms aOneZeroKeyNeedsFOrEReset
private theorem eOddResetBreaksScope (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : OddWordScope ⟨.mEL,(.O,0)::(.W,0)::(.O,0)::L,R⟩) : False := by
  change OnlyHeadOddOneWord ((.O,0)::(.W,0)::(.O,0)::L) at h
  exact h _ _ rfl (oddWordToRun _ (show WordOneOdd ((.W,0)::(.O,0)::L) from rfl))

theorem aOneZeroKeyNeedsFBeforeCWordFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mAR) (w : Nat) (R : List (TokR × Nat))
    (hr : s.R=(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R) :
    ∃ i L, i+2=n ∧
       (MacroAt i ⟨.mFL,(.O,0)::L,(.Z,0)::(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩ ∨
        MacroAt i ⟨.mFL,(.O,2)::L,(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩) := by
  have scope (i : Nat) (hi : i<n) (p : Config) (hp : MacroAt i p) : OddWordScope p :=
    oddWordScopeBeforeCWordFrontier hp canonical guarded (fun j hj u hu => ho j (by omega) u hu)
      (fun j hj u hu => hpair j (by omega) u hu)
      (fun j hj u hu => hwide j (by omega) u hu) (fun j hj u hu => hC j (by omega) u hu)
  rcases aOneZeroKeyNeedsFOrEReset h canonical guarded ho hm w R hr with hF | ⟨i,z,L,hi,he⟩ | ⟨i,L,hi,he,_⟩
  · exact hF
  · exact (eOddResetBreaksScope _ _ (scope i (by omega) _ he)).elim
  · exact (eOddResetBreaksScope _ _ (scope i (by omega) _ he)).elim

#print axioms aOneZeroKeyNeedsFBeforeCWordFrontier
inductive AZeroKeyInput (w : Nat) (R : List (TokR × Nat)) : Config → Prop
  | viaA (v : Nat) (L : List (TokL × Nat)) :
    v%2=1 → AZeroKeyInput w R ⟨.mAR,L,(.W,v)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩
  | viaB (c v : Nat) :
    v%2=0 → AZeroKeyInput w R ⟨.mBR,[],(.O,c)::(.W,v)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩

set_option maxHeartbeats 2600000 in
theorem aZeroKeyNeedsWordSweep {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mAR) (w : Nat) (R : List (TokR × Nat))
    (hr : s.R=(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ AZeroKeyInput w R p := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hv := (canonical _ hre).2
    have hC := cNoLongLeftFromRoot p hre canonical guarded
    have hEW := eRightFromRoot p hre guarded
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals
        dsimp only at hr
        rw [hr] at hp
        refine ⟨i,_,rfl,hp,.viaA _ _ ?_⟩
        have hn := ‹¬ (_ % 2 == 0) = true›
        simp only [beq_iff_eq] at hn
        omega
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr; rw [hr] at hv
           exact (adjacentZeroR 0 0 _ (rightClockValidTail _ _ hv)).elim)
        | (dsimp only at hr; rw [hr] at hp
           exact ⟨i,_,rfl,hp,.viaB _ _ (by simpa using ‹(_ % 2 == 0) = true›)⟩)
    | mCL =>
      have hCO := cGuardRightO L S hg
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hC rfl ⟨_,_,rfl⟩).elim
        | (obtain ⟨c,T,hT⟩ := hCO; dsimp only at hr; rw [hr] at hT; cases hT)
    | mEL =>
      obtain ⟨g,Rt,hR⟩ := hEW rfl
      change S=(.W,g)::Rt at hR
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals simp [pushOR,pushZ1R] at hr
    | mFL => macro_cases hs into s <;> contradiction

#print axioms aZeroKeyNeedsWordSweep

private theorem emptyKeyRejectsLongOCore : ∀ r : Fin 22, ∀ e f o : Bool,
    accMode .mBR 0
      (dfaStepRec (dfaStepRec (dfaStepRec (rightThreeTokenKey r (if e then 0 else 1)) .Z 0)
          .W (if f then 0 else 1)) .O (if o then 2 else 3))=false := by decide

private theorem emptyKeyRejectsLongO (c v w : Nat) (R : List (TokR × Nat)) :
    accMode .mBR 0 (dfaR ((.O,c+2)::(.W,v)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R))=false := by
  have aux (r : Fin 22) (e f : Bool) :
      accMode .mBR 0
        (dfaStepRec (dfaStepRec (dfaStepRec (rightThreeTokenKey r (if e then 0 else 1)) .Z 0)
            .W (if f then 0 else 1)) .O (c+2))=false := by
    by_cases h : c%2 == 0
    · simpa [dfaStepRec,h] using emptyKeyRejectsLongOCore r e f true
    · have hh : (c%2 == 0)=false := Bool.eq_false_iff.mpr h
      simpa [dfaStepRec,hh] using emptyKeyRejectsLongOCore r e f false
  cases v <;> cases w
  · exact aux _ true true
  · exact aux _ false true
  · exact aux _ true false
  · exact aux _ false false

theorem emptyBKeyHasTwoO {n : Nat} {s : Config} (h : MacroAt n s)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mBR) (hl : s.L=[]) (c v w : Nat) (R : List (TokR × Nat))
    (hr : s.R=(.O,c)::(.W,v)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R) : c=1 := by
  have hre := macroAtReach h
  obtain ⟨k,T,hT⟩ := bEmptyRightLongFromRoot s hre guarded hm hl
  have hc : c=k+1 := (Prod.mk.inj (List.cons.inj (hr.symm.trans hT)).1).2
  subst c
  cases k with
  | zero => rfl
  | succ k =>
    have hg := guarded s hre
    rw [hm,hl,hr] at hg
    exact Bool.noConfusion ((emptyKeyRejectsLongO k v w R).symm.trans hg)

#print axioms emptyBKeyHasTwoO
theorem emptyBRightTwoNeedsC {n : Nat} {s : Config} (h : MacroAt n s)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R) = true)
    (hm : s.mode=.mBR) (hl : s.L=[]) (R : List (TokR × Nat)) (hr : s.R=(.O,1)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mCL,[(.O,0)],(.O,0)::R⟩ := by
  cases h with
  | root => simp [macroRoot] at hl
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hAL := aLeftFromRoot p hre
    have hg := guarded _ hre
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (aWordSweepLeftNonempty _ _ (hAL rfl) hl).elim
        | (obtain ⟨k,T,hT⟩ := oPushPositive 0 L
           change pushOL 1 L = [] at hl
           rw [hT] at hl
           cases hl)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (obtain ⟨k,T,hT⟩ := oPushPositive 1 _
           rw [hT] at hl
           cases hl)
        | (simp at hl)
    | mCL =>
      obtain ⟨k,T,hT⟩ := cGuardRightO L S hg
      change S=_ at hT
      subst S
      macro_cases hs into s <;> try contradiction
      dsimp only at hl hr
      have hh := List.cons.inj hr
      obtain rfl : k=0 := by have := (Prod.mk.inj hh.1).2; omega
      rw [hl,hh.2] at hp
      exact ⟨i,rfl,hp⟩
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (obtain ⟨k,T,hT⟩ := oPushPositive 0 _
           rw [hT] at hl
           cases hl)
        | (obtain ⟨k,T,hT⟩ := oPushPositive 2 _
           rw [hT] at hl
           cases hl)
        | (simp at hl)

#print axioms emptyBRightTwoNeedsC
theorem singletonCOneWordNeedsBareE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mCL) (hl : s.L=[(.O,0)]) (v : Nat) (R : List (TokR × Nat))
    (hr : s.R=(.O,0)::(.W,v)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mEL,[(.Z,0),(.O,0)],(.W,v)::R⟩ := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have ha := aLeftFromRoot p hre
    have hc := cNoLongLeftFromRoot p hre canonical guarded
    have hBZ := bRootRightNotZero p hre canonical
    have he := eRightFromRoot p hre guarded
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨k,T,hT⟩ := pushOneOnO_count _ (ha rfl)
      dsimp only at hl
      rw [hT] at hl
      simp at hl
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | exact (hBZ rfl ⟨_,_,rfl⟩).elim
        | exact (pushRightThreeNotOne _ _ hr).elim
        | exact (twoAfterZeroNotSingle _ _ _ hl).elim
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals exact (hc rfl ⟨_,_,rfl⟩).elim
    | mEL =>
      obtain ⟨d,T,hT⟩ := he rfl
      change S=(.W,d)::T at hT
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hl; done)
        | (change (.O,0)::(.Z,0)::(.W,d)::T=_ at hr; cases hr)
        | (dsimp only at hl
           rw [hl] at hp
           change (.O,0)::(.W,d)::T=_ at hr
           rw [(List.cons.inj hr).2] at hp
           exact ⟨i,rfl,hp⟩)
    | mFL => macro_cases hs into s <;> contradiction

#print axioms singletonCOneWordNeedsBareE
theorem emptyBKeyNeedsBareE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mBR) (hl : s.L=[]) (c v w : Nat) (R : List (TokR × Nat))
    (hr : s.R=(.O,c)::(.W,v)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R) :
    ∃ i, i+2=n ∧ MacroAt i
      ⟨.mEL,[(.Z,0),(.O,0)],(.W,v)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩ := by
  obtain rfl := emptyBKeyHasTwoO h guarded hm hl c v w R hr
  obtain ⟨i,hi,hC⟩ := emptyBRightTwoNeedsC h guarded hm hl _ hr
  obtain ⟨j,hj,hE⟩ := singletonCOneWordNeedsBareE hC canonical guarded rfl rfl v _ rfl
  exact ⟨j,by omega,hE⟩

#print axioms emptyBKeyNeedsBareE
inductive EKeyWordInput (v w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) : Config → Prop
  | viaC (d : Nat) : v=d+1 →
    EKeyWordInput v w L R ⟨.mCL,(.O,1)::L,(.O,0)::(.W,d)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩
  | viaBare (d g : Nat) : v=g+d+1 →
    EKeyWordInput v w L R ⟨.mEL,(.W,d)::L,(.W,g)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩
  | viaReset :
    EKeyWordInput v w L R ⟨.mEL,(.O,0)::(.W,v)::L,(.W,0)::(.Z,0)::(.W,w)::R⟩

private theorem cWriteWordKeyRightInverse (S R : List (TokR × Nat)) (v w : Nat)
    (hO : StartsO S) (hv : validSideR S=true)
    (hr : pushZ1R (pushOR 1 S)=(.W,v)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R) :
    (v=0 ∧ S=(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R) ∨
    (∃ d, v=d+1 ∧ S=(.O,0)::(.W,d)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R) := by
  obtain ⟨a,T,rfl⟩ := hO
  cases a with
  | zero =>
    change pushWR 1 T=_ at hr
    rcases T with _ | ⟨⟨t,c⟩,T⟩
    · simp [pushWR] at hr
    cases t with
    | O => exact (adjacentR _ _ _ hv).elim
    | Z =>
      change (.W,0)::(.Z,c)::T=_ at hr
      cases hr
      exact Or.inl ⟨rfl,rfl⟩
    | W =>
      change (.W,c+1)::T=_ at hr
      cases hr
      exact Or.inr ⟨c,rfl,rfl⟩
  | succ a => cases hr

set_option maxHeartbeats 2600000 in
theorem eKeyWordNeedsExactInput {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mEL) (v w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=L) (hr : s.R=(.W,v)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ EKeyWordInput v w L R p := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hre canonical guarded
    have hg := guarded _ hre
    have hv := (canonical _ hre).2
    have hEW := eRightFromRoot p hre guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR => macro_cases hs into s <;> contradiction
    | mBR => macro_cases hs into s <;> contradiction
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hcno rfl ⟨0,_,rfl⟩).elim
        | (have hS := cWriteWordKeyRightInverse _ _ _ _ (cGuardRightO _ _ hg) hv hr
           dsimp only at hS hl
           rw [hl] at hp
           rcases hS with ⟨rfl,rfl⟩ | ⟨d,hD,rfl⟩
           · exact (cTwoLeftCannotRightOneZeroWord hp canonical guarded rfl 0 L _ rfl rfl).elim
           · exact ⟨i,_,rfl,hp,.viaC d hD⟩)
    | mEL =>
      obtain ⟨g,Rt,hR⟩ := hEW rfl
      change S=(.W,g)::Rt at hR
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (rename_i _ d T
           change (.W,g+d+1)::Rt=(.W,v)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R at hr
           have hv := (Prod.mk.inj (List.cons.inj hr).1).2
           have ht := (List.cons.inj hr).2
           dsimp only at hl
           rw [hl,ht] at hp
           exact ⟨i,_,rfl,hp,.viaBare d g hv.symm⟩)
        | (dsimp only at hl
           rw [hl] at hp
           change (.W,_)::(.Z,0)::(.W,g)::Rt=(.W,v)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R at hr
           have h0 := (Prod.mk.inj (List.cons.inj hr).1).2
           have htail := (List.cons.inj (List.cons.inj hr).2).2
           cases htail
           subst_vars
           exact ⟨i,_,rfl,hp,.viaReset⟩)
    | mFL => macro_cases hs into s <;> contradiction

#print axioms eKeyWordNeedsExactInput
theorem bareEKeyNeedsResetOrC {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mEL) (v w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=L) (hr : s.R=(.W,v)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R) :
    (∃ i, i+1=n ∧ MacroAt i ⟨.mEL,(.O,0)::(.W,v)::L,(.W,0)::(.Z,0)::(.W,w)::R⟩) ∨
    (∃ i d, i+1=n ∧ v=d+1 ∧ MacroAt i
      ⟨.mCL,(.O,1)::L,(.O,0)::(.W,d)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩) ∨
    (∃ i k d, i+2=n ∧ v=d+k+2 ∧ MacroAt i
      ⟨.mCL,(.O,1)::(.W,k)::L,(.O,0)::(.W,d)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩) := by
  obtain ⟨i,p,hi,hp,hP⟩ := eKeyWordNeedsExactInput h canonical guarded hm v w L R hl hr
  cases hP with
  | viaReset => exact Or.inl ⟨i,hi,hp⟩
  | viaC d hd => exact Or.inr (Or.inl ⟨i,d,hi,hd,hp⟩)
  | viaBare k g hk =>
    obtain ⟨j,t,hj,ht,hT⟩ := eKeyWordNeedsExactInput hp canonical guarded rfl g w ((.W,k)::L) R rfl rfl
    have hv := (canonical _ (macroAtReach ht)).1
    cases hT with
    | viaC d hd => exact Or.inr (Or.inr ⟨j,k,d,by omega,by omega,ht⟩)
    | viaBare d b hB => exact (adjacentWordL _ _ _ hv).elim
    | viaReset =>
      have hv' : validSideL ((.W,g)::(.W,k)::L)=true := by
        simpa [validSideL] using hv
      exact (adjacentWordL _ _ _ hv').elim

#print axioms bareEKeyNeedsResetOrC
/-- Material after the zero run in the right key. Counts are stored minus one. -/
def RightKeyBase : List (TokR × Nat) → Prop
  | (.W,0)::(.Z,0)::(.W,_)::_ => True
  | _ => False

def RightKeyAtHead : List (TokR × Nat) → Prop
  | (.Z,_)::R => RightKeyBase R
  | _ => False

def HasRightKey : List (TokR × Nat) → Prop
  | [] => False
  | a::R => RightKeyAtHead (a::R) ∨ HasRightKey R

def ALongKeyWriter (s : Config) : Prop :=
  s.mode=.mAR ∧ (∃ L, s.L=(.O,2)::L) ∧ ∃ R, s.R=(.O,0)::R ∧ RightKeyBase R

inductive RightKeyScope : Config → Prop
  | none (s : Config) : ¬ HasRightKey s.R → RightKeyScope s
  | fHead (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      RightKeyBase R → ¬HasRightKey R → RightKeyScope ⟨.mFL,(.O,0)::L,(.Z,0)::R⟩
  | bHead (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      RightKeyBase R → ¬HasRightKey R → RightKeyScope ⟨.mBR,L,(.O,0)::(.Z,0)::R⟩

private theorem rightKeyTail (a : TokR × Nat) (R : List (TokR × Nat))
    (h : ¬HasRightKey (a::R)) : ¬HasRightKey R :=
  fun hr => h (Or.inr hr)

private theorem rightKeyNoO (d : Nat) (R : List (TokR × Nat)) :
    ¬HasRightKey ((.O,d)::R) ↔ ¬HasRightKey R := by
  simp [HasRightKey,RightKeyAtHead]

private theorem rightKeyNoW (d : Nat) (R : List (TokR × Nat)) :
    ¬HasRightKey ((.W,d)::R) ↔ ¬HasRightKey R := by
  simp [HasRightKey,RightKeyAtHead]

private theorem rightKeyNoZ (d : Nat) (R : List (TokR × Nat)) :
    ¬HasRightKey ((.Z,d)::R) ↔ ¬RightKeyBase R ∧ ¬HasRightKey R := by
  simp [HasRightKey,RightKeyAtHead]

private theorem rightKeyPushO (k : Nat) (R : List (TokR × Nat))
    (h : ¬HasRightKey R) : ¬HasRightKey (pushOR k R) := by
  cases k with
  | zero => exact h
  | succ k =>
    rcases R with _ | ⟨⟨t,d⟩,R⟩
    · simp [pushOR,HasRightKey,RightKeyAtHead]
    cases t with
    | O => exact (rightKeyNoO _ _).mpr (rightKeyTail _ _ h)
    | Z => exact (rightKeyNoO _ _).mpr h
    | W => exact (rightKeyNoO _ _).mpr h

private theorem rightKeyPushW (k : Nat) (R : List (TokR × Nat))
    (h : ¬HasRightKey R) : ¬HasRightKey (pushWR k R) := by
  cases k with
  | zero => exact h
  | succ k =>
    rcases R with _ | ⟨⟨t,d⟩,R⟩
    · simp [pushWR,HasRightKey,RightKeyAtHead]
    cases t with
    | O => exact (rightKeyNoW _ _).mpr h
    | Z => exact (rightKeyNoW _ _).mpr h
    | W => exact (rightKeyNoW _ _).mpr (rightKeyTail _ _ h)

private theorem rightKeyTailW (e : Nat) (R : List (TokR × Nat))
    (h : ¬HasRightKey ((.W,e)::R)) : ¬HasRightKey (tailWR e R) := by
  have hn := rightKeyTail _ _ h
  cases e with
  | zero => exact hn
  | succ e => exact (rightKeyNoW _ _).mpr hn

private theorem rightKeyTailZ (e k : Nat) (R : List (TokR × Nat))
    (h : ¬HasRightKey ((.Z,k)::R)) : ¬HasRightKey (tailZR e R) := by
  have hn := (rightKeyNoZ _ _).mp h
  cases e with
  | zero => exact hn.2
  | succ e => exact (rightKeyNoZ _ _).mpr hn

private theorem rightKeyPushZOnO (c : Nat) (R : List (TokR × Nat))
    (h : ¬HasRightKey R) : ¬HasRightKey (pushZ1R ((.O,c)::R)) := by
  rcases c with _ | _ | c
  · exact (rightKeyNoZ _ _).mpr ⟨by simp [RightKeyBase],(rightKeyNoO _ _).mpr h⟩
  · exact rightKeyPushW 1 _ h
  · exact (rightKeyNoW _ _).mpr ((rightKeyNoO _ _).mpr h)

private theorem rightKeyPushZAfterOne (k : Nat) (R : List (TokR × Nat))
    (h : ¬HasRightKey R) : ¬HasRightKey (pushZ1R (pushOR (k+1) R)) := by
  rcases R with _ | ⟨⟨t,d⟩,R⟩
  · exact rightKeyPushZOnO _ _ h
  cases t with
  | O => exact rightKeyPushZOnO _ _ (rightKeyTail _ _ h)
  | Z => exact rightKeyPushZOnO _ _ h
  | W => exact rightKeyPushZOnO _ _ h

private theorem rightKeyPushZ (R : List (TokR × Nat))
    (h : ¬HasRightKey R) (hk : ¬RightKeyBase R) : ¬HasRightKey (pushZ1R R) := by
  rcases R with _ | ⟨⟨t,d⟩,R⟩
  · exact h
  cases t with
  | O => exact rightKeyPushZOnO _ _ (rightKeyTail _ _ h)
  | Z => exact (rightKeyNoZ _ _).mpr ((rightKeyNoZ _ _).mp h)
  | W => exact (rightKeyNoZ _ _).mpr ⟨hk,h⟩

private theorem rightKeyNoInBaseShape (R : List (TokR × Nat)) (h : RightKeyBase R) :
    ∃ w T, R=(.W,0)::(.Z,0)::(.W,w)::T := by
  unfold RightKeyBase at h
  split at h
  · exact ⟨_,_,rfl⟩
  · exact h.elim

private theorem aWriteRightKeyStep (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hL : ShortLeftHead ⟨.mAR,L,(.O,d)::R⟩)
    (hN : ¬ALongKeyWriter ⟨.mAR,L,(.O,d)::R⟩)
    (h : ¬HasRightKey ((.O,d)::R)) :
    RightKeyScope ⟨.mFL,L,pushZ1R (tailOR d R)⟩ := by
  have hn := rightKeyTail _ _ h
  cases d with
  | succ d => exact .none _ (rightKeyPushZOnO _ _ hn)
  | zero =>
    by_cases hk : RightKeyBase R
    · obtain ⟨k,T,hT,hk'⟩ := hL
      change L=_ at hT
      subst L
      rcases hk' with rfl | rfl
      · obtain ⟨w,U,rfl⟩ := rightKeyNoInBaseShape _ hk
        exact .fHead _ _ hk hn
      · exact (hN ⟨rfl,⟨T,rfl⟩,R,rfl,hk⟩).elim
    · exact .none _ (rightKeyPushZ _ hn hk)

#print axioms aWriteRightKeyStep
private theorem keyScopeConsumeB (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (h : ¬HasRightKey R) (hs : stepMacro ⟨.mBR,L,(.O,0)::(.Z,0)::R⟩=some s) : RightKeyScope s := by
  simp only [stepMacro,Option.some.injEq] at hs
  subst s
  exact .none _ h

private theorem keyScopeConsumeF (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hb : RightKeyBase R) (h : ¬HasRightKey R)
    (hs : stepMacro ⟨.mFL,(.O,0)::L,(.Z,0)::R⟩ = some s) : RightKeyScope s := by
  obtain ⟨hm,hr⟩ := fRightProj 0 L ((.Z,0)::R) s rfl hs
  rcases s with ⟨m,T,S⟩
  change m=.mBR at hm
  change S=(.O,0)::(.Z,0)::R at hr
  subst m S
  exact .bHead _ _ hb h

private theorem fKeepsAbsentKey (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hS : ShortLeftHead ⟨.mFL,L,R⟩) (hO : startsOR R=false) (hK : ¬HasRightKey R)
    (hs : stepMacro ⟨.mFL,L,R⟩=some s) : RightKeyScope s := by
  obtain ⟨k,T,hT,hk⟩ := hS
  change L=_ at hT
  subst L
  rcases hk with rfl | rfl
  · obtain ⟨_,hr⟩ := fRightProj 0 T R s rfl hs
    apply RightKeyScope.none
    rw [hr]
    exact rightKeyPushO _ _ hK
  · obtain ⟨_,hr⟩ := fRightProj 2 T R s rfl hs
    change s.R=pushOR 1 (push01PairsR 1 R) at hr
    rw [fPairWrite _ hO] at hr
    apply RightKeyScope.none
    rw [hr]
    exact (rightKeyNoO _ _).mpr ((rightKeyNoZ _ _).mpr
      ⟨by simp [RightKeyBase],(rightKeyNoO _ _).mpr hK⟩)

private theorem cWriteRightPreservesNoKey (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hC : ¬ ThreeOrMore L) (hK : ¬HasRightKey R)
    (hs : stepMacro ⟨.mCL,L,R⟩=some s) : RightKeyScope s := by
  macro_cases hs into s
  all_goals first
    | exact .none _ hK
    | exact .none _ (rightKeyPushO 1 _ hK)
    | exact .none _ (rightKeyPushZAfterOne 0 _ hK)
    | exact (hC ⟨_,_,rfl⟩).elim

private theorem aWriteRightPreservesKeyScope (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hS : ShortLeftHead ⟨.mAR,L,R⟩) (hN : ¬ALongKeyWriter ⟨.mAR,L,R⟩)
    (hK : ¬HasRightKey R) (hs : stepMacro ⟨.mAR,L,R⟩=some s) : RightKeyScope s := by
  macro_cases hs into s
  all_goals first
    | exact aWriteRightKeyStep _ _ _ hS hN hK
    | (apply RightKeyScope.none
       dsimp only
       first
         | exact rightKeyTail _ _ hK
         | exact rightKeyPushO 1 _ (rightKeyTailZ _ _ _ hK)
         | exact rightKeyPushO 1 _ (rightKeyTail _ _ hK)
         | simp [HasRightKey])

private theorem bWriteRightPreservesNoKey (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hK : ¬HasRightKey R) (hs : stepMacro ⟨.mBR,L,R⟩=some s) : RightKeyScope s := by
  macro_cases hs into s
  all_goals
    apply RightKeyScope.none
    dsimp only
    first
      | exact rightKeyPushO 1 _ (rightKeyTailZ _ _ _ hK)
      | exact rightKeyPushO 3 _ (rightKeyTailW _ _ hK)
      | exact rightKeyTail _ _ (rightKeyTail _ _ hK)
      | exact rightKeyPushO 1 _ (rightKeyTailZ _ _ _ (rightKeyTail _ _ hK))
      | exact rightKeyPushO 1 _ (rightKeyTail _ _ (rightKeyTail _ _ hK))
      | exact rightKeyPushZAfterOne 0 _ (rightKeyTailW _ _ (rightKeyTail _ _ hK))
      | simp [HasRightKey,RightKeyAtHead]

def ERightKeyConflict (s : Config) : Prop :=
  s.mode=.mEL ∧ (∃ L, s.L=(.O,0)::L) ∧ RightKeyBase s.R

private theorem eWriteRightPreservesNoKey (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hN : ¬ERightKeyConflict ⟨.mEL,L,R⟩)
    (hK : ¬HasRightKey R) (hs : stepMacro ⟨.mEL,L,R⟩=some s) : RightKeyScope s := by
  macro_cases hs into s
  all_goals
    apply RightKeyScope.none
    dsimp only
    first
      | exact hK
      | exact rightKeyPushO 1 _ hK
      | exact rightKeyPushW _ R hK
      | exact rightKeyPushO 1 _ (rightKeyPushZ R hK (fun h => hN ⟨rfl,⟨_,rfl⟩,h⟩))
      | exact rightKeyPushW _ (pushZ1R R) (rightKeyPushZ R hK (fun h => hN ⟨rfl,⟨_,rfl⟩,h⟩))

#print axioms eWriteRightPreservesNoKey
private theorem eRightKeyConflictFromEarlierOddWord (i : Nat) (s : Config) (h : MacroAt i s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (scope : ∀ j<i, ∀ p, MacroAt j p → OddWordScope p) :
    ¬ERightKeyConflict s := by
  rintro ⟨hm,⟨L,hL⟩,hK⟩
  obtain ⟨w,R,hR⟩ := rightKeyNoInBaseShape _ hK
  obtain ⟨j,hj,hE⟩ := eOneWordZeroNeedsReset h canonical guarded hm w _ R hL hR
  have hn := scope j (by omega) _ hE
  change OnlyHeadOddOneWord ((.O,0)::(.W,0)::(.O,0)::L) at hn
  exact hn _ _ rfl (oddWordToRun _ (show WordOneOdd ((.W,0)::(.O,0)::L) from rfl))

private theorem fNoORightForKey (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : accMode .mFL (dfaL L) (dfaR R)=true) : startsOR R=false := by
  rcases R with _ | ⟨⟨t,d⟩,R⟩
  · rfl
  cases t with
  | O => exact (fGuardNoRightO _ _ _ h).elim
  | Z => rfl
  | W => rfl

theorem rightKeyScopeBeforeLongWriter {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hA : MacroPrefixAvoids n ALongKeyWriter) :
    RightKeyScope s := by
  induction h with
  | root => exact .none _ (by simp [macroRoot,HasRightKey])
  | @next k p s hp hs ih =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hok : NoAShortObstructionBefore k := fun j hj u hu => ho j (by omega) u hu
    have old := ih hok (fun j hj u hu => hpair j (by omega) u hu)
      (fun j hj u hu => hwide j (by omega) u hu) (fun j hj u hu => hC j (by omega) u hu)
      (fun j hj u hu => hA j (by omega) u hu)
    cases old with
    | fHead L R hB hK => exact keyScopeConsumeF L R s hB hK hs
    | bHead L R hB hK => exact keyScopeConsumeB L R s hK hs
    | none p hK =>
      have hF (hm : p.mode=.mAR ∨ p.mode=.mFL) :=
        shortAFBeforeObstruction hp canonical guarded hok hm
      have hcl := cNoLongLeftFromRoot p hre canonical guarded
      have hel := eRightKeyConflictFromEarlierOddWord k p hp canonical guarded (fun j hj u hu =>
        oddWordScopeBeforeCWordFrontier hu canonical guarded (fun m hm q hq => ho m (by omega) q hq)
          (fun m hm q hq => hpair m (by omega) q hq) (fun m hm q hq => hwide m (by omega) q hq)
          (fun m hm q hq => hC m (by omega) q hq))
      have hal := hA k (by omega) p hp
      rcases p with ⟨m,L,R⟩
      cases m with
      | mAR => exact aWriteRightPreservesKeyScope L R s (hF (Or.inl rfl)) hal hK hs
      | mBR => exact bWriteRightPreservesNoKey L R s hK hs
      | mCL => exact cWriteRightPreservesNoKey L R s (hcl rfl) hK hs
      | mEL => exact eWriteRightPreservesNoKey L R s hel hK hs
      | mFL => exact fKeepsAbsentKey L R s (hF (Or.inr rfl)) (fNoORightForKey _ _ hg) hK hs

theorem aCannotRightKeyUnderScope (s : Config) (hm : s.mode=.mAR) (h : RightKeyScope s) :
    ¬HasRightKey s.R := by
  cases h with
  | none _ hn => exact hn
  | fHead => cases hm
  | bHead => cases hm

theorem rightClockBAbsentBeforeLongWriter {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hA : MacroPrefixAvoids n ALongKeyWriter) : ¬RightClockBPrecursor s := by
  intro hB
  obtain ⟨i,p,hi,hp,hm,w,R,hR⟩ := rightClockBNeedsOneOfTwoAHeads h canonical guarded ho hB
  have hs := rightKeyScopeBeforeLongWriter hp canonical guarded (fun j hj u hu => ho j (by omega) u hu)
    (fun j hj u hu => hpair j (by omega) u hu) (fun j hj u hu => hwide j (by omega) u hu)
    (fun j hj u hu => hC j (by omega) u hu) (fun j hj u hu => hA j (by omega) u hu)
  have hn := aCannotRightKeyUnderScope p hm hs
  rcases hR with hR | hR
  · rw [hR] at hn
    exact hn (Or.inl trivial)
  · rw [hR] at hn
    exact hn (Or.inr (Or.inl trivial))

#print axioms rightKeyScopeBeforeLongWriter
#print axioms rightClockBAbsentBeforeLongWriter
theorem rightClockBNeedsLongKeyWriter {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hB : RightClockBPrecursor s) :
    ∃ i p, i<n ∧ MacroAt i p ∧ ALongKeyWriter p := by
  apply Classical.byContradiction
  intro hn
  have hA : MacroPrefixAvoids n ALongKeyWriter := fun i hi p hp ha => hn ⟨i,p,hi,hp,ha⟩
  exact rightClockBAbsentBeforeLongWriter h canonical guarded ho hpair hwide hC hA hB

theorem cNoResetClockNeedsLongAOrLargeE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ ALongKeyWriter p) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) := by
  rcases cNoResetClockNeedsRightBOrLargeE h canonical guarded ho hwide hpair hm k t b L R ht hl hr with
    ⟨i,p,hi,hp,hB⟩ | he
  · obtain ⟨j,u,hj,hu,hA⟩ := rightClockBNeedsLongKeyWriter hp canonical guarded 
      (fun z hz q hq => ho z (by omega) q hq) (fun z hz q hq => hpair z (by omega) q hq)
      (fun z hz q hq => hwide z (by omega) q hq) (fun z hz q hq => hC z (by omega) q hq) hB
    exact Or.inl ⟨j,u,by omega,hu,hA⟩
  · exact Or.inr he

#print axioms rightClockBNeedsLongKeyWriter
#print axioms cNoResetClockNeedsLongAOrLargeE
private theorem aLongKeyComesFromCWord (s t : Config) (L : List (TokL × Nat))
    (hc : s.mode = .mCL → ¬ ZeroLeft s.L ∧ ¬ ThreeOrMore s.L)
    (hv : validSideL s.L = true)
    (hs : stepMacro s = some t) (hm : t.mode = .mAR)
    (hl : t.L = (.O,2)::L) :
    s.mode = .mCL ∧ WordLeft s.L ∧ s.R=t.R := by
  rcases s with ⟨m,T,R⟩
  cases m with
  | mAR =>
    obtain ⟨S,he⟩ := aToAOne T R t hm hs
    rw [he] at hl
    simp at hl
  | mBR =>
    obtain ⟨S,he⟩ := bToAOne T R t hm hs
    rw [he] at hl
    simp at hl
  | mCL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact ((hc rfl).1 ⟨_,_,rfl⟩).elim
      | exact ((hc rfl).2 ⟨_,_,rfl⟩).elim
      | exact ⟨rfl,⟨_,_,rfl⟩,rfl⟩
      | (simp at hl)
  | mEL =>
    macro_cases hs into t <;> try contradiction
    all_goals first
      | exact (eTailZCannotThree _ _ _ hv hl).elim
      | exact (eTailZCannotThree _ _ _ (validAfterOZ _ _ _ hv) hl).elim
      | exact (pushOneAfterZNotThree _ _ hl).elim
  | mFL => macro_cases hs into t <;> contradiction

set_option maxHeartbeats 2600000 in
theorem cWordWithWordRightNeedsBareE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mCL) (k b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.W,k)::L) (hr : s.R=(.O,0)::(.W,b)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,k)::L,(.W,b)::R⟩ := by
  cases h with
  | root => cases hm
  | @next i u s hu hs =>
    have hre := macroAtReach hu
    have hc := cNoLongLeftFromRoot u hre canonical guarded
    have hb := bWordLeftFromRoot u hre
    have he := eRightFromRoot u hre guarded
    rcases u with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      exact (oNotWord _ (oPushPositive 0 _) ⟨_,_,hl⟩).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (change pushOL 2 (pushZL (_+1) _) = _ at hl
           obtain ⟨Lt',hLt⟩ := twoAfterZero _ _
           rw [hLt] at hl
           simp at hl)
        | (obtain ⟨k,Rt,hRt⟩ := hb rfl ⟨_,_,hl⟩; cases hRt)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals exact (hc rfl ⟨0,_,rfl⟩).elim
    | mEL =>
      obtain ⟨z,U,hU⟩ := he rfl
      change S=_ at hU
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hl; done)
        | (change (.O,0)::(.Z,0)::(.W,z)::U=_ at hr; cases hr)
        | (dsimp only at hl
           rw [hl] at hu
           change (.O,0)::(.W,z)::U=_ at hr
           rw [(List.cons.inj hr).2] at hu
           exact ⟨i,rfl,hu⟩)
    | mFL => macro_cases hs into s <;> contradiction

def ELongKeyLeftSource (s : Config) : Prop :=
  s.mode=.mEL ∧ (∃ k L, s.L=(.O,0)::(.W,0)::(.Z,0)::(.W,k)::L)

theorem aLongKeyWriterNeedsEReset {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hA : ALongKeyWriter s) :
    ∃ i u, i+3=n ∧ MacroAt i u ∧ ELongKeyLeftSource u := by
  obtain ⟨hm,⟨L,hL⟩,T,hT,hB⟩ := hA
  obtain ⟨w,R,rfl⟩ := rightKeyNoInBaseShape T hB
  cases h with
  | root => cases hm
  | @next j p s hp hs =>
    have hre := macroAtReach hp
    obtain ⟨hc,⟨k,LL,hLL⟩,hRR⟩ := aLongKeyComesFromCWord p s L
      (fun hm => ⟨cNoZeroLeftFromRoot _ hre canonical guarded hm,cNoLongLeftFromRoot _ hre canonical guarded hm⟩)
      (canonical _ hre).1 hs hm hL
    have hRC := hRR.trans hT
    obtain ⟨i,hi,hE⟩ := cWordWithWordRightNeedsBareE hp canonical guarded hc k 0 LL _ hLL hRC
    obtain ⟨m,hmi,hpre⟩ := eOneWordZeroNeedsReset hE canonical guarded rfl w _ R rfl rfl
    exact ⟨m,_,by omega,hpre,rfl,k,LL,rfl⟩

#print axioms aLongKeyWriterNeedsEReset
theorem cNoResetClockNeedsLeftResetOrLargeE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ ELongKeyLeftSource p) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) := by
  rcases cNoResetClockNeedsLongAOrLargeE h canonical guarded ho hpair hwide hC hm k t b L R ht hl hr with
    ⟨i,p,hi,hp,hA⟩ | he
  · obtain ⟨j,u,hj,hu,hE⟩ := aLongKeyWriterNeedsEReset hp canonical guarded hA
    exact Or.inl ⟨j,u,by omega,hu,hE⟩
  · exact Or.inr he

#print axioms cNoResetClockNeedsLeftResetOrLargeE
def LeftKeyBase : List (TokL × Nat) → Prop
  | (.W,0)::(.Z,0)::(.W,_)::_ => True
  | _ => False

def BLeftKeyPair (R : List (TokR × Nat)) : Prop :=
  ∃ T, R=(.O,0)::(.Z,0)::(.O,0)::T

def FLeftKeyPair (R : List (TokR × Nat)) : Prop :=
  ∃ T, R=(.Z,0)::(.O,0)::T

private theorem leftKeyBaseShape (L : List (TokL × Nat)) (h : LeftKeyBase L) :
    ∃ k T, L=(.W,0)::(.Z,0)::(.W,k)::T := by
  unfold LeftKeyBase at h
  split at h
  · exact ⟨_,_,rfl⟩
  · exact h.elim

def OddLeftKeyHead : List (TokL × Nat) → Prop
  | (.O,k)::T => k%2=0 ∧ LeftKeyBase T
  | _ => False

def HasOddLeftKey : List (TokL × Nat) → Prop
  | [] => False
  | a::T => OddLeftKeyHead (a::T) ∨ HasOddLeftKey T

def FLeftKeyAccepted (R : List (TokR × Nat)) : Prop := FLeftKeyPair R ∨ WTop R

def BLeftKeyAccepted (R : List (TokR × Nat)) : Prop :=
  BLeftKeyPair R ∨ ∃ d T, R=(.O,0)::(.W,d)::T

def FUnpairedOddKeyWriter (s : Config) : Prop :=
  s.mode=.mFL ∧ (∃ L, s.L=(.O,0)::L) ∧ ¬FLeftKeyAccepted s.R ∧ ¬HasOddLeftKey s.L ∧
    ∃ t, stepMacro s=some t ∧ HasOddLeftKey t.L

inductive OddLeftKeyScope : Config → Prop
  | none (s : Config) : ¬HasOddLeftKey s.L → OddLeftKeyScope s
  | aHead (j : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat)) :
      j%2=0 → LeftKeyBase T → ¬HasOddLeftKey T →
      OddLeftKeyScope ⟨.mAR,(.O,j)::T,R⟩
  | fHead (j : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat)) :
      j%2=0 → LeftKeyBase T → ¬HasOddLeftKey T →
      OddLeftKeyScope ⟨.mFL,(.O,j)::T,R⟩
  | bHead (j : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat)) :
      j%2=0 → LeftKeyBase T → ¬HasOddLeftKey T →
      OddLeftKeyScope ⟨.mBR,(.O,j)::T,(.O,0)::(.Z,0)::(.O,0)::R⟩
  | bWordHead (j : Nat) (T : List (TokL × Nat)) (d : Nat) (R : List (TokR × Nat)) :
      j%2=0 → LeftKeyBase T → ¬HasOddLeftKey T →
      OddLeftKeyScope ⟨.mBR,(.O,j)::T,(.O,0)::(.W,d)::R⟩
  | aBuried (x : TokL × Nat) (j : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat)) :
      (x=(.W,0) ∨ x=(.Z,0)) → j%2=0 → LeftKeyBase T → ¬HasOddLeftKey T →
      OddLeftKeyScope ⟨.mAR,(.O,0)::x::(.O,j)::T,(.O,0)::R⟩
  | fBuried (x : TokL × Nat) (j : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat)) :
      (x=(.W,0) ∨ x=(.Z,0)) → j%2=0 → LeftKeyBase T → ¬HasOddLeftKey T →
      OddLeftKeyScope ⟨.mFL,(.O,0)::x::(.O,j)::T,R⟩

private theorem leftOddTail (a : TokL × Nat) (T : List (TokL × Nat))
    (h : ¬HasOddLeftKey (a::T)) : ¬HasOddLeftKey T := fun ht => h (Or.inr ht)

private theorem leftOddNoW (j : Nat) (T : List (TokL × Nat)) :
    ¬HasOddLeftKey ((.W,j)::T) ↔ ¬HasOddLeftKey T := by simp [HasOddLeftKey,OddLeftKeyHead]

private theorem leftOddNoZ (j : Nat) (T : List (TokL × Nat)) :
    ¬HasOddLeftKey ((.Z,j)::T) ↔ ¬HasOddLeftKey T := by simp [HasOddLeftKey,OddLeftKeyHead]

private theorem leftOddNoEven (j : Nat) (T : List (TokL × Nat)) (hj : j%2=1)
    (h : ¬HasOddLeftKey T) : ¬HasOddLeftKey ((.O,j)::T) := by
  simpa [HasOddLeftKey,OddLeftKeyHead,hj] using h

private theorem leftOddNoOnO (j : Nat) (T : List (TokL × Nat)) (h : ¬HasOddLeftKey T)
    (hb : ¬LeftKeyBase T) : ¬HasOddLeftKey ((.O,j)::T) := by
  intro hk
  exact hk.elim (fun h => hb h.2) h

private theorem leftOddNil : ¬HasOddLeftKey [] := by simp [HasOddLeftKey]
private theorem leftOddSingle : ¬HasOddLeftKey [(.O,0)] :=
  leftOddNoOnO 0 [] leftOddNil (by simp [LeftKeyBase])

private theorem leftOddPushW (j : Nat) (T : List (TokL × Nat)) (h : ¬HasOddLeftKey T) :
    ¬HasOddLeftKey (pushWL j T) := by
  cases j with
  | zero => exact h
  | succ j =>
    rcases T with _ | ⟨⟨t,d⟩,T⟩
    · exact (leftOddNoW _ _).mpr h
    cases t with
    | W => exact (leftOddNoW _ _).mpr (leftOddTail _ _ h)
    | Z => exact (leftOddNoW _ _).mpr h
    | O => exact (leftOddNoW _ _).mpr h

private theorem leftOddTailW (e : Nat) (T : List (TokL × Nat)) (h : ¬HasOddLeftKey T) :
    ¬HasOddLeftKey (tailWL e T) := by
  cases e with
  | zero => exact h
  | succ j => exact (leftOddNoW _ _).mpr h

private theorem leftOddTailZ (e : Nat) (T : List (TokL × Nat)) (h : ¬HasOddLeftKey T) :
    ¬HasOddLeftKey (tailZL e T) := by
  cases e with
  | zero => exact h
  | succ j => exact (leftOddNoZ _ _).mpr h

private theorem leftOddPushZeroOne (L : List (TokL × Nat)) (h : ¬HasOddLeftKey L) :
    ¬HasOddLeftKey (pushZ1L L) := by
  rcases L with _ | ⟨⟨t,d⟩,L⟩
  · exact h
  cases t with
  | Z => exact (leftOddNoZ _ _).mpr (leftOddTail _ _ h)
  | W => exact (leftOddNoZ _ _).mpr h
  | O =>
    rcases d with _ | _ | d
    · exact (leftOddNoZ _ _).mpr h
    · exact leftOddPushW 1 _ (leftOddTail _ _ h)
    · apply (leftOddNoW _ _).mpr
      intro hk
      apply h
      rcases hk with ho | ht
      · exact Or.inl ⟨by have := ho.1; omega,ho.2⟩
      · exact Or.inr ht

private theorem leftOddPushZero (j : Nat) (L : List (TokL × Nat)) (h : ¬HasOddLeftKey L) :
    ¬HasOddLeftKey (pushZL j L) := by
  rcases j with _ | _ | j
  · exact h
  · exact leftOddPushZeroOne L h
  · have h' := leftOddPushZeroOne L h
    rcases h0 : pushZ1L L with _ | ⟨⟨t,d⟩,U⟩
    · simpa only [pushZL,h0] using h'
    cases t with
    | O => simpa only [pushZL,h0] using (leftOddNoZ j _).mpr h'
    | W => simpa only [pushZL,h0] using (leftOddNoZ j _).mpr h'
    | Z =>
      rw [h0] at h'
      simpa only [pushZL,h0] using (leftOddNoZ (d+j+1) _).mpr (leftOddTail _ _ h')

private theorem leftOddTrimE (d : Nat) (L : List (TokL × Nat))
    (h : ¬HasOddLeftKey ((.O,d+1)::L)) : ¬HasOddLeftKey (tailOL d L) := by
  cases d with
  | zero => exact leftOddTail _ _ h
  | succ d =>
    intro hk
    apply h
    rcases hk with ho | ht
    · exact Or.inl ⟨by have := ho.1; omega,ho.2⟩
    · exact Or.inr ht

private theorem leftOddPushTwo (L : List (TokL × Nat)) (h : ¬HasOddLeftKey L) :
    ¬HasOddLeftKey (pushOL 2 L) := by
  rcases L with _ | ⟨⟨t,d⟩,L⟩
  · exact leftOddNoEven 1 _ (by decide) h
  cases t with
  | W => exact leftOddNoEven 1 _ (by decide) h
  | Z => exact leftOddNoEven 1 _ (by decide) h
  | O =>
    intro hk
    apply h
    rcases hk with ho | ht
    · exact Or.inl ⟨by
        have hpar : (d+2)%2=0 := ho.1
        change d%2=0
        omega,ho.2⟩
    · exact Or.inr ht

private theorem leftOddPushClass (j : Nat) (L : List (TokL × Nat)) (h : ¬HasOddLeftKey L) :
    (¬HasOddLeftKey (pushOL (j+1) L)) ∨
    (∃ k T, pushOL (j+1) L=(.O,k)::T ∧ k%2=0 ∧ LeftKeyBase T ∧ ¬HasOddLeftKey T) := by
  obtain ⟨k,T,hT⟩ := oPushPositive j L
  have ht : ¬HasOddLeftKey T := by
    rcases L with _ | ⟨⟨t,d⟩,L⟩
    · cases hT; exact h
    cases t with
    | O =>
      change (.O,d+j+1)::L=_ at hT
      cases hT
      exact leftOddTail _ _ h
    | Z => cases hT; exact h
    | W => cases hT; exact h
  rw [hT]
  by_cases hk : k%2=0
  · by_cases hb : LeftKeyBase T
    · exact Or.inr ⟨k,T,rfl,hk,hb,ht⟩
    · exact Or.inl (leftOddNoOnO _ _ ht hb)
  · exact Or.inl (leftOddNoEven _ _ (by omega) ht)

private theorem aOddScopeAfterPush (j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : ¬HasOddLeftKey L) : OddLeftKeyScope ⟨.mAR,pushOL (j+1) L,R⟩ := by
  rcases leftOddPushClass j L h with hn | ⟨k,T,hT,hk,hb,ht⟩
  · exact .none _ hn
  · rw [hT]; exact .aHead _ _ _ hk hb ht

private theorem fOddScopeAfterPush (j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : ¬HasOddLeftKey L) : OddLeftKeyScope ⟨.mFL,pushOL (j+1) L,R⟩ := by
  rcases leftOddPushClass j L h with hn | ⟨k,T,hT,hk,hb,ht⟩
  · exact .none _ hn
  · rw [hT]; exact .fHead _ _ _ hk hb ht

private theorem bOddScopeAfterPush (j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : ¬HasOddLeftKey L) (hp : BLeftKeyAccepted R) : OddLeftKeyScope ⟨.mBR,pushOL (j+1) L,R⟩ := by
  rcases leftOddPushClass j L h with hn | ⟨k,T,hT,hk,hb,ht⟩
  · exact .none _ hn
  · rw [hT]
    rcases hp with ⟨U,rfl⟩ | ⟨d,U,rfl⟩
    · exact .bHead _ _ _ hk hb ht
    · exact .bWordHead _ _ _ _ hk hb ht

private theorem fAcceptedRightFeedsB (R : List (TokR × Nat)) (h : FLeftKeyAccepted R) :
    BLeftKeyAccepted (pushOR 1 R) := by
  rcases h with ⟨T,rfl⟩ | ⟨d,T,rfl⟩
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨d,T,rfl⟩

#print axioms leftOddPushZero
private theorem oddAddOneToOdd (j : Nat) (T : List (TokL × Nat)) (hj : j%2=0)
    (hT : ¬HasOddLeftKey T) : ¬HasOddLeftKey (pushOL 1 ((.O,j)::T)) :=
  leftOddNoEven (j+1) _ (by omega) hT

private theorem aOddNoKeyStep (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hS : ShortLeftHead ⟨.mAR,L,R⟩) (hK : ¬HasOddLeftKey L)
    (hs : stepMacro ⟨.mAR,L,R⟩=some s) : OddLeftKeyScope s := by
  obtain ⟨k,T,hT,hk⟩ := hS
  change L=_ at hT
  subst L
  have hn := leftOddTail _ _ hK
  have hO := oddAddOneToOdd k T (by rcases hk with rfl | rfl <;> decide) hn
  have hZ := leftOddPushZeroOne _ hO
  macro_cases hs into s
  all_goals first
    | exact .none _ hO
    | exact .none _ hK
    | exact .none _ (leftOddPushW _ _ hZ)
    | exact aOddScopeAfterPush 0 _ _ (leftOddPushW _ _ hZ)

private theorem bOddNoKeyStep (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hK : ¬HasOddLeftKey L)
    (hs : stepMacro ⟨.mBR,L,R⟩=some s) : OddLeftKeyScope s := by
  macro_cases hs into s
  all_goals first
    | exact .none _ hK
    | exact aOddScopeAfterPush 0 _ _ (leftOddPushZero _ _ hK)
    | exact fOddScopeAfterPush 0 _ _ (leftOddPushZero _ _ hK)
    | exact .none _ (leftOddPushTwo _ (leftOddPushZero _ _ hK))
    | exact .none _ ((leftOddNoW _ _).mpr leftOddNil)
    | exact .none _ (leftOddNoOnO 0 _ ((leftOddNoW _ _).mpr leftOddNil) (by simp [LeftKeyBase]))

private theorem cOddNoKeyStep (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hC : ¬ThreeOrMore L) (hK : ¬HasOddLeftKey L)
    (hs : stepMacro ⟨.mCL,L,R⟩=some s) : OddLeftKeyScope s := by
  macro_cases hs into s
  all_goals first
    | exact .none _ leftOddSingle
    | exact .none _ leftOddNil
    | exact .none _ (leftOddTail _ _ hK)
    | exact .none _ (leftOddTail _ _ (leftOddTail _ _ hK))
    | exact aOddScopeAfterPush 0 _ _ (leftOddTailZ _ _ (leftOddTail _ _ hK))
    | exact aOddScopeAfterPush 0 _ _ (leftOddTailZ _ _ (leftOddTail _ _ (leftOddTail _ _ hK)))
    | exact aOddScopeAfterPush 2 _ _ (leftOddTailW _ _ (leftOddTail _ _ hK))
    | exact (hC ⟨_,_,rfl⟩).elim

private theorem eOddNoKeyStep (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hK : ¬HasOddLeftKey L)
    (hs : stepMacro ⟨.mEL,L,R⟩=some s) : OddLeftKeyScope s := by
  macro_cases hs into s
  all_goals first
    | exact .none _ leftOddNil
    | exact .none _ (leftOddTail _ _ (leftOddTail _ _ hK))
    | exact .none _ (leftOddTail _ _ hK)
    | exact aOddScopeAfterPush 0 _ _ (leftOddTailZ _ _ (leftOddTail _ _ hK))
    | exact aOddScopeAfterPush 0 _ _ (leftOddTailZ _ _ (leftOddTail _ _ (leftOddTail _ _ hK)))
    | exact aOddScopeAfterPush 0 _ _ (leftOddPushZeroOne _ (leftOddTrimE _ _ hK))

private theorem fOddNoKeyStep (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hS : ShortLeftHead ⟨.mFL,L,R⟩) (hR : startsOR R=false)
    (hN : ¬FUnpairedOddKeyWriter ⟨.mFL,L,R⟩) (hK : ¬HasOddLeftKey L)
    (hs : stepMacro ⟨.mFL,L,R⟩=some s) : OddLeftKeyScope s := by
  obtain ⟨k,T,hT,hk⟩ := hS
  change L=_ at hT
  subst L
  have hn := leftOddTail _ _ hK
  rcases hk with rfl | rfl
  · by_cases hp : FLeftKeyAccepted R
    · have hB := fAcceptedRightFeedsB R hp
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact .none _ leftOddSingle
        | exact bOddScopeAfterPush 0 _ _ (leftOddTailZ _ _ (leftOddTail _ _ hn)) hB
        | exact bOddScopeAfterPush 2 _ _ (leftOddTailW _ _ (leftOddTail _ _ hn)) hB
    · exact .none _ (fun h => hN ⟨rfl,⟨T,rfl⟩,hp,hK,s,hs,h⟩)
  · have hp : BLeftKeyAccepted (pushOR 1 (push01PairsR 1 R)) := by
      rw [fPairWrite _ hR]
      exact Or.inl ⟨_,rfl⟩
    macro_cases hs into s <;> try contradiction
    all_goals first
      | exact .none _ leftOddSingle
      | exact bOddScopeAfterPush 0 _ _ (leftOddTailZ _ _ (leftOddTail _ _ hn)) hp
      | exact bOddScopeAfterPush 2 _ _ (leftOddTailW _ _ (leftOddTail _ _ hn)) hp

private theorem leftOddNoAfterOAndPositiveW (e c : Nat) (T : List (TokL × Nat))
    (h : ¬HasOddLeftKey T) :
    ¬HasOddLeftKey (pushOL 1 (pushWL (e+1) ((.W,c)::T))) :=
  leftOddNoOnO 0 _ ((leftOddNoW _ _).mpr h) (by simp [pushWL,LeftKeyBase])

private theorem oddAHeadStep (j : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hS : ShortLeftHead ⟨.mAR,(.O,j)::T,R⟩)
    (hj : j%2=0) (hb : LeftKeyBase T) (hn : ¬HasOddLeftKey T)
    (hs : stepMacro ⟨.mAR,(.O,j)::T,R⟩=some s) : OddLeftKeyScope s := by
  have hO := oddAddOneToOdd j T hj hn
  have hZ := leftOddPushZeroOne _ hO
  have hw : ∃ c U, pushZ1L (pushOL 1 ((.O,j)::T))=(.W,c)::U := by
    obtain ⟨k,U,hU,hk⟩ := hS
    have hh := (Prod.mk.inj (List.cons.inj hU).1).2
    subst k
    rcases hk with rfl | rfl
    · exact wLeftPositive 0 T
    · exact ⟨0,_,rfl⟩
  macro_cases hs into s
  all_goals first
    | exact .none _ hO
    | exact .fHead _ _ _ hj hb hn
    | exact .none _ (leftOddPushW _ _ hZ)
    | (obtain ⟨c,U,hu⟩ := hw
       rw [hu] at hZ
       apply OddLeftKeyScope.none
       dsimp only
       rw [hu]
       exact leftOddNoAfterOAndPositiveW _ _ _ (leftOddTail _ _ hZ))

private theorem oddFHeadStep (j : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hS : ShortLeftHead ⟨.mFL,(.O,j)::T,R⟩)
    (hb : LeftKeyBase T) (hn : ¬HasOddLeftKey T)
    (hs : stepMacro ⟨.mFL,(.O,j)::T,R⟩=some s) : OddLeftKeyScope s := by
  obtain ⟨k,U,hU,hk⟩ := hS
  have hh := (Prod.mk.inj (List.cons.inj hU).1).2
  subst k
  obtain ⟨w,L,rfl⟩ := leftKeyBaseShape T hb
  rcases hk with rfl | rfl <;> simp [stepMacro] at hs <;> subst s
  all_goals exact .none _ (leftOddNoOnO _ _ (leftOddTail _ _ hn) (by simp [LeftKeyBase,tailWL]))

private theorem oddBHeadStep (j : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hj : j%2=0) (hb : LeftKeyBase T) (hn : ¬HasOddLeftKey T)
    (hs : stepMacro ⟨.mBR,(.O,j)::T,(.O,0)::(.Z,0)::(.O,0)::R⟩=some s) : OddLeftKeyScope s := by
  rcases j with _ | _ | j
  · simp [stepMacro] at hs
    subst s
    exact .aBuried _ _ _ _ (Or.inr rfl) rfl hb hn
  · omega
  · simp [stepMacro] at hs
    subst s
    exact .aBuried _ _ _ _ (Or.inl rfl) (by omega) hb hn

private theorem oddBWordHeadStep (j : Nat) (T : List (TokL × Nat)) (d : Nat)
    (R : List (TokR × Nat)) (s : Config)
    (hj : j%2=0) (hb : LeftKeyBase T) (hn : ¬HasOddLeftKey T)
    (hs : stepMacro ⟨.mBR,(.O,j)::T,(.O,0)::(.W,d)::R⟩=some s) : OddLeftKeyScope s := by
  rcases j with _ | _ | j
  · simp [stepMacro] at hs
    subst s
    exact .fBuried _ _ _ _ (Or.inr rfl) rfl hb hn
  · omega
  · simp [stepMacro] at hs
    subst s
    exact .fBuried _ _ _ _ (Or.inl rfl) (by omega) hb hn

private theorem oddABuriedStep (x : TokL × Nat) (j : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hx : x=(.W,0) ∨ x=(.Z,0)) (hj : j%2=0) (hb : LeftKeyBase T) (hn : ¬HasOddLeftKey T)
    (hs : stepMacro ⟨.mAR,(.O,0)::x::(.O,j)::T,(.O,0)::R⟩=some s) : OddLeftKeyScope s := by
  simp [stepMacro] at hs
  subst s
  exact .fBuried _ _ _ _ hx hj hb hn

private theorem oddFBuriedStep (x : TokL × Nat) (j : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hx : x=(.W,0) ∨ x=(.Z,0)) (hj : j%2=0) (hn : ¬HasOddLeftKey T)
    (hs : stepMacro ⟨.mFL,(.O,0)::x::(.O,j)::T,R⟩=some s) : OddLeftKeyScope s := by
  rcases hx with rfl | rfl <;> simp [stepMacro] at hs <;> subst s
  · exact .none _ (show ¬HasOddLeftKey ((.O,j+3)::T) from leftOddNoEven _ _ (by omega) hn)
  · exact .none _ (show ¬HasOddLeftKey ((.O,j+1)::T) from leftOddNoEven _ _ (by omega) hn)

#print axioms fOddNoKeyStep
#print axioms oddAHeadStep
theorem oddLeftKeyScopeBeforeUnpairedWriter {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hw : MacroPrefixAvoids n FUnpairedOddKeyWriter) : OddLeftKeyScope s := by
  induction h with
  | root => exact .none _ leftOddSingle
  | @next k p s hp hs ih =>
    have hpre : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have old := ih hpre (fun i hi u hu => hw i (by omega) u hu)
    have hre := macroAtReach hp
    have hN := hw k (by omega) p hp
    have hshort (hm : p.mode=.mAR ∨ p.mode=.mFL) :=
      shortAFBeforeObstruction hp canonical guarded hpre hm
    have hC := cNoLongLeftFromRoot p hre canonical guarded
    have hg := guarded _ hre
    cases old with
    | aHead j T R hj hb hn => exact oddAHeadStep j T R s (hshort (Or.inl rfl)) hj hb hn hs
    | fHead j T R _ hb hn => exact oddFHeadStep j T R s (hshort (Or.inr rfl)) hb hn hs
    | bHead j T R hj hb hn => exact oddBHeadStep j T R s hj hb hn hs
    | bWordHead j T d R hj hb hn => exact oddBWordHeadStep j T d R s hj hb hn hs
    | aBuried x j T R hx hj hb hn => exact oddABuriedStep x j T R s hx hj hb hn hs
    | fBuried x j T R hx hj _ hn => exact oddFBuriedStep x j T R s hx hj hn hs
    | none p hK =>
      rcases p with ⟨m,L,R⟩
      cases m with
      | mAR => exact aOddNoKeyStep L R s (hshort (Or.inl rfl)) hK hs
      | mBR => exact bOddNoKeyStep L R s hK hs
      | mCL => exact cOddNoKeyStep L R s (hC rfl) hK hs
      | mEL => exact eOddNoKeyStep L R s hK hs
      | mFL => exact fOddNoKeyStep L R s (hshort (Or.inr rfl)) (fNoORightForKey _ _ hg) hN hK hs

private theorem oddLeftKeyNeverAtEInScope (s : Config) (hm : s.mode=.mEL) (h : OddLeftKeyScope s) :
    ¬HasOddLeftKey s.L := by
  cases h with
  | none _ hn => exact hn
  | aHead => cases hm
  | fHead => cases hm
  | bHead => cases hm
  | bWordHead => cases hm
  | aBuried => cases hm
  | fBuried => cases hm

theorem eLeftResetNeedsEarlierUnpairedF {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (he : ELongKeyLeftSource s) :
    ∃ i p, i<n ∧ MacroAt i p ∧ FUnpairedOddKeyWriter p := by
  apply Classical.byContradiction
  intro hn
  have hw : MacroPrefixAvoids n FUnpairedOddKeyWriter := fun i hi p hp hp' => hn ⟨i,p,hi,hp,hp'⟩
  have hs := oddLeftKeyScopeBeforeUnpairedWriter h canonical guarded ho hw
  obtain ⟨hm,k,L,hL⟩ := he
  have hK := oddLeftKeyNeverAtEInScope s hm hs
  rw [hL] at hK
  exact hK (Or.inl ⟨rfl,trivial⟩)

#print axioms oddLeftKeyScopeBeforeUnpairedWriter
#print axioms eLeftResetNeedsEarlierUnpairedF
inductive FUnpairedOddLeftShape : List (TokL × Nat) → Prop
  | zeroThen (T : List (TokL × Nat)) : LeftKeyBase T →
      FUnpairedOddLeftShape ((.O,0)::(.Z,0)::T)
  | twoWords (w : Nat) (T : List (TokL × Nat)) :
      FUnpairedOddLeftShape ((.O,0)::(.W,1)::(.Z,0)::(.W,w)::T)
  | wordEven (j : Nat) (T : List (TokL × Nat)) : j%2=1 → LeftKeyBase T →
      FUnpairedOddLeftShape ((.O,0)::(.W,0)::(.O,j)::T)

private theorem fZTrimCreatesOddHead (e : Nat) (T : List (TokL × Nat))
    (hv : validSideL ((.Z,e)::T)=true) (hn : ¬HasOddLeftKey T)
    (h : HasOddLeftKey (pushOL 1 (tailZL e T))) :
    e=0 ∧ LeftKeyBase T := by
  cases e with
  | succ e =>
    exact (leftOddNoOnO 0 _ ((leftOddNoZ _ _).mpr hn) (by simp [tailZL,LeftKeyBase]) h).elim
  | zero =>
    change HasOddLeftKey (pushOL 1 T) at h
    rcases T with _ | ⟨⟨t,d⟩,T⟩
    · exact (leftOddSingle h).elim
    cases t with
    | O =>
      cases d with
      | zero => exact (leftOddNoEven 1 _ (by decide) (leftOddTail _ _ hn) h).elim
      | succ d => simp [validSideL] at hv
    | Z => exact (adjacentL 0 d T hv).elim
    | W =>
      rcases h with hk | ht
      · exact ⟨rfl,hk.2⟩
      · exact (hn ht).elim

private theorem fWTrimCreatesOddHead (e : Nat) (T : List (TokL × Nat))
    (hv : validSideL ((.W,e)::T)=true) (hn : ¬HasOddLeftKey T)
    (h : HasOddLeftKey (pushOL 3 (tailWL e T))) :
    FUnpairedOddLeftShape ((.O,0)::(.W,e)::T) := by
  cases e with
  | zero =>
    change HasOddLeftKey (pushOL 3 T) at h
    rcases T with _ | ⟨⟨t,d⟩,T⟩
    · exact (leftOddNoOnO 2 _ leftOddNil (by simp [LeftKeyBase]) h).elim
    cases t with
    | W => exact (adjacentWordL _ _ _ hv).elim
    | Z =>
      exact (leftOddNoOnO 2 _ hn (by simp [LeftKeyBase]) h).elim
    | O =>
      rcases h with hk | ht
      · have ho : (d+3)%2=0 := hk.1
        exact .wordEven d T (by omega) hk.2
      · exact (leftOddTail _ _ hn ht).elim
  | succ e =>
    change HasOddLeftKey ((.O,2)::(.W,e)::T) at h
    rcases h with hk | ht
    · obtain ⟨w,L,hb⟩ := leftKeyBaseShape ((.W,e)::T) hk.2
      cases hb
      exact .twoWords _ _
    · exact ((leftOddNoW _ _).mpr hn ht).elim

theorem unpairedOddWriterHasThreeShapes {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (hw : FUnpairedOddKeyWriter s) : FUnpairedOddLeftShape s.L := by
  obtain ⟨hm,⟨T,hT⟩,_,hn,u,hs,hh⟩ := hw
  have hv := (canonical _ (macroAtReach h)).1
  rcases s with ⟨m,L,R⟩
  change m=.mFL at hm
  change L=_ at hT
  subst m L
  macro_cases hs into u <;> try contradiction
  all_goals first
    | exact (leftOddSingle hh).elim
    | (obtain ⟨rfl,hb⟩ := fZTrimCreatesOddHead _ _ (by simpa [validSideL] using hv)
          (leftOddTail _ _ (leftOddTail _ _ hn)) hh
       exact .zeroThen _ hb)
    | exact fWTrimCreatesOddHead _ _ (by simpa [validSideL] using hv)
        (leftOddTail _ _ (leftOddTail _ _ hn)) hh

#print axioms unpairedOddWriterHasThreeShapes
theorem cNoResetClockNeedsUnpairedFOrLargeE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ FUnpairedOddKeyWriter p ∧ FUnpairedOddLeftShape p.L) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) := by
  rcases cNoResetClockNeedsLeftResetOrLargeE h canonical guarded ho hpair hwide hC hm k t b L R ht hl hr with
    ⟨i,p,hi,hp,hA⟩ | he
  · obtain ⟨j,u,hj,hu,hF⟩ := eLeftResetNeedsEarlierUnpairedF hp canonical guarded (fun m hi u hu => ho m (by omega) u hu) hA
    exact Or.inl ⟨j,u,by omega,hu,hF,unpairedOddWriterHasThreeShapes hu canonical hF⟩
  · exact Or.inr he

#print axioms cNoResetClockNeedsUnpairedFOrLargeE
def AOneBeforeOddKeyWriter (s : Config) : Prop :=
  s.mode=.mAR ∧ FUnpairedOddLeftShape s.L ∧ ∃ R, s.R=(.O,0)::R

private theorem pushWR1Positive (R : List (TokR × Nat)) : WTop (pushWR 1 R) := by
  rcases R with _ | ⟨⟨t,d⟩,R⟩
  · exact ⟨0,[],rfl⟩
  cases t <;> exact ⟨_,_,rfl⟩

private theorem fAcceptedFromBRightWrite (R : List (TokR × Nat)) :
    FLeftKeyAccepted (pushZ1R (pushOR 1 R)) := by
  rcases R with _ | ⟨⟨t,d⟩,R⟩
  · exact Or.inl ⟨_,rfl⟩
  cases t with
  | Z => exact Or.inl ⟨_,rfl⟩
  | W => exact Or.inl ⟨_,rfl⟩
  | O =>
    cases d with
    | zero => exact Or.inr (pushWR1Positive R)
    | succ d => exact Or.inr ⟨_,_,rfl⟩

private theorem fAcceptedFromALongRight (j : Nat) (R : List (TokR × Nat)) :
    FLeftKeyAccepted (pushZ1R (tailOR (j+1) R)) := by
  rcases j with _ | _ | j
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr (pushWR1Positive R)
  · exact Or.inr ⟨_,_,rfl⟩

theorem unpairedOddWriterNeedsAOne {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hw : FUnpairedOddKeyWriter s) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ AOneBeforeOddKeyWriter p := by
  have hshape := unpairedOddWriterHasThreeShapes h canonical hw
  obtain ⟨hm,_,hn,_,_,_,_⟩ := hw
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    rcases p with ⟨m,L,R⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      have aux (c : Nat) (T : List (TokR × Nat)) :
          ¬FLeftKeyAccepted (pushZ1R (tailOR c T)) → c=0 := by
        cases c with
        | zero => intro; rfl
        | succ c => intro h'; exact (h' (fAcceptedFromALongRight c T)).elim
      have hd := aux _ _ hn
      rw [hd] at hp
      exact ⟨i,_,rfl,hp,rfl,hshape,_,rfl⟩
    | mBR =>
      macro_cases hs into s <;> try contradiction
      exact (hn (fAcceptedFromBRightWrite _)).elim
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨k,T,hT,hk⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
      change L=_ at hT
      subst L
      rcases hk with rfl | rfl <;> macro_cases hs into s <;> contradiction

theorem cNoResetClockNeedsAOneOrLargeE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ AOneBeforeOddKeyWriter p) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) := by
  rcases cNoResetClockNeedsUnpairedFOrLargeE h canonical guarded ho hpair hwide hC hm k t b L R ht hl hr with
    ⟨i,p,hi,hp,hF,_⟩ | he
  · obtain ⟨j,u,hj,hu,hA⟩ := unpairedOddWriterNeedsAOne hp canonical guarded (fun m hi u hu => ho m (by omega) u hu) hF
    exact Or.inl ⟨j,u,by omega,hu,hA⟩
  · exact Or.inr he

#print axioms unpairedOddWriterNeedsAOne
#print axioms cNoResetClockNeedsAOneOrLargeE
private theorem aWordOverRightPairImpossible (v : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : RightLanguage ⟨.mAR,L,(.W,v)::(.Z,0)::(.O,0)::R⟩) : False := by
  cases h with
  | pure _ hp => simp [pureR] at hp

private theorem bOAndWordOverRightPairImpossible (c v : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : RightLanguage ⟨.mBR,L,(.O,c)::(.W,v)::(.Z,0)::(.O,0)::R⟩) : False := by
  cases h with
  | pure _ hp => simp [pureR] at hp

set_option maxHeartbeats 2600000 in
theorem bWordLeftCannotRightPairOnShort {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (hl : WordLeft s.L) (hr : BLeftKeyPair s.R) : False := by
  obtain ⟨Q,hQ⟩ := hr
  cases h with
  | root => simp [macroRoot] at hQ
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hRL := rightLanguageBeforeObstruction hp canonical guarded hpre
    rcases p with ⟨m,L,R⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (oNotWord _ (oPushPositive 0 _) hl).elim
        | (have hRt := pushRightOneInv _ _ hQ
           rw [hRt] at hRL
           exact aWordOverRightPairImpossible _ _ _ hRL)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (oNotWord _ (oPushPositive 1 _) hl).elim
        | (have hRt := pushRightOneInv _ _ hQ
           rw [hRt] at hRL
           exact bOAndWordOverRightPairImpossible _ _ _ _ hRL)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      have hR := pushRightOneInv _ _ hQ
      obtain ⟨c,T,hT⟩ := cGuardRightO _ _ hg
      change R=_ at hT
      rw [hR] at hT
      cases hT
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨k,T,hT,hk⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
      change L=_ at hT
      subst L
      rcases hk with rfl | rfl <;> macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [WordLeft] at hl;done)
        | exact (oNotWord _ (oPushPositive 0 _) hl).elim
        | exact (oNotWord _ (oPushPositive 2 _) hl).elim

private theorem leftTailZToOneBeforeWord (e c w : Nat) (T U : List (TokL × Nat))
    (hv : validSideL ((.Z,c)::T)=true)
    (h : tailZL e T=(.Z,0)::(.W,w)::U) : e=1 ∧ T=(.W,w)::U := by
  rcases e with _ | _ | e
  · change T=_ at h
    subst T
    exact (adjacentL c 0 ((.W,w)::U) hv).elim
  · exact ⟨rfl,(List.cons.inj h).2⟩
  · cases h

def ELongZeroBeforeRawKey (s : Config) : Prop :=
  s.mode=.mEL ∧ ((∃ T, s.L=(.Z,2)::T ∧ LeftKeyBase T) ∨
    (∃ T, s.L=(.O,0)::(.Z,2)::T ∧ LeftKeyBase T))

set_option maxHeartbeats 2600000 in
theorem aOneZeroRawKeyNeedsEarlierE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mAR) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.Z,0)::L) (hb : LeftKeyBase L) (hr : s.R=(.O,0)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ ELongZeroBeforeRawKey p := by
  obtain ⟨w,U,rfl⟩ := leftKeyBaseShape L hb
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hv := (canonical _ hre).1
    have hshort : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hA := aLeftFromRoot p hre
    have hAO := aAtLeastTwoHasRightOFromRoot p hre guarded
    have hC := cNoLongLeftFromRoot p hre canonical guarded
    have hCZ := cNoZeroLeftFromRoot p hre canonical guarded
    have hB := root_not_bad_b_zero_write p hre canonical guarded
    have hE := eRightFromRoot p hre guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨j,L',hL'⟩ := hA rfl
      cases j with
      | zero =>
        change T=_ at hL'
        subst T
        have aux (n : Nat) (T : List (TokL × Nat)) :
            pushOL 1 (pushWL (n+1) (pushWL 1 T)) ≠
              (.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::U := by
          intro h
          obtain ⟨x,Q,hQ⟩ := wLeftPositive n (pushWL 1 T)
          rw [hQ] at h
          cases h
        exact (aux _ _ hl).elim
      | succ j =>
        obtain ⟨d,Q,hQ⟩ := hAO rfl ⟨j,L',hL'⟩
        cases hQ
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (simp at hl; done)
        | (rename_i _ c _ T'
           have hno : c=0 ∨ ¬OTop T := by
             cases c with
             | zero => exact Or.inl rfl
             | succ c => exact Or.inr fun ht => hB ⟨rfl,ht,_,_,rfl⟩
           obtain ⟨rfl,hT⟩ := bZWriteBeforeFZWord c 0 T _ hno hl
           dsimp only at hr
           rw [hr] at hp
           exact (bWordLeftCannotRightPairOnShort hp canonical guarded hshort rfl ⟨_,_,hT⟩ ⟨R,rfl⟩).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hCZ rfl ⟨_,_,rfl⟩).elim
        | exact (hC rfl ⟨_,_,rfl⟩).elim
        | exact (pushOL3NotSingle _ _ hl).elim
        | (simp at hl)
    | mEL =>
      obtain ⟨d,T',hT'⟩ := hE rfl
      change S=_ at hT'
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (have hL := pushOL1SingleExposes _ _ hl
           obtain ⟨rfl,rfl⟩ := leftTailZToOneBeforeWord _ _ _ _ _ hv hL
           exact ⟨i,_,rfl,hp,rfl,Or.inl ⟨_,rfl,hb⟩⟩)
        | (have hL := pushOL1SingleExposes _ _ hl
           obtain ⟨rfl,rfl⟩ := leftTailZToOneBeforeWord _ _ _ _ _ (validAfterOZ _ _ _ hv) hL
           exact ⟨i,_,rfl,hp,rfl,Or.inr ⟨_,rfl,hb⟩⟩)
    | mFL => macro_cases hs into s <;> contradiction

#print axioms aOneZeroRawKeyNeedsEarlierE
def RightWordOneHead : List (TokR × Nat) → Prop
  | (.W,_)::(.O,0)::_ => True
  | _ => False

def HasRightWordOne : List (TokR × Nat) → Prop
  | [] => False
  | a::R => RightWordOneHead (a::R) ∨ HasRightWordOne R

inductive RightWordOneScope : Config → Prop
  | none (s : Config) : ¬HasRightWordOne s.R → RightWordOneScope s
  | inF (L R) : ¬HasRightWordOne R →
      RightWordOneScope ⟨.mFL,(.O,0)::L,(.W,0)::(.O,0)::R⟩
  | inB (L R) : ¬HasRightWordOne R →
      RightWordOneScope ⟨.mBR,L,(.O,0)::(.W,0)::(.O,0)::R⟩

private theorem wOneTail (q : TokR × Nat) (R : List (TokR × Nat))
    (h : ¬HasRightWordOne (q::R)) : ¬HasRightWordOne R := fun hr => h (Or.inr hr)

private theorem wOneNoO (d : Nat) (R : List (TokR × Nat)) :
    ¬HasRightWordOne ((.O,d)::R) ↔ ¬HasRightWordOne R := by simp [HasRightWordOne,RightWordOneHead]

private theorem wOneNoZ (d : Nat) (R : List (TokR × Nat)) :
    ¬HasRightWordOne ((.Z,d)::R) ↔ ¬HasRightWordOne R := by simp [HasRightWordOne,RightWordOneHead]

private theorem wOneNoOnW (d : Nat) (R : List (TokR × Nat))
    (ho : ∀ T, R≠(.O,0)::T) (h : ¬HasRightWordOne R) : ¬HasRightWordOne ((.W,d)::R) := by
  intro hk
  rcases hk with hk | ht
  · rcases R with _ | ⟨⟨t,j⟩,R⟩
    · exact hk.elim
    cases t with
    | O =>
      cases j with
      | zero => exact ho _ rfl
      | succ j => exact hk.elim
    | Z => exact hk.elim
    | W => exact hk.elim
  · exact h ht

private theorem wOneChangeW (k j : Nat) (R : List (TokR × Nat))
    (h : ¬HasRightWordOne ((.W,k)::R)) : ¬HasRightWordOne ((.W,j)::R) := by
  exact wOneNoOnW j R (fun T he => h (Or.inl (he.symm ▸ trivial))) (wOneTail _ _ h)

private theorem wOnePushO (k : Nat) (R : List (TokR × Nat))
    (h : ¬HasRightWordOne R) : ¬HasRightWordOne (pushOR k R) := by
  cases k with
  | zero => exact h
  | succ k =>
    rcases R with _ | ⟨⟨t,j⟩,R⟩
    · exact (wOneNoO _ _).mpr h
    cases t with
    | O => exact (wOneNoO _ _).mpr (wOneTail _ _ h)
    | Z => exact (wOneNoO _ _).mpr h
    | W => exact (wOneNoO _ _).mpr h

private theorem wOnePushW (k : Nat) (R : List (TokR × Nat)) (ho : startsOR R=false)
    (h : ¬HasRightWordOne R) : ¬HasRightWordOne (pushWR k R) := by
  cases k with
  | zero => exact h
  | succ k =>
    rcases R with _ | ⟨⟨t,j⟩,R⟩
    · exact wOneNoOnW _ _ (by simp) h
    cases t with
    | O => cases ho
    | Z => exact wOneNoOnW _ _ (by simp) h
    | W => exact wOneChangeW _ _ _ h

private theorem wOneTailW (e : Nat) (R : List (TokR × Nat))
    (h : ¬HasRightWordOne ((.W,e)::R)) : ¬HasRightWordOne (tailWR e R) := by
  cases e with
  | zero => exact wOneTail _ _ h
  | succ e => exact wOneChangeW _ _ _ h

private theorem wOneTailZ (e k : Nat) (R : List (TokR × Nat))
    (h : ¬HasRightWordOne ((.Z,k)::R)) : ¬HasRightWordOne (tailZR e R) := by
  cases e with
  | zero => exact wOneTail _ _ h
  | succ e => exact (wOneNoZ _ _).mpr (wOneTail _ _ h)

private theorem wOnePushZeroNonO (R : List (TokR × Nat)) (ho : startsOR R=false)
    (h : ¬HasRightWordOne R) : ¬HasRightWordOne (pushZ1R R) := by
  rcases R with _ | ⟨⟨t,j⟩,R⟩
  · exact h
  cases t with
  | O => cases ho
  | Z => exact (wOneNoZ _ _).mpr (wOneTail _ _ h)
  | W => exact (wOneNoZ _ _).mpr h

private theorem wOnePushZAfterOne (R : List (TokR × Nat)) (hv : validSideR R=true)
    (hR : ∀ T, R≠(.O,1)::T) (h : ¬HasRightWordOne R) :
    ¬HasRightWordOne (pushZ1R (pushOR 1 R)) := by
  rcases R with _ | ⟨⟨t,d⟩,R⟩
  · exact (wOneNoZ _ _).mpr ((wOneNoO _ _).mpr h)
  cases t with
  | Z => exact (wOneNoZ _ _).mpr ((wOneNoO _ _).mpr h)
  | W => exact (wOneNoZ _ _).mpr ((wOneNoO _ _).mpr h)
  | O =>
    rcases d with _ | _ | d
    · exact wOnePushW 1 _ (notOAfterO 0 R hv) (wOneTail _ _ h)
    · exact (hR _ rfl).elim
    · exact wOneNoOnW _ _ (by simp) ((wOneNoO _ _).mpr (wOneTail _ _ h))

private theorem aShortThreeNoRightFourCore : ∀ l : Fin 8, ∀ r : Fin 22,
    accMode .mAR (rStepRec l .O 2) (dfaStepRec r .O 3)=false := by decide

private theorem aShortThreeNoRightFour (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    accMode .mAR (dfaL ((.O,2)::L)) (dfaR ((.O,3)::R))=false :=
  aShortThreeNoRightFourCore _ _

private theorem aWriteWordOneScope (L : List (TokL × Nat)) (R : List (TokR × Nat)) (d : Nat)
    (hv : validSideR ((.O,d)::R)=true)
    (hS : ShortLeftHead ⟨.mAR,L,(.O,d)::R⟩)
    (hg : accMode .mAR (dfaL L) (dfaR ((.O,d)::R))=true)
    (hK : ¬HasRightWordOne ((.O,d)::R)) :
    RightWordOneScope ⟨.mFL,L,pushZ1R (tailOR d R)⟩ := by
  have hn := wOneTail _ _ hK
  have hv' := notOAfterO d R hv
  rcases d with _ | _ | _ | _ | d
  · exact .none _ (wOnePushZeroNonO _ hv' hn)
  · exact .none _ ((wOneNoZ _ _).mpr ((wOneNoO _ _).mpr hn))
  · exact .none _ (wOnePushW 1 _ hv' hn)
  · obtain ⟨k,T,hT,hk⟩ := hS
    change L=_ at hT
    subst L
    rcases hk with rfl | rfl
    · exact .inF _ _ hn
    · exact Bool.noConfusion ((aShortThreeNoRightFour _ _).symm.trans hg)
  · exact .none _ (wOneNoOnW _ _ (by simp) ((wOneNoO _ _).mpr hn))

#print axioms aWriteWordOneScope
private theorem wOneNil : ¬HasRightWordOne [] := by simp [HasRightWordOne]
private theorem wOneSingle : ¬HasRightWordOne [(.O,0)] := (wOneNoO _ _).mpr wOneNil

private theorem wOneAAbsentStep (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hv : validSideR R=true) (hS : ShortLeftHead ⟨.mAR,L,R⟩)
    (hg : accMode .mAR (dfaL L) (dfaR R)=true) (h : ¬HasRightWordOne R)
    (hs : stepMacro ⟨.mAR,L,R⟩=some s) : RightWordOneScope s := by
  macro_cases hs into s
  all_goals first
    | exact .none _ wOneNil
    | exact .none _ (wOneTail _ _ h)
    | exact .none _ (wOnePushO 1 _ (wOneTailZ _ _ _ h))
    | exact .none _ (wOnePushO 1 _ (wOneTail _ _ h))
    | exact aWriteWordOneScope _ _ _ hv hS hg h

private theorem wOneBMayWrite (c : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hv : validSideR R=true) (h : ¬HasRightWordOne R) :
    RightWordOneScope ⟨.mFL,pushOL 1 (pushZL (c+1) L),pushZ1R (pushOR 1 R)⟩ := by
  by_cases hh : ∃ T, R=(.O,1)::T
  · obtain ⟨T,rfl⟩ := hh
    obtain ⟨U,hU⟩ := pushOneAfterZeroL c L
    rw [hU]
    exact .inF _ _ (wOneTail _ _ h)
  · exact .none _ (wOnePushZAfterOne _ hv (fun T ht => hh ⟨T,ht⟩) h)

private theorem wOneBAbsentStep (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hv : validSideR R=true) (h : ¬HasRightWordOne R)
    (hs : stepMacro ⟨.mBR,L,R⟩=some s) : RightWordOneScope s := by
  macro_cases hs into s
  all_goals first
    | exact .none _ wOneNil
    | exact .none _ wOneSingle
    | exact .none _ (wOnePushO 1 _ (wOneTailZ _ _ _ h))
    | exact .none _ (wOnePushO 3 _ (wOneTailW _ _ h))
    | exact .none _ (wOneTail _ _ (wOneTail _ _ h))
    | exact .none _ (wOnePushO 1 _ (wOneTailZ _ _ _ (wOneTail _ _ h)))
    | exact .none _ (wOnePushO 1 _ (wOneTail _ _ (wOneTail _ _ h)))
    | exact wOneBMayWrite _ _ _ (rightClockValidTailW _ _ (rightClockValidTail _ _ hv))
        (wOneTailW _ _ (wOneTail _ _ h))

private theorem wOneCAbsentStep (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hC : ¬ThreeOrMore L) (hv : validSideR R=true) (h2 : ∀ T, R≠(.O,1)::T)
    (h : ¬HasRightWordOne R) (hs : stepMacro ⟨.mCL,L,R⟩=some s) : RightWordOneScope s := by
  macro_cases hs into s
  all_goals first
    | exact .none _ h
    | exact .none _ (wOnePushO 1 _ h)
    | exact .none _ (wOnePushZAfterOne _ hv h2 h)
    | exact (hC ⟨_,_,rfl⟩).elim

private theorem wOneEAbsentStep (L : List (TokL × Nat)) (w : Nat) (R : List (TokR × Nat)) (s : Config)
    (h : ¬HasRightWordOne ((.W,w)::R))
    (hs : stepMacro ⟨.mEL,L,(.W,w)::R⟩=some s) : RightWordOneScope s := by
  have hn := (wOneNoZ 0 _).mpr h
  macro_cases hs into s
  all_goals first
    | exact .none _ h
    | exact .none _ (wOnePushO 1 _ h)
    | exact .none _ (wOnePushO 1 _ hn)
    | exact .none _ (wOneChangeW _ _ _ h)
    | exact .none _ (wOneNoOnW _ _ (by simp) hn)

private theorem wOneFAbsentStep (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hS : ShortLeftHead ⟨.mFL,L,R⟩) (hn : startsOR R=false) (h : ¬HasRightWordOne R)
    (hs : stepMacro ⟨.mFL,L,R⟩=some s) : RightWordOneScope s := by
  obtain ⟨j,T,hT,hj⟩ := hS
  change L=_ at hT
  subst L
  rcases hj with rfl | rfl
  · obtain ⟨_,hr⟩ := fRightProj 0 T R s rfl hs
    apply RightWordOneScope.none
    rw [hr]
    exact wOnePushO 1 _ h
  · obtain ⟨_,hr⟩ := fRightProj 2 T R s rfl hs
    change s.R=pushOR 1 (push01PairsR 1 R) at hr
    rw [fPairWrite _ hn] at hr
    apply RightWordOneScope.none
    rw [hr]
    exact (wOneNoO _ _).mpr ((wOneNoZ _ _).mpr ((wOneNoO _ _).mpr h))

private theorem wOneFTransfer (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (h : ¬HasRightWordOne R)
    (hs : stepMacro ⟨.mFL,(.O,0)::L,(.W,0)::(.O,0)::R⟩=some s) : RightWordOneScope s := by
  obtain ⟨hm,hr⟩ := fRightProj 0 L ((.W,0)::(.O,0)::R) s rfl hs
  rcases s with ⟨m,T,S⟩
  change m=.mBR at hm
  change S=(.O,0)::(.W,0)::(.O,0)::R at hr
  subst m S
  exact .inB _ _ h

private theorem wOneBConsumes (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hv : validSideR ((.O,0)::(.W,0)::(.O,0)::R)=true)
    (h : ¬HasRightWordOne R)
    (hs : stepMacro ⟨.mBR,L,(.O,0)::(.W,0)::(.O,0)::R⟩=some s) : RightWordOneScope s := by
  have hn := notOAfterO 0 R (rightClockValidTail _ _ (rightClockValidTail _ _ hv))
  cases L with
  | nil =>
    simp [stepMacro] at hs
    subst s
    exact .none _ ((wOneNoO _ _).mpr h)
  | cons a L =>
    simp [stepMacro] at hs
    subst s
    exact .none _ (wOnePushW 1 _ hn h)

#print axioms wOneBAbsentStep
#print axioms wOneBConsumes
theorem rightWordOneScopeBeforeShort {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) : RightWordOneScope s := by
  induction h with
  | root => exact .none _ wOneNil
  | @next k p s hp hs ih =>
    have hpre : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have old := ih hpre
    have hre := macroAtReach hp
    have hv := (canonical _ hre).2
    have hg := guarded _ hre
    have hS (hm : p.mode=.mAR ∨ p.mode=.mFL) :=
      shortAFBeforeObstruction hp canonical guarded hpre hm
    have hC := cNoLongLeftFromRoot p hre canonical guarded
    have hC2 (hm : p.mode=.mCL) (R : List (TokR × Nat)) :=
      fun hr => cNoRightTwoBeforeShortObstruction hp canonical guarded hpre hm R hr
    have hE := eRightFromRoot p hre guarded
    cases old with
    | inB L R hh => exact wOneBConsumes L R s hv hh hs
    | inF L R hh => exact wOneFTransfer L R s hh hs
    | none p hh =>
      rcases p with ⟨m,L,R⟩
      cases m with
      | mAR => exact wOneAAbsentStep L R s hv (hS (Or.inl rfl)) hg hh hs
      | mBR => exact wOneBAbsentStep L R s hv hh hs
      | mCL => exact wOneCAbsentStep L R s (hC rfl) hv (hC2 rfl) hh hs
      | mEL =>
        obtain ⟨w,T,hT⟩ := hE rfl
        change R=_ at hT
        subst R
        exact wOneEAbsentStep L w T s hh hs
      | mFL => exact wOneFAbsentStep L R s (hS (Or.inr rfl)) (fNoORightForKey _ _ hg) hh hs

theorem aCannotWordOneBeforeShort {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hm : s.mode=.mAR) :
    ¬HasRightWordOne s.R := by
  cases rightWordOneScopeBeforeShort h canonical guarded ho with
  | none _ hn => exact hn
  | inB => cases hm
  | inF => cases hm

#print axioms rightWordOneScopeBeforeShort
#print axioms aCannotWordOneBeforeShort
inductive AOneOneInput (T : List (TokL × Nat)) : Config → Prop
  | paired (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      pushZ1L L=T → AOneOneInput T ⟨.mBR,L,(.O,0)::(.Z,0)::(.O,0)::R⟩
  | bareE (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      tailZL d L=T → AOneOneInput T ⟨.mEL,(.Z,d+1)::L,R⟩
  | oneE (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      tailZL d L=T → AOneOneInput T ⟨.mEL,(.O,0)::(.Z,d+1)::L,R⟩

private theorem wOneBEmptyNoPattern {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hm : s.mode=.mBR) (hl : s.L=[]) :
    ¬HasRightWordOne s.R := by
  obtain ⟨k,T,hT⟩ := bEmptyRightLongFromRoot s (macroAtReach h) guarded hm hl
  cases rightWordOneScopeBeforeShort h canonical guarded ho with
  | none _ hn => exact hn
  | inF => cases hm
  | inB => cases hT

private theorem wOneRightPairLeadingOne (L : List (TokL × Nat)) (c : Nat) (R : List (TokR × Nat))
    (h : RightLanguage ⟨.mBR,L,(.O,c)::(.Z,0)::(.O,0)::R⟩) : c=0 := by
  cases h with
  | pure _ hp => simp [pureR] at hp
  | bPair => rfl

set_option maxHeartbeats 2600000 in
theorem aOneOneNeedsPairedBOrLongE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mAR) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::T) (hne : T≠[]) (hr : s.R=(.O,0)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ AOneOneInput T p := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hRL := rightLanguageBeforeObstruction hp canonical guarded hpre
    have ha (hm : p.mode=.mAR) := aCannotWordOneBeforeShort hp canonical guarded hpre hm
    have hb (hm : p.mode=.mBR) (hl : p.L=[]) := wOneBEmptyNoPattern hp canonical guarded hpre hm hl
    have hC := cNoLongLeftFromRoot p hre canonical guarded
    have hCZ := cNoZeroLeftFromRoot p hre canonical guarded
    have hE := eRightFromRoot p hre guarded
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      have hh := ha rfl
      dsimp only at hr
      rw [hr] at hh
      exact (hh (Or.inl trivial)).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (have hh := hb rfl rfl
           dsimp only at hr
           rw [hr] at hh
           exact (hh (Or.inr (Or.inl trivial))).elim)
        | (dsimp only at hr
           rw [hr] at hp hRL
           have hc := wOneRightPairLeadingOne _ _ _ hRL
           cases hc
           have hL := pushOL1SingleExposes _ _ hl
           exact ⟨i,_,rfl,hp,.paired _ _ hL⟩)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hCZ rfl ⟨_,_,rfl⟩).elim
        | exact (hC rfl ⟨_,_,rfl⟩).elim
        | exact (pushOL3NotSingle _ _ hl).elim
        | (simp at hl; exact (hne hl).elim)
    | mEL =>
      obtain ⟨d,U,hU⟩ := hE rfl
      change S=_ at hU
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | exact ⟨i,_,rfl,hp,.bareE _ _ _ (pushOL1SingleExposes _ _ hl)⟩
        | exact ⟨i,_,rfl,hp,.oneE _ _ _ (pushOL1SingleExposes _ _ hl)⟩
    | mFL => macro_cases hs into s <;> contradiction

#print axioms aOneOneNeedsPairedBOrLongE
def BPairedEvenRawKey (s : Config) : Prop :=
  s.mode=.mBR ∧ BLeftKeyPair s.R ∧
    ∃ j T, s.L=(.O,j)::T ∧ j%2=1 ∧ LeftKeyBase T

inductive ELongASelectorLeft : List (TokL × Nat) → Prop
  | bareZ3 (T : List (TokL × Nat)) : LeftKeyBase T → ELongASelectorLeft ((.Z,2)::T)
  | oneZ3 (T : List (TokL × Nat)) : LeftKeyBase T → ELongASelectorLeft ((.O,0)::(.Z,2)::T)
  | bareW2 (w : Nat) (T : List (TokL × Nat)) :
      ELongASelectorLeft ((.Z,1)::(.W,1)::(.Z,0)::(.W,w)::T)
  | oneW2 (w : Nat) (T : List (TokL × Nat)) :
      ELongASelectorLeft ((.O,0)::(.Z,1)::(.W,1)::(.Z,0)::(.W,w)::T)
  | bareEven (j : Nat) (T : List (TokL × Nat)) : j%2=1 → LeftKeyBase T →
      ELongASelectorLeft ((.Z,1)::(.W,0)::(.O,j)::T)
  | oneEven (j : Nat) (T : List (TokL × Nat)) : j%2=1 → LeftKeyBase T →
      ELongASelectorLeft ((.O,0)::(.Z,1)::(.W,0)::(.O,j)::T)

private theorem pushLZeroBeforeWOneEven (x : Nat) (T L : List (TokL × Nat))
    (hv : validSideL L=true)
    (h : pushZ1L L=(.W,0)::(.O,x)::T) :
    L=(.O,x+2)::T := by
  rcases L with _ | ⟨⟨t,d⟩,L⟩
  · cases h
  cases t with
  | Z => cases h
  | W => cases h
  | O =>
    rcases d with _ | _ | d
    · cases h
    · have hL : L=(.O,x)::T := by
        rcases L with _ | ⟨⟨a,c⟩,L⟩
        · cases h
        cases a with
        | O => exact (List.cons.inj h).2
        | Z => cases h
        | W => cases h
      rw [hL] at hv
      exact (adjacentL 1 x T hv).elim
    · cases h
      rfl

theorem aOneSelectorNeedsPairedEvenOrLongE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (ha : AOneBeforeOddKeyWriter s) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧
      (BPairedEvenRawKey p ∨ (p.mode=.mEL ∧ ELongASelectorLeft p.L)) := by
  obtain ⟨hm,hL,R,hR⟩ := ha
  cases hsL : s.L with
  | nil => cases hsL ▸ hL
  | cons a T =>
    rw [hsL] at hL
    have hne : T≠[] := by cases hL <;> simp
    have ha : a=(.O,0) := by cases hL <;> rfl
    subst a
    obtain ⟨i,p,hi,hp,hP⟩ := aOneOneNeedsPairedBOrLongE h canonical guarded ho hm T R hsL hne hR
    have hre := macroAtReach hp
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hv := (canonical _ hre).1
    cases hL with
    | zeroThen U hb =>
      obtain ⟨w,V,rfl⟩ := leftKeyBaseShape U hb
      cases hP with
      | paired L R hz =>
        have hz' : pushZL 1 L=(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::V := hz
        obtain ⟨_,hW⟩ := bZWriteBeforeFZWord 0 0 L _ (Or.inl rfl) (by change pushOL 1 (pushZL 1 L)=_; rw [hz']; rfl)
        exact (bWordLeftCannotRightPairOnShort hp canonical guarded hpre rfl ⟨_,_,hW⟩ ⟨R,rfl⟩).elim
      | bareE d L R hz =>
        obtain ⟨rfl,rfl⟩ := leftTailZToOneBeforeWord _ _ _ _ _ hv hz
        exact ⟨i,_,hi,hp,Or.inr ⟨rfl,.bareZ3 _ hb⟩⟩
      | oneE d L R hz =>
        obtain ⟨rfl,rfl⟩ := leftTailZToOneBeforeWord _ _ _ _ _ (validAfterOZ _ _ _ hv) hz
        exact ⟨i,_,hi,hp,Or.inr ⟨rfl,.oneZ3 _ hb⟩⟩
    | twoWords w U =>
      cases hP with
      | paired L R hz =>
        have hL := ndBeforeZeroToTwo L ((.Z,0)::(.W,w)::U) (by simp [WordLeft]) hz
        exact ⟨i,_,hi,hp,Or.inl ⟨rfl,⟨R,rfl⟩,1,_,hL,rfl,trivial⟩⟩
      | bareE d L R hz =>
        cases d with
        | zero =>
          change L=_ at hz
          subst L
          exact ⟨i,_,hi,hp,Or.inr ⟨rfl,.bareW2 _ _⟩⟩
        | succ d => cases hz
      | oneE d L R hz =>
        cases d with
        | zero =>
          change L=_ at hz
          subst L
          exact ⟨i,_,hi,hp,Or.inr ⟨rfl,.oneW2 _ _⟩⟩
        | succ d => cases hz
    | wordEven j U hj hb =>
      cases hP with
      | paired L R hz =>
        have hL := pushLZeroBeforeWOneEven j U L hv hz
        exact ⟨i,_,hi,hp,Or.inl ⟨rfl,⟨R,rfl⟩,j+2,U,hL,by omega,hb⟩⟩
      | bareE d L R hz =>
        cases d with
        | zero =>
          change L=_ at hz
          subst L
          exact ⟨i,_,hi,hp,Or.inr ⟨rfl,.bareEven _ _ hj hb⟩⟩
        | succ d => cases hz
      | oneE d L R hz =>
        cases d with
        | zero =>
          change L=_ at hz
          subst L
          exact ⟨i,_,hi,hp,Or.inr ⟨rfl,.oneEven _ _ hj hb⟩⟩
        | succ d => cases hz

#print axioms aOneSelectorNeedsPairedEvenOrLongE
theorem cNoResetClockNeedsEvenBOrE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ (BPairedEvenRawKey p ∨ (p.mode=.mEL ∧ ELongASelectorLeft p.L))) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) := by
  rcases cNoResetClockNeedsAOneOrLargeE h canonical guarded ho hpair hwide hC hm k t b L R ht hl hr with
    ⟨i,p,hi,hp,hA⟩ | he
  · obtain ⟨j,u,hj,hu,hB⟩ := aOneSelectorNeedsPairedEvenOrLongE hp canonical guarded (fun m hi u hu => ho m (by omega) u hu) hA
    exact Or.inl ⟨j,u,by omega,hu,hB⟩
  · exact Or.inr he

#print axioms cNoResetClockNeedsEvenBOrE

private theorem oddBeforeEvenPush (q c : Nat) (L T : List (TokL × Nat))
    (hq : q%2=1) (hc : c%2=1) (hb : LeftKeyBase T)
    (h : pushOL q L=(.O,c)::T) : HasOddLeftKey L := by
  rcases q with _ | q
  · omega
  · rcases L with _ | ⟨⟨t,d⟩,L⟩
    · have h' : q=c := (Prod.mk.inj (List.cons.inj h).1).2
      omega
    cases t with
    | O =>
      change (.O,d+q+1)::L=_ at h
      cases h
      exact Or.inl ⟨by omega,hb⟩
    | Z =>
      have h' : q=c := (Prod.mk.inj (List.cons.inj h).1).2
      omega
    | W =>
      have h' : q=c := (Prod.mk.inj (List.cons.inj h).1).2
      omega

set_option maxHeartbeats 2600000 in
theorem bPairedEvenNeedsOddF {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hb : BPairedEvenRawKey s) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ p.mode=.mFL ∧ HasOddLeftKey p.L := by
  obtain ⟨hm,⟨R,hr⟩,c,T,hl,hc,hT⟩ := hb
  cases h with
  | root => change []=_ at hr; cases hr
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hv := (canonical _ hre).1
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hRL := rightLanguageBeforeObstruction hp canonical guarded hpre
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr; rw [hr] at hRL; exact (badZORightAtA _ _ _ _ hRL).elim)
        | (have hRt := pushRightOneInv _ _ hr
           rw [hRt] at hRL
           exact (aWordOverRightPairImpossible _ _ _ hRL).elim)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hl;done)
        | (dsimp only at hr; rw [hr] at hRL
           exact (badSecondZORightAtB _ _ _ _ _ hRL).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      dsimp only at hl
      rw [hl] at hv
      exact (adjacentL 0 c T hv).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨k,U,hU,hk⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
      change L=_ at hU
      subst L
      have auxW (e : Nat) (Q : List (TokL × Nat))
          (he : pushOL 3 (tailWL e Q)=(.O,c)::T) :
          HasOddLeftKey ((.W,e)::Q) := by
        apply Classical.byContradiction
        intro hn
        exact leftOddTailW _ _ (leftOddTail _ _ hn) (oddBeforeEvenPush 3 c _ T (by decide) hc hT he)
      have auxZ (e : Nat) (Q : List (TokL × Nat))
          (he : pushOL 1 (tailZL e Q)=(.O,c)::T) :
          HasOddLeftKey ((.Z,e)::Q) := by
        apply Classical.byContradiction
        intro hn
        exact leftOddTailZ _ _ (leftOddTail _ _ hn) (oddBeforeEvenPush 1 c _ T (by decide) hc hT he)
      rcases hk with rfl | rfl <;> macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hl; omega)
        | exact ⟨i,_,rfl,hp,rfl,Or.inr (auxW _ _ hl)⟩
        | exact ⟨i,_,rfl,hp,rfl,Or.inr (auxZ _ _ hl)⟩

#print axioms bPairedEvenNeedsOddF
def BOddWordRawKey (s : Config) : Prop :=
  s.mode=.mBR ∧ (∃ d R, s.R=(.O,0)::(.W,d)::R) ∧
    ∃ j T, s.L=(.O,j)::T ∧ j%2=0 ∧ LeftKeyBase T

private theorem oddABuriedForcesRightOne (s : Config) (hm : s.mode=.mAR) (x : TokL × Nat)
    (j : Nat) (T : List (TokL × Nat))
    (hl : s.L=(.O,0)::x::(.O,j)::T) (hx : x=(.W,0) ∨ x=(.Z,0))
    (hj : j%2=0) (hb : LeftKeyBase T) (h : OddLeftKeyScope s) :
    ∃ R, s.R=(.O,0)::R := by
  cases h with
  | none _ hn =>
    rw [hl] at hn
    exact (hn (Or.inr (Or.inr (Or.inl ⟨hj,hb⟩)))).elim
  | aHead k U R hk hbase hnone =>
    dsimp only at hl
    have hu := (List.cons.inj hl).2
    rw [hu] at hbase
    rcases hx with rfl | rfl <;> exact hbase.elim
  | aBuried => exact ⟨_,rfl⟩
  | fHead => cases hm
  | fBuried => cases hm
  | bHead => cases hm
  | bWordHead => cases hm

set_option maxHeartbeats 2600000 in
theorem fPairedBuriedOddNeedsBWord {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hw : MacroPrefixAvoids n FUnpairedOddKeyWriter)
    (hm : s.mode=.mFL) (x : TokL × Nat) (j : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::x::(.O,j)::T) (hx : x=(.W,0) ∨ x=(.Z,0))
    (hj : j%2=0) (hb : LeftKeyBase T) (hr : s.R=(.Z,0)::(.O,0)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ BOddWordRawKey p := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hpre : NoAShortObstructionBefore i := fun z hz u hu => ho z (by omega) u hu
    have old := oddLeftKeyScopeBeforeUnpairedWriter hp canonical guarded hpre (fun z hz u hu => hw z (by omega) u hu)
    have hv := (canonical _ hre).2
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨rfl,rfl⟩ := restoreLongerOneAny _ _ _ hv hr
      change L=_ at hl
      obtain ⟨U,hU⟩ := oddABuriedForcesRightOne ⟨.mAR,L,(.O,1)::_⟩ rfl x j T hl hx hj hb old
      cases hU
    | mBR =>
      cases old with
      | none _ hN =>
        macro_cases hs into s <;> try contradiction
        have hL := pushOL1SingleExposes _ _ hl
        have hZ : ¬HasOddLeftKey (x::(.O,j)::T) := by
          rw [←hL]
          exact leftOddPushZero _ _ hN
        exact (hZ (Or.inr (Or.inl ⟨hj,hb⟩))).elim
      | bHead c L Q hc hQ hN =>
        simp [stepMacro] at hs
        subst s
        cases hm
      | bWordHead c L d Q hc hQ hN =>
        exact ⟨i,_,rfl,hp,rfl,⟨d,Q,rfl⟩,c,L,rfl,hc,hQ⟩
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨k,U,hU,hk⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
      change L=_ at hU
      subst L
      rcases hk with rfl | rfl <;> macro_cases hs into s <;> contradiction

theorem bPairedEvenNeedsEarlierOddWordB {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hw : MacroPrefixAvoids n FUnpairedOddKeyWriter)
    (hb : BPairedEvenRawKey s) :
    ∃ i p, i+2=n ∧ MacroAt i p ∧ BOddWordRawKey p := by
  obtain ⟨i,p,hi,hp,hm,hK⟩ := bPairedEvenNeedsOddF h canonical guarded ho hb
  have hpre : NoAShortObstructionBefore i := fun z hz u hu => ho z (by omega) u hu
  have old := oddLeftKeyScopeBeforeUnpairedWriter hp canonical guarded hpre (fun z hz u hu => hw z (by omega) u hu)
  have hstep := macroAtStepTo hp (hi.symm ▸ h)
  obtain ⟨_,⟨R,hr⟩,c,T,hl,hc,hT⟩ := hb
  cases old with
  | none _ hN => exact (hN hK).elim
  | aHead => cases hm
  | aBuried => cases hm
  | bHead => cases hm
  | bWordHead => cases hm
  | fHead j U R' hj hU hN =>
    have hs := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
    obtain ⟨k,V,hV,hk⟩ := hs
    have hq := (Prod.mk.inj (List.cons.inj hV).1).2
    subst k
    obtain ⟨w,W,rfl⟩ := leftKeyBaseShape U hU
    rcases hk with rfl | rfl <;> simp [stepMacro] at hstep <;> subst s
    all_goals
      have h' : (2 : Nat)=c := (Prod.mk.inj (List.cons.inj hl).1).2
      omega
  | fBuried x j U R' hx hj hU hN =>
    obtain ⟨_,hproj⟩ := fRightProj 0 (x::(.O,j)::U) R' s rfl hstep
    have hPair := pushRightOneInv _ _ (hproj.symm.trans hr)
    obtain ⟨k,u,hk,hu,hW⟩ := fPairedBuriedOddNeedsBWord hp canonical guarded hpre
      (fun z hz v hv => hw z (by omega) v hv) rfl x j U R rfl hx hj hU hPair
    exact ⟨k,u,by omega,hu,hW⟩

#print axioms fPairedBuriedOddNeedsBWord
#print axioms bPairedEvenNeedsEarlierOddWordB
theorem eLongASelectorNeedsEarlierSweep {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mEL) (hL : ELongASelectorLeft s.L) :
    ∃ i p, i<n ∧ MacroAt i p ∧ CSweepTo ELongASelectorLeft p := by
  obtain ⟨i,hi,p,hp,hC⟩ := eEndpointEarlierCSweep h hm (.now hL) canonical guarded
  exact ⟨i,p,hi,hp,hC⟩

private theorem firstUnpairedWriterThrough (i : Nat)
    (h : ∃ p, MacroAt i p ∧ FUnpairedOddKeyWriter p) :
    ∃ m p, m≤i ∧ MacroAt m p ∧ FUnpairedOddKeyWriter p ∧ MacroPrefixAvoids m FUnpairedOddKeyWriter := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hpre : MacroPrefixAvoids i FUnpairedOddKeyWriter
    · obtain ⟨p,hp,hF⟩ := h
      exact ⟨i,p,by omega,hp,hF,hpre⟩
    · have h' : ∃ j < i, ∃ p, MacroAt j p ∧ FUnpairedOddKeyWriter p := by
        apply Classical.byContradiction
        intro hn
        exact hpre (fun j hj p hp h' => hn ⟨j,hj,p,hp,h'⟩)
      obtain ⟨j,hj,p,hp,hF⟩ := h'
      obtain ⟨m,u,hm,hu,hU,hmin⟩ := ih j hj ⟨p,hp,hF⟩
      exact ⟨m,u,by omega,hu,hU,hmin⟩

theorem cNoResetClockNeedsOddWordOrSweeps {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ ((BOddWordRawKey p ∧ MacroPrefixAvoids i FUnpairedOddKeyWriter) ∨ CSweepTo ELongASelectorLeft p)) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) := by
  classical
  rcases cNoResetClockNeedsUnpairedFOrLargeE h canonical guarded ho hpair hwide hC hm k t b L R ht hl hr with
    ⟨i,p,hi,hpi,hFi,_⟩ | he
  · obtain ⟨m,p,hmle,hp,hF,hmin⟩ := firstUnpairedWriterThrough i ⟨p,hpi,hFi⟩
    obtain ⟨j,u,hj,hu,hA⟩ := unpairedOddWriterNeedsAOne hp canonical guarded (fun z hz q hq => ho z (by omega) q hq) hF
    obtain ⟨l,v,hl',hv,hV⟩ := aOneSelectorNeedsPairedEvenOrLongE hu canonical guarded (fun z hz q hq => ho z (by omega) q hq) hA
    rcases hV with hB | ⟨hm,hE⟩
    · obtain ⟨a,w,ha,hw,hW⟩ := bPairedEvenNeedsEarlierOddWordB hv canonical guarded
        (fun z hz q hq => ho z (by omega) q hq) (fun z hz q hq => hmin z (by omega) q hq) hB
      exact Or.inl ⟨a,w,by omega,hw,Or.inl ⟨hW,fun z hz q hq => hmin z (by omega) q hq⟩⟩
    · obtain ⟨a,w,ha,hw,hW⟩ := eLongASelectorNeedsEarlierSweep hv canonical guarded hm hE
      exact Or.inl ⟨a,w,by omega,hw,Or.inr hW⟩
  · exact Or.inr he

#print axioms eLongASelectorNeedsEarlierSweep
#print axioms cNoResetClockNeedsOddWordOrSweeps
theorem bRightOneWordOneNeedsF {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (d : Nat) (R : List (TokR × Nat))
    (hr : s.R=(.O,0)::(.W,0)::(.O,d)::R) :
    ∃ i T, i+1=n ∧ MacroAt i ⟨.mFL,(.O,0)::T,(.W,0)::(.O,d)::R⟩ := by
  cases h with
  | root => change []=_ at hr; cases hr
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hv := (canonical _ hre).2
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hRL := rightLanguageBeforeObstruction hp canonical guarded hpre
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr; rw [hr] at hRL; exact (badZORightAtA _ _ _ _ hRL).elim)
        | (have hRt := pushRightOneInv _ _ hr
           rw [hRt] at hv
           exact (adjacentWordR _ _ _ hv).elim)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (dsimp only at hr; rw [hr] at hRL
           exact (badSecondZORightAtB _ _ _ _ _ hRL).elim)
        | (have hRt := pushRightOneInv _ _ hr
           rw [hRt] at hv
           exact (adjacentWordR _ _ _ (rightClockValidTail _ _ hv)).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      have hR := pushRightOneInv _ _ hr
      obtain ⟨c,T,hT⟩ := cGuardRightO _ _ hg
      change S=_ at hT
      rw [hR] at hT
      cases hT
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨j,T,hT,hj⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
      change L=_ at hT
      subst L
      have hn := fNoORightForKey _ _ hg
      rcases hj with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 T S s rfl hs
        have hS := pushRightOneInv _ _ (hproj.symm.trans hr)
        change S=_ at hS
        subst S
        exact ⟨i,T,rfl,hp⟩
      · obtain ⟨_,hproj⟩ := fRightProj 2 T S s rfl hs
        change s.R=pushOR 1 (push01PairsR 1 S) at hproj
        rw [fPairWrite _ hn,hr] at hproj
        cases hproj

private theorem oddFHeadConsumesKey (j : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hS : ShortLeftHead ⟨.mFL,(.O,j)::T,R⟩)
    (hb : LeftKeyBase T) (hn : ¬HasOddLeftKey T)
    (hs : stepMacro ⟨.mFL,(.O,j)::T,R⟩=some s) : ¬HasOddLeftKey s.L := by
  obtain ⟨k,U,hU,hk⟩ := hS
  have hh := (Prod.mk.inj (List.cons.inj hU).1).2
  subst k
  obtain ⟨w,L,rfl⟩ := leftKeyBaseShape T hb
  rcases hk with rfl | rfl <;> simp [stepMacro] at hs <;> subst s
  all_goals exact leftOddNoOnO _ _ (leftOddTail _ _ hn) (by simp [LeftKeyBase,tailWL])

private theorem oddFBuriedConsumesKey (x : TokL × Nat) (j : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hx : x=(.W,0) ∨ x=(.Z,0)) (hj : j%2=0) (hn : ¬HasOddLeftKey T)
    (hs : stepMacro ⟨.mFL,(.O,0)::x::(.O,j)::T,R⟩=some s) : ¬HasOddLeftKey s.L := by
  rcases hx with rfl | rfl <;> simp [stepMacro] at hs <;> subst s
  · exact (show ¬HasOddLeftKey ((.O,j+3)::T) from leftOddNoEven _ _ (by omega) hn)
  · exact (show ¬HasOddLeftKey ((.O,j+1)::T) from leftOddNoEven _ _ (by omega) hn)

private theorem freshFOddWriterShape (s u : Config)
    (hm : s.mode=.mFL) (hl : ∃ T, s.L=(.O,0)::T)
    (hv : validSideL s.L=true) (hn : ¬HasOddLeftKey s.L)
    (hs : stepMacro s=some u) (hh : HasOddLeftKey u.L) : FUnpairedOddLeftShape s.L := by
  obtain ⟨T,hT⟩ := hl
  rcases s with ⟨m,L,R⟩
  change m=.mFL at hm
  change L=_ at hT
  subst m L
  macro_cases hs into u <;> try contradiction
  all_goals first
    | exact (leftOddSingle hh).elim
    | (obtain ⟨rfl,hb⟩ := fZTrimCreatesOddHead _ _ (by simpa [validSideL] using hv)
          (leftOddTail _ _ (leftOddTail _ _ hn)) hh
       exact .zeroThen _ hb)
    | exact fWTrimCreatesOddHead _ _ (by simpa [validSideL] using hv)
        (leftOddTail _ _ (leftOddTail _ _ hn)) hh

theorem bOddWordNeedsEarlierFWord {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hw : MacroPrefixAvoids n FUnpairedOddKeyWriter)
    (hB : BOddWordRawKey s) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ p.mode=.mFL ∧ WTop p.R ∧ FUnpairedOddLeftShape p.L := by
  obtain ⟨hm,⟨d,R,hr⟩,j,T,hl,hj,hT⟩ := hB
  have hK : HasOddLeftKey s.L := by rw [hl]; exact Or.inl ⟨hj,hT⟩
  cases h with
  | root => cases hr
  | @next i p s hp hs =>
    have hpre : NoAShortObstructionBefore i := fun z hz u hu => ho z (by omega) u hu
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hv := (canonical _ hre).1
    have hshort (hm : p.mode=.mAR ∨ p.mode=.mFL) :=
      shortAFBeforeObstruction hp canonical guarded hpre hm
    have hRL := rightLanguageBeforeObstruction hp canonical guarded hpre
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr; rw [hr] at hRL; exact (badZORightAtA _ _ _ _ hRL).elim)
        | exact (aWordLeftNonO _ _ ⟨j,T,hl⟩).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hl;done)
        | (dsimp only at hr; rw [hr] at hRL
           exact (badSecondZORightAtB _ _ _ _ _ hRL).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      have hS := pushRightOneInv _ _ hr
      obtain ⟨c,U,hU⟩ := cGuardRightO _ _ hg
      change S=_ at hU
      rw [hS] at hU
      cases hU
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨c,U,hU,hc⟩ := hshort (Or.inr rfl)
      change L=_ at hU
      subst L
      have hn := fNoORightForKey _ _ hg
      rcases hc with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 U S s rfl hs
        have hS := pushRightOneInv _ _ (hproj.symm.trans hr)
        change S=_ at hS
        have old := oddLeftKeyScopeBeforeUnpairedWriter hp canonical guarded hpre
          (fun z hz u hu => hw z (by omega) u hu)
        cases old with
        | none _ hN =>
          exact ⟨i,_,rfl,hp,rfl,⟨d,R,hS⟩,freshFOddWriterShape _ _ rfl ⟨U,rfl⟩ hv hN hs hK⟩
        | fHead c U R' hc hb hN =>
          exact (oddFHeadConsumesKey _ _ _ _ (hshort (Or.inr rfl)) hb hN hs hK).elim
        | fBuried x c U R' hx hc hb hN =>
          exact (oddFBuriedConsumesKey _ _ _ _ _ hx hc hN hs hK).elim
      · obtain ⟨_,hproj⟩ := fRightProj 2 U S s rfl hs
        change s.R=pushOR 1 (push01PairsR 1 S) at hproj
        rw [fPairWrite _ hn,hr] at hproj
        cases hproj

#print axioms bRightOneWordOneNeedsF
#print axioms bOddWordNeedsEarlierFWord
def AThreeBeforeOddKeyWriter (s : Config) : Prop :=
  s.mode=.mAR ∧ FUnpairedOddLeftShape s.L ∧ ∃ c R, s.R=(.O,c+2)::R

def BFoldBeforeOddKeyWriter (s : Config) : Prop :=
  s.mode=.mBR ∧ (∃ d R, s.R=(.O,0)::(.W,0)::(.O,d)::R) ∧
    (LeftKeyBase s.L ∨ ∃ j T, s.L=(.O,j)::T ∧ j%2=1 ∧ LeftKeyBase T)

private theorem aWriteWordFromAtLeastThree (d : Nat) (R : List (TokR × Nat))
    (hv : validSideR ((.O,d)::R)=true) (h : WTop (pushZ1R (tailOR d R))) : ∃ c, d=c+2 := by
  rcases d with _ | _ | d
  · exact (writeZeroOnNonOneIsNoW R (notOAfterO 0 R hv) h).elim
  · simp [tailOR,pushZ1R,WTop] at h
  · exact ⟨d,rfl⟩

private theorem bWriteWordConsumesSingletonW (e : Nat) (R : List (TokR × Nat))
    (h : WTop (pushZ1R (pushOR 1 (tailWR e R)))) : e=0 ∧ StartsO R := by
  cases e with
  | succ e => simp [tailWR,pushOR,pushZ1R,WTop] at h
  | zero =>
    change WTop (pushZ1R (pushOR 1 R)) at h
    rcases R with _ | ⟨⟨t,c⟩,R⟩
    · simp [pushOR,pushZ1R,WTop] at h
    cases t with
    | O => exact ⟨rfl,c,R,rfl⟩
    | Z => simp [pushOR,pushZ1R,WTop] at h
    | W => simp [pushOR,pushZ1R,WTop] at h

private theorem leftMultiZeroCannotStartW (c : Nat) (L : List (TokL × Nat)) :
    ¬WordLeft (pushZL (c+2) L) := by
  rcases h : pushZ1L L with _ | ⟨⟨t,d⟩,T⟩
  · rw [pushZL,h]
    simp [WordLeft]
  cases t <;> rw [pushZL,h] <;> simp [WordLeft]

private theorem bFoldProducesOddWriterLeft (c : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hB : ¬BadBZeroWrite ⟨.mBR,L,(.O,c)::R⟩) (hv : validSideL L=true)
    (V : List (TokL × Nat)) (hV : pushOL 1 (pushZL (c+1) L)=V)
    (h : FUnpairedOddLeftShape V) :
    c=0 ∧ (LeftKeyBase L ∨ ∃ j T, L=(.O,j)::T ∧ j%2=1 ∧ LeftKeyBase T) := by
  cases h with
  | zeroThen U hb =>
    obtain ⟨w,T,rfl⟩ := leftKeyBaseShape U hb
    have hno : c=0 ∨ ¬OTop L := by
      cases c with
      | zero => exact Or.inl rfl
      | succ c => exact Or.inr fun ht => hB ⟨rfl,ht,_,_,rfl⟩
    obtain ⟨rfl,hQ⟩ := bZWriteBeforeFZWord c 0 L _ hno hV
    exact ⟨rfl,Or.inl (hQ.symm ▸ hb)⟩
  | twoWords w T =>
    have hZ := pushOL1SingleExposes _ _ hV
    obtain rfl : c=0 := by
      cases c with
      | zero => rfl
      | succ c => exact (leftMultiZeroCannotStartW c L ⟨_,_,hZ⟩).elim
    have hV := ndBeforeZeroToTwo L ((.Z,0)::(.W,w)::T) (by simp [WordLeft]) hZ
    exact ⟨rfl,Or.inr ⟨1,_,hV,rfl,trivial⟩⟩
  | wordEven j T hj hb =>
    have hZ := pushOL1SingleExposes _ _ hV
    obtain rfl : c=0 := by
      cases c with
      | zero => rfl
      | succ c => exact (leftMultiZeroCannotStartW c L ⟨_,_,hZ⟩).elim
    have hV := pushLZeroBeforeWOneEven j T L hv hZ
    exact ⟨rfl,Or.inr ⟨j+2,T,hV,by omega,hb⟩⟩

theorem fWordOddShapeNeedsAThreeOrBFold {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mFL) (hW : WTop s.R) (hL : FUnpairedOddLeftShape s.L) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ (AThreeBeforeOddKeyWriter p ∨ BFoldBeforeOddKeyWriter p) := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hpre : NoAShortObstructionBefore i := fun z hz u hu => ho z (by omega) u hu
    have hv := canonical _ hre
    have hB := root_not_bad_b_zero_write _ hre canonical guarded
    rcases p with ⟨m,L,R⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨d,hd⟩ := aWriteWordFromAtLeastThree _ _ hv.2 hW
      rw [hd] at hp
      exact ⟨i,_,rfl,hp,Or.inl ⟨rfl,hL,d,_,rfl⟩⟩
    | mBR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨rfl,d,S,hS⟩ := bWriteWordConsumesSingletonW _ _ hW
      obtain ⟨rfl,hL'⟩ := bFoldProducesOddWriterLeft _ _ _ hB hv.1 _ rfl hL
      rw [hS] at hp
      exact ⟨i,_,rfl,hp,Or.inr ⟨rfl,⟨d,S,rfl⟩,hL'⟩⟩
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨c,U,hU,hc⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
      change L=_ at hU
      subst L
      rcases hc with rfl | rfl <;> macro_cases hs into s <;> contradiction

#print axioms fWordOddShapeNeedsAThreeOrBFold
theorem fWordBuriedOddNeedsBWord {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hw : MacroPrefixAvoids n FUnpairedOddKeyWriter)
    (hm : s.mode=.mFL) (x : TokL × Nat) (j : Nat) (T : List (TokL × Nat))
    (hl : s.L=(.O,0)::x::(.O,j)::T) (hx : x=(.W,0) ∨ x=(.Z,0))
    (hj : j%2=0) (hb : LeftKeyBase T) (hW : WTop s.R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ BOddWordRawKey p := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hpre : NoAShortObstructionBefore i := fun z hz u hu => ho z (by omega) u hu
    have old := oddLeftKeyScopeBeforeUnpairedWriter hp canonical guarded hpre (fun z hz u hu => hw z (by omega) u hu)
    have hv := (canonical _ hre).2
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨d,hd⟩ := aWriteWordFromAtLeastThree _ _ hv hW
      change L=_ at hl
      have ha := oddABuriedForcesRightOne ⟨.mAR,L,_⟩ rfl x j T hl hx hj hb old
      obtain ⟨U,hU⟩ := ha
      have he := (Prod.mk.inj (List.cons.inj hU).1).2
      omega
    | mBR =>
      cases old with
      | none _ hN =>
        macro_cases hs into s <;> try contradiction
        have hL := pushOL1SingleExposes _ _ hl
        have hZ : ¬HasOddLeftKey (x::(.O,j)::T) := by
          rw [←hL]
          exact leftOddPushZero _ _ hN
        exact (hZ (Or.inr (Or.inl ⟨hj,hb⟩))).elim
      | bHead c L Q hc hQ hN =>
        simp [stepMacro] at hs
        subst s
        cases hm
      | bWordHead c L d Q hc hQ hN =>
        exact ⟨i,_,rfl,hp,rfl,⟨d,Q,rfl⟩,c,L,rfl,hc,hQ⟩
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨k,U,hU,hk⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
      change L=_ at hU
      subst L
      rcases hk with rfl | rfl <;> macro_cases hs into s <;> contradiction

private theorem fOOneEvenKeySuccessorNeedsOdd (T : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (j : Nat) (L : List (TokL × Nat)) (hj : j%2=1) (hb : LeftKeyBase L)
    (hl : s.L=(.O,j)::L)
    (hs : stepMacro ⟨.mFL,(.O,0)::T,R⟩=some s) : HasOddLeftKey ((.O,0)::T) := by
  have auxW (e : Nat) (Q : List (TokL × Nat))
      (he : pushOL 3 (tailWL e Q)=(.O,j)::L) :
      HasOddLeftKey ((.W,e)::Q) := by
    apply Classical.byContradiction
    intro hn
    exact leftOddTailW _ _ (leftOddTail _ _ hn) (oddBeforeEvenPush 3 j _ L (by decide) hj hb he)
  have auxZ (e : Nat) (Q : List (TokL × Nat))
      (he : pushOL 1 (tailZL e Q)=(.O,j)::L) :
      HasOddLeftKey ((.Z,e)::Q) := by
    apply Classical.byContradiction
    intro hn
    exact leftOddTailZ _ _ (leftOddTail _ _ hn) (oddBeforeEvenPush 1 j _ L (by decide) hj hb he)
  macro_cases hs into s <;> try contradiction
  all_goals first
    | (simp at hl; omega)
    | exact Or.inr (auxW _ _ hl)
    | exact Or.inr (auxZ _ _ hl)

theorem bFoldShapeNeedsEarlierBWord {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hw : MacroPrefixAvoids n FUnpairedOddKeyWriter)
    (hB : BFoldBeforeOddKeyWriter s) :
    ∃ i p, i+2=n ∧ MacroAt i p ∧ BOddWordRawKey p := by
  obtain ⟨hm,⟨d,R,hr⟩,hL⟩ := hB
  obtain ⟨i,T,hi,hF⟩ := bRightOneWordOneNeedsF h canonical guarded ho hm d R hr
  have hs := macroAtStepTo hF (hi.symm ▸ h)
  rcases hL with hb | ⟨j,L,hl,hj,hb⟩
  · macro_cases hs into s <;> try contradiction
    all_goals first
      | (simp [LeftKeyBase] at hb;done)
      | (obtain ⟨d,Q,hQ⟩ := oPushPositive 0 _; rw [hQ] at hb; exact hb.elim)
      | (obtain ⟨d,Q,hQ⟩ := oPushPositive 2 _; rw [hQ] at hb; exact hb.elim)
  · have hK := fOOneEvenKeySuccessorNeedsOdd T ((.W,0)::(.O,d)::R) s j L hj hb hl hs
    have hpre : NoAShortObstructionBefore i := fun z hz u hu => ho z (by omega) u hu
    have old := oddLeftKeyScopeBeforeUnpairedWriter hF canonical guarded hpre (fun z hz u hu => hw z (by omega) u hu)
    cases old with
    | none _ hN => exact (hN hK).elim
    | fHead c U R' hc hU hN =>
      obtain ⟨w,W,rfl⟩ := leftKeyBaseShape _ hU
      simp [stepMacro] at hs
      subst s
      have h' : (2 : Nat)=j := (Prod.mk.inj (List.cons.inj hl).1).2
      omega
    | fBuried x c U R' hx hc hU hN =>
      obtain ⟨m,p,hm,hp,hP⟩ := fWordBuriedOddNeedsBWord hF canonical guarded hpre
        (fun z hz u hu => hw z (by omega) u hu) rfl x c _ rfl hx hc hU ⟨0,_,rfl⟩
      exact ⟨m,p,by omega,hp,hP⟩

#print axioms fWordBuriedOddNeedsBWord
#print axioms bFoldShapeNeedsEarlierBWord
private theorem firstOddWordBThrough (i : Nat)
    (h : ∃ p, MacroAt i p ∧ BOddWordRawKey p) :
    ∃ m p, m≤i ∧ MacroAt m p ∧ BOddWordRawKey p ∧ MacroPrefixAvoids m BOddWordRawKey := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hpre : MacroPrefixAvoids i BOddWordRawKey
    · obtain ⟨p,hp,hB⟩ := h
      exact ⟨i,p,by omega,hp,hB,hpre⟩
    · have h' : ∃ j < i, ∃ p, MacroAt j p ∧ BOddWordRawKey p := by
        apply Classical.byContradiction
        intro hn
        exact hpre (fun j hj p hp h' => hn ⟨j,hj,p,hp,h'⟩)
      obtain ⟨j,hj,p,hp,hF⟩ := h'
      obtain ⟨m,u,hm,hu,hU,hmin⟩ := ih j hj ⟨p,hp,hF⟩
      exact ⟨m,u,by omega,hu,hU,hmin⟩

theorem bOddWordNeedsEarlierALongSelector {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hw : MacroPrefixAvoids n FUnpairedOddKeyWriter)
    (hB : BOddWordRawKey s) :
    ∃ i p, i<n ∧ MacroAt i p ∧ AThreeBeforeOddKeyWriter p := by
  obtain ⟨m,v,hm,hv,hB,hmin⟩ := firstOddWordBThrough n ⟨s,h,hB⟩
  obtain ⟨j,u,hj,hu,hF,hW,hL⟩ := bOddWordNeedsEarlierFWord hv canonical guarded
    (fun z hz q hq => ho z (by omega) q hq) (fun z hz q hq => hw z (by omega) q hq) hB
  obtain ⟨i,p,hi,hp,hA | hB⟩ := fWordOddShapeNeedsAThreeOrBFold hu canonical guarded
    (fun z hz q hq => ho z (by omega) q hq) hF hW hL
  · exact ⟨i,p,by omega,hp,hA⟩
  · obtain ⟨k,w,hk,hw',hB⟩ := bFoldShapeNeedsEarlierBWord hp canonical guarded
      (fun z hz q hq => ho z (by omega) q hq) (fun z hz q hq => hw z (by omega) q hq) hB
    exact (hmin k (by omega) w hw' hB).elim

#print axioms bOddWordNeedsEarlierALongSelector
def AWTwoBeforeLongSelector (s : Config) : Prop :=
  s.mode=.mAR ∧ (∃ w L, s.L=(.O,0)::(.Z,0)::(.W,w)::L) ∧
    ∃ c R, s.R=(.W,1)::(.O,c+2)::R

private theorem aLongWordTailNeedsEvenSweep {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mAR) (k c : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.W,k)::L) (hr : s.R=(.O,c+2)::R) (hne : L≠[]) :
    ∃ i a d, i+1=n ∧ MacroAt i ⟨.mAR,(.O,0)::tailWL a L,(.W,d)::(.O,c+2)::R⟩ ∧
      d%2=1 ∧ k+1=a+(d+1) := by
  have hn : ¬WordLeft L := by
    intro hW
    obtain ⟨d,T,hT⟩ := hW
    have hv := (canonical _ (macroAtReach h)).1
    rw [hl,hT] at hv
    have hv' : validSideL ((.W,k)::(.W,d)::T)=true := by simpa [validSideL] using hv
    exact adjacentWordL k d T hv'
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hre canonical guarded
    have hzno := cNoZeroLeftFromRoot p hre canonical guarded
    have hAO := aAtLeastTwoHasRightOFromRoot p hre guarded
    have hAL := aLeftFromRoot p hre
    have hEW := eRightFromRoot p hre guarded
    have hRV := rightLanguageBeforeObstruction hp canonical guarded (fun j hj u hu => ho j (by omega) u hu)
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      rename_i _ j Rt hj
      obtain ⟨a,U,hU⟩ := hAL rfl
      cases a with
      | zero =>
        change T=(.O,0)::U at hU
        subst T
        have hn' : ¬ j%2=0 := by simpa using hj
        have hje : j%2=1 := by omega
        have hL := pushOL1SingleExposes _ _ hl
        change pushWL (2*(j/2)+1) (pushWL 1 U)=(.W,k)::L at hL
        rw [wordAddLoop _ _ hje] at hL
        obtain ⟨a,hsum,hU⟩ := pushMoreWordInverse (j+1) (k+1) U L (by omega) hL hn
        subst U
        dsimp only at hr
        subst Rt
        exact ⟨i,a,j,rfl,hp,hje,hsum⟩
      | succ a =>
        obtain ⟨d,U,hV⟩ := hAO rfl ⟨a,U,hU⟩
        cases hV
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr
           rw [hr] at hRV
           exact (bZThenLongOImpossible _ (c+1) _ _ hRV).elim)
        | (simp at hl; exact (hne hl.2).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hcno rfl ⟨_,_,rfl⟩).elim
        | exact (hzno rfl ⟨_,_,rfl⟩).elim
        | exact (pushOL3NotSingle _ _ hl).elim
        | (simp at hl)
    | mEL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact ((ePushOneOrZeroCannotLong _ _ (c+1) (hEW rfl)).1 hr).elim
        | exact ((ePushOneOrZeroCannotLong _ _ (c+1) (hEW rfl)).2 hr).elim
        | (obtain ⟨w,T,hT⟩ := hEW rfl
           change S = _ at hT
           subst S
           simp at hr)
    | mFL => macro_cases hs into s <;> contradiction

theorem aThreeOddSelectorNeedsWTwoLong {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (ha : AThreeBeforeOddKeyWriter s) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ AWTwoBeforeLongSelector p := by
  obtain ⟨hm,hL,c,R,hr⟩ := ha
  cases hsL : s.L with
  | nil => cases hsL ▸ hL
  | cons a T =>
    rw [hsL] at hL
    cases hL with
    | zeroThen U hb =>
      exact (aOneZTailNoLongRight h canonical guarded ho hm U 0 (c+1) R hsL hr).elim
    | twoWords w U =>
      obtain ⟨i,a,d,hi,hA,hd,hcount⟩ := aLongWordTailNeedsEvenSweep h canonical guarded ho hm 1 c _ R hsL hr (by simp)
      obtain rfl : a=0 := by omega
      obtain rfl : d=1 := by omega
      exact ⟨i,_,hi,hA,rfl,⟨w,U,rfl⟩,c,R,rfl⟩
    | wordEven j U hj hb =>
      obtain ⟨i,a,d,hi,hA,hd,hcount⟩ := aLongWordTailNeedsEvenSweep h canonical guarded ho hm 0 c _ R hsL hr (by simp)
      omega

#print axioms aThreeOddSelectorNeedsWTwoLong
theorem cNoResetClockNeedsLongSweepOrE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ (AWTwoBeforeLongSelector p ∨ CSweepTo ELongASelectorLeft p)) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) := by
  rcases cNoResetClockNeedsOddWordOrSweeps h canonical guarded ho hpair hwide hC hm k t b L R ht hl hr with
    ⟨i,p,hi,hp,⟨hB,hpre⟩ | he⟩ | hE
  · obtain ⟨j,u,hj,hu,hA⟩ := bOddWordNeedsEarlierALongSelector hp canonical guarded
      (fun z hz q hq => ho z (by omega) q hq) hpre hB
    obtain ⟨m,v,hm,hv,hW⟩ := aThreeOddSelectorNeedsWTwoLong hu canonical guarded
      (fun z hz q hq => ho z (by omega) q hq) hA
    exact Or.inl ⟨m,v,by omega,hv,Or.inl hW⟩
  · exact Or.inl ⟨i,p,hi,hp,Or.inr he⟩
  · exact Or.inr hE

#print axioms cNoResetClockNeedsLongSweepOrE
theorem bRightWordLeftTwoBeforeShort {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (d : Nat) (R : List (TokR × Nat)) (hr : s.R=(.W,d)::R) :
    ∃ T, s.L=(.O,1)::T := by
  have noLongLeft : ¬ThreeOrMore s.L := by
    rcases s with ⟨m,L,S⟩
    change m=.mBR at hm
    change S=_ at hr
    subst m S
    let u : Config := ⟨.mCL,L,pushOR 3 (tailWR d R)⟩
    have hu : MacroReach u := .next (macroAtReach h) rfl
    exact cNoLongLeftFromRoot u hu canonical guarded rfl
  cases h with
  | root => change []=_ at hr; cases hr
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | exact (ndRightPushOneNotWord _ _ _ hr).elim
        | (obtain ⟨j,T,hT,hj⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inl rfl)
           change L=_ at hT
           subst L
           rcases hj with rfl | rfl
           · exact ⟨_,rfl⟩
           · exact (noLongLeft ⟨_,_,rfl⟩).elim)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ndRightPushOneNotWord _ _ _ hr).elim
        | (obtain ⟨T,hT⟩ := twoAfterZero _ _; exact ⟨T,hT⟩)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      exact (ndRightPushOneNotWord _ _ _ hr).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨j,T,hT,hj⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
      change L=_ at hT
      subst L
      rcases hj with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 T S s rfl hs
        exact (ndRightPushOneNotWord _ _ _ (hproj.symm.trans hr)).elim
      · obtain ⟨_,hproj⟩ := fRightProj 2 T S s rfl hs
        exact (ndRightPushOneNotWord _ _ _ (hproj.symm.trans hr)).elim

def SmallRightOnes : List (TokR × Nat) → Prop
  | [] => True
  | (t,j)::R => (t≠.O ∨ j≤1) ∧ SmallRightOnes R

def BRightWOneOTwo (s : Config) : Prop :=
  s.mode=.mBR ∧ ∃ R, s.R=(.W,0)::(.O,1)::R

inductive RightThreeScope : Config → Prop
  | small (s : Config) : SmallRightOnes s.R → RightThreeScope s
  | inB (L R) : SmallRightOnes R → RightThreeScope ⟨.mBR,L,(.O,2)::R⟩
  | inC (L R) : SmallRightOnes R → RightThreeScope ⟨.mCL,(.O,1)::L,(.O,2)::R⟩

private theorem sRO (j : Nat) (R : List (TokR × Nat)) (hj : j≤1)
    (h : SmallRightOnes R) : SmallRightOnes ((.O,j)::R) := ⟨Or.inr hj,h⟩
private theorem sRZ (j : Nat) (R : List (TokR × Nat))
    (h : SmallRightOnes R) : SmallRightOnes ((.Z,j)::R) := ⟨Or.inl (by decide),h⟩
private theorem sRW (j : Nat) (R : List (TokR × Nat))
    (h : SmallRightOnes R) : SmallRightOnes ((.W,j)::R) := ⟨Or.inl (by decide),h⟩
private theorem sRnil : SmallRightOnes [] := trivial
private theorem sRsingle : SmallRightOnes [(.O,0)] := sRO 0 [] (by decide) sRnil
private theorem sRtail (a : TokR × Nat) (R : List (TokR × Nat))
    (h : SmallRightOnes (a::R)) : SmallRightOnes R := h.2
private theorem sRNoOAfter (R : List (TokR × Nat)) (h : startsOR R=false) :
    ∀ q T, R≠(.O,q)::T := by intro q T he; rw [he] at h; cases h
private theorem sRnotO2ZR (z : Nat) (R : List (TokR × Nat))
    (hv : validSideR ((.Z,z)::R)=true) : ∀ T, R≠(.O,1)::T := by
  intro T he; subst R; simp [validSideR] at hv

private theorem sRtailW (e : Nat) (R : List (TokR × Nat)) (h : SmallRightOnes R) :
    SmallRightOnes (tailWR e R) := by
  cases e with
  | zero => exact h
  | succ e => exact sRW _ _ h

private theorem sRtailZ (e : Nat) (R : List (TokR × Nat)) (h : SmallRightOnes R) :
    SmallRightOnes (tailZR e R) := by
  cases e with
  | zero => exact h
  | succ e => exact sRZ _ _ h

private theorem sRpushW (e : Nat) (R : List (TokR × Nat)) (h : SmallRightOnes R) :
    SmallRightOnes (pushWR e R) := by
  cases e with
  | zero => exact h
  | succ e =>
    rcases R with _ | ⟨⟨t,d⟩,R⟩
    · exact sRW _ _ h
    cases t with
    | O => exact sRW _ _ h
    | Z => exact sRW _ _ h
    | W => exact sRW _ _ (sRtail _ _ h)

private theorem sRpushOneOrThree (R : List (TokR × Nat)) (h : SmallRightOnes R) :
    SmallRightOnes (pushOR 1 R) ∨ ∃ T, R=(.O,1)::T ∧ SmallRightOnes T := by
  rcases R with _ | ⟨⟨t,d⟩,R⟩
  · exact Or.inl sRsingle
  cases t with
  | W => exact Or.inl (sRO 0 _ (by decide) h)
  | Z => exact Or.inl (sRO 0 _ (by decide) h)
  | O =>
    rcases d with _ | _ | d
    · exact Or.inl (sRO 1 _ (by decide) (sRtail _ _ h))
    · exact Or.inr ⟨R,rfl,h.2⟩
    · simp [SmallRightOnes] at h

private theorem sRpushOne (R : List (TokR × Nat)) (h : SmallRightOnes R)
    (hn : ∀ T, R≠(.O,1)::T) : SmallRightOnes (pushOR 1 R) := by
  rcases sRpushOneOrThree R h with h | ⟨T,he,_⟩
  · exact h
  · exact (hn T he).elim

private theorem sRpushOneAfterZ (z e : Nat) (R : List (TokR × Nat))
    (hv : validSideR ((.Z,z)::R)=true) (h : SmallRightOnes R) :
    SmallRightOnes (pushOR 1 (tailZR e R)) := by
  cases e with
  | zero => exact sRpushOne R h (sRnotO2ZR z R hv)
  | succ e => exact sRO 0 _ (by decide) (sRZ _ _ h)

private theorem sRpushOneThenZero (R : List (TokR × Nat)) (h : SmallRightOnes R) :
    SmallRightOnes (pushZ1R (pushOR 1 R)) := by
  rcases R with _ | ⟨⟨t,d⟩,R⟩
  · exact sRZ _ _ (sRO 0 _ (by decide) h)
  cases t with
  | Z => exact sRZ _ _ (sRO 0 _ (by decide) h)
  | W => exact sRZ _ _ (sRO 0 _ (by decide) h)
  | O =>
    rcases d with _ | _ | d
    · exact sRpushW 1 _ h.2
    · exact sRW _ _ (sRO 0 _ (by decide) h.2)
    · simp [SmallRightOnes] at h

private theorem sRpushZero (R : List (TokR × Nat)) (h : SmallRightOnes R) :
    SmallRightOnes (pushZ1R R) := by
  rcases R with _ | ⟨⟨t,d⟩,R⟩
  · exact h
  cases t with
  | Z => exact sRZ _ _ h.2
  | W => exact sRZ _ _ h
  | O =>
    rcases d with _ | _ | d
    · exact sRZ _ _ h
    · exact sRpushW 1 _ h.2
    · simp [SmallRightOnes] at h

private theorem sRtoBPushOne (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : SmallRightOnes R) : RightThreeScope ⟨.mBR,L,pushOR 1 R⟩ := by
  rcases sRpushOneOrThree R h with h | ⟨T,rfl,hT⟩
  · exact .small _ h
  · exact .inB _ _ hT

#print axioms bRightWordLeftTwoBeforeShort
private theorem sRAReadOZero (d : Nat) (R : List (TokR × Nat)) (hd : d≤1)
    (h : SmallRightOnes R) : SmallRightOnes (pushZ1R (tailOR d R)) := by
  rcases d with _ | _ | d
  · exact sRpushZero R h
  · exact sRpushZero _ (sRO 0 _ (by decide) h)
  · omega

private theorem sRAStep (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hv : validSideR R=true) (h : SmallRightOnes R)
    (hs : stepMacro ⟨.mAR,L,R⟩=some s) : RightThreeScope s := by
  macro_cases hs into s
  all_goals first
    | exact .small _ sRnil
    | exact .small _ (sRtail _ _ h)
    | exact .small _ (sRpushOneAfterZ _ _ _ hv (sRtail _ _ h))
    | exact .small _ (sRAReadOZero _ _ (h.1.elim (fun h => False.elim (h rfl)) id) h.2)
    | exact sRtoBPushOne _ _ (sRtail _ _ h)

private theorem sRBReadO (L : List (TokL × Nat)) (c : Nat) (R : List (TokR × Nat)) (s : Config)
    (hv : validSideR R=true) (h : SmallRightOnes R)
    (hs : stepMacro ⟨.mBR,L,(.O,c)::R⟩=some s) : RightThreeScope s := by
  macro_cases hs into s <;> try contradiction
  all_goals first
    | exact .small _ sRnil
    | exact .small _ (sRtail _ _ h)
    | exact .small _ (sRpushOneAfterZ _ _ _ hv (sRtail _ _ h))
    | exact .small _ (sRpushOneThenZero _ (sRtailW _ _ (sRtail _ _ h)))
    | exact sRtoBPushOne _ _ (sRtail _ _ h)

private theorem sRBReadW (L : List (TokL × Nat)) (e : Nat) (R : List (TokR × Nat)) (s : Config)
    (hl : ∃ T, L=(.O,1)::T) (hv : validSideR ((.W,e)::R)=true)
    (h : SmallRightOnes R) (hn : ¬HasRightWordOne ((.W,e)::R))
    (hB : ¬BRightWOneOTwo ⟨.mBR,L,(.W,e)::R⟩)
    (hs : stepMacro ⟨.mBR,L,(.W,e)::R⟩=some s) : RightThreeScope s := by
  obtain ⟨T,rfl⟩ := hl
  simp [stepMacro] at hs
  subst s
  cases e with
  | succ e => exact .inC _ _ (sRW _ _ h)
  | zero =>
    rcases R with _ | ⟨⟨t,d⟩,R⟩
    · exact .inC _ _ h
    cases t with
    | W => exact (adjacentWordR 0 d R hv).elim
    | Z => exact .inC _ _ h
    | O =>
      rcases d with _ | _ | d
      · exact (hn (Or.inl trivial)).elim
      · exact (hB ⟨rfl,R,rfl⟩).elim
      · simp [SmallRightOnes] at h

private theorem sRAssumeCLOne (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hc : ¬ThreeOrMore L) (h : SmallRightOnes R)
    (hs : stepMacro ⟨.mCL,L,(.O,0)::R⟩=some s) : RightThreeScope s := by
  macro_cases hs into s
  all_goals first
    | exact .small _ (sRO 0 _ (by decide) h)
    | exact .small _ (sRO 1 _ (by decide) h)
    | exact .small _ (sRpushW 1 _ h)
    | exact (hc ⟨_,_,rfl⟩).elim

private theorem sRCLThree (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (h : SmallRightOnes R)
    (hs : stepMacro ⟨.mCL,(.O,1)::L,(.O,2)::R⟩=some s) : RightThreeScope s := by
  simp [stepMacro] at hs
  subst s
  exact .small _ (sRW _ _ (sRO 1 _ (by decide) h))

private theorem sREStep (L : List (TokL × Nat)) (d : Nat) (R : List (TokR × Nat)) (s : Config)
    (h : SmallRightOnes R) (hs : stepMacro ⟨.mEL,L,(.W,d)::R⟩=some s) : RightThreeScope s := by
  have hw := sRW d R h
  have hz := sRZ 0 _ hw
  macro_cases hs into s
  all_goals first
    | exact .small _ hw
    | exact .small _ (sRO 0 _ (by decide) hw)
    | exact .small _ (sRO 0 _ (by decide) hz)
    | exact .small _ (sRW _ _ h)
    | exact .small _ (sRW _ _ hz)

private theorem sRFStep (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hS : ShortLeftHead ⟨.mFL,L,R⟩) (hn : startsOR R=false) (h : SmallRightOnes R)
    (hs : stepMacro ⟨.mFL,L,R⟩=some s) : RightThreeScope s := by
  obtain ⟨j,T,hT,hj⟩ := hS
  change L=_ at hT
  subst L
  rcases hj with rfl | rfl
  · obtain ⟨_,hr⟩ := fRightProj 0 T R s rfl hs
    apply RightThreeScope.small
    rw [hr]
    exact sRpushOne _ h (sRNoOAfter R hn 1)
  · obtain ⟨_,hr⟩ := fRightProj 2 T R s rfl hs
    change s.R=pushOR 1 (push01PairsR 1 R) at hr
    rw [fPairWrite _ hn] at hr
    apply RightThreeScope.small
    rw [hr]
    exact sRO 0 _ (by decide) (sRZ 0 _ (sRO 0 _ (by decide) h))

#print axioms sRAStep
#print axioms sRBReadO
theorem rightThreeScopeBeforeWOneTwo {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hB : MacroPrefixAvoids n BRightWOneOTwo) : RightThreeScope s := by
  induction h with
  | root => exact .small _ sRnil
  | @next k p s hp hs ih =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hv := (canonical _ hre).2
    have hpre : NoAShortObstructionBefore k := fun i hi u hu => ho i (by omega) u hu
    have old := ih hpre (fun i hi u hu => hB i (by omega) u hu)
    have hwordOne := rightWordOneScopeBeforeShort hp canonical guarded hpre
    have hb := hB k (by omega) p hp
    have hS (hm : p.mode=.mAR ∨ p.mode=.mFL) :=
      shortAFBeforeObstruction hp canonical guarded hpre hm
    have hC := cNoLongLeftFromRoot p hre canonical guarded
    have hCZ (hm : p.mode=.mCL) (R : List (TokR × Nat)) :=
      fun hr => cNoRightTwoBeforeShortObstruction hp canonical guarded hpre hm R hr
    have hE := eRightFromRoot p hre guarded
    have hBZ := bRootRightNotZero p hre canonical
    cases old with
    | inB L R hh => exact sRBReadO L 2 R s (rightClockValidTail _ _ hv) hh hs
    | inC L R hh => exact sRCLThree L R s hh hs
    | small p hh =>
      rcases p with ⟨m,L,R⟩
      cases m with
      | mAR => exact sRAStep L R s hv hh hs
      | mBR =>
        rcases R with _ | ⟨⟨t,d⟩,R⟩
        · simp [stepMacro] at hs
          subst s
          exact .small _ sRsingle
        cases t with
        | Z => exact (hBZ rfl ⟨d,R,rfl⟩).elim
        | O => exact sRBReadO L d R s (rightClockValidTail _ _ hv) hh.2 hs
        | W =>
          have hl := bRightWordLeftTwoBeforeShort hp canonical guarded hpre rfl d R rfl
          have hnone : ¬HasRightWordOne ((.W,d)::R) := by
            cases hwordOne with
            | none _ hN => exact hN
          exact sRBReadW L d R s hl hv hh.2 hnone hb hs
      | mCL =>
        obtain ⟨d,T,hT⟩ := cGuardRightO L R hg
        change R=_ at hT
        subst R
        have hdc : d≤1 := hh.1.elim (fun h => False.elim (h rfl)) id
        have hd : d=0 := by
          have hd' : d≠1 := fun hd => hCZ rfl T (by simp [hd])
          omega
        subst d
        exact sRAssumeCLOne _ _ _ (hC rfl) hh.2 hs
      | mEL =>
        obtain ⟨d,T,hT⟩ := hE rfl
        change R=_ at hT
        subst R
        exact sREStep L d T s hh.2 hs
      | mFL => exact sRFStep L R s (hS (Or.inr rfl)) (fNoORightForKey _ _ hg) hh hs

theorem aBuriedLongRightNeedsEarlierBWOneTwo {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mAR) (c d : Nat) (R : List (TokR × Nat)) (hr : s.R=(.W,d)::(.O,c+2)::R) :
    ∃ i p, i<n ∧ MacroAt i p ∧ BRightWOneOTwo p := by
  apply Classical.byContradiction
  intro hn
  have hb : MacroPrefixAvoids n BRightWOneOTwo := fun i hi p hp hp' => hn ⟨i,p,hi,hp,hp'⟩
  cases rightThreeScopeBeforeWOneTwo h canonical guarded ho hb with
  | inB => cases hm
  | inC => cases hm
  | small _ hS =>
    rw [hr] at hS
    have h' : c+2≤1 := hS.2.1.elim (fun h => False.elim (h rfl)) id
    omega

#print axioms rightThreeScopeBeforeWOneTwo
#print axioms aBuriedLongRightNeedsEarlierBWOneTwo
/-- Material after the zero run in the right key. Counts are stored minus one. -/
def RightQTwoBase : List (TokR × Nat) → Prop
  | (.W,0)::(.O,1)::_ => True
  | _ => False

def RightQTwoAtHead : List (TokR × Nat) → Prop
  | (.Z,_)::R => RightQTwoBase R
  | _ => False

def HasRightQTwo : List (TokR × Nat) → Prop
  | [] => False
  | a::R => RightQTwoAtHead (a::R) ∨ HasRightQTwo R

def ALongQTwoWriter (s : Config) : Prop :=
  s.mode=.mAR ∧ (∃ L, s.L=(.O,2)::L) ∧ ∃ R, s.R=(.O,0)::R ∧ RightQTwoBase R

inductive RightQTwoScope : Config → Prop
  | none (s : Config) : ¬ HasRightQTwo s.R → RightQTwoScope s
  | fHead (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      RightQTwoBase R → ¬HasRightQTwo R → RightQTwoScope ⟨.mFL,(.O,0)::L,(.Z,0)::R⟩
  | bHead (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      RightQTwoBase R → ¬HasRightQTwo R → RightQTwoScope ⟨.mBR,L,(.O,0)::(.Z,0)::R⟩

private theorem rightQTwoTail (a : TokR × Nat) (R : List (TokR × Nat))
    (h : ¬HasRightQTwo (a::R)) : ¬HasRightQTwo R :=
  fun hr => h (Or.inr hr)

private theorem rightQTwoNoO (d : Nat) (R : List (TokR × Nat)) :
    ¬HasRightQTwo ((.O,d)::R) ↔ ¬HasRightQTwo R := by
  simp [HasRightQTwo,RightQTwoAtHead]

private theorem rightQTwoNoW (d : Nat) (R : List (TokR × Nat)) :
    ¬HasRightQTwo ((.W,d)::R) ↔ ¬HasRightQTwo R := by
  simp [HasRightQTwo,RightQTwoAtHead]

private theorem rightQTwoNoZ (d : Nat) (R : List (TokR × Nat)) :
    ¬HasRightQTwo ((.Z,d)::R) ↔ ¬RightQTwoBase R ∧ ¬HasRightQTwo R := by
  simp [HasRightQTwo,RightQTwoAtHead]

private theorem rightQTwoPushO (k : Nat) (R : List (TokR × Nat))
    (h : ¬HasRightQTwo R) : ¬HasRightQTwo (pushOR k R) := by
  cases k with
  | zero => exact h
  | succ k =>
    rcases R with _ | ⟨⟨t,d⟩,R⟩
    · simp [pushOR,HasRightQTwo,RightQTwoAtHead]
    cases t with
    | O => exact (rightQTwoNoO _ _).mpr (rightQTwoTail _ _ h)
    | Z => exact (rightQTwoNoO _ _).mpr h
    | W => exact (rightQTwoNoO _ _).mpr h

private theorem rightQTwoPushW (k : Nat) (R : List (TokR × Nat))
    (h : ¬HasRightQTwo R) : ¬HasRightQTwo (pushWR k R) := by
  cases k with
  | zero => exact h
  | succ k =>
    rcases R with _ | ⟨⟨t,d⟩,R⟩
    · simp [pushWR,HasRightQTwo,RightQTwoAtHead]
    cases t with
    | O => exact (rightQTwoNoW _ _).mpr h
    | Z => exact (rightQTwoNoW _ _).mpr h
    | W => exact (rightQTwoNoW _ _).mpr (rightQTwoTail _ _ h)

private theorem rightQTwoTailW (e : Nat) (R : List (TokR × Nat))
    (h : ¬HasRightQTwo ((.W,e)::R)) : ¬HasRightQTwo (tailWR e R) := by
  have hn := rightQTwoTail _ _ h
  cases e with
  | zero => exact hn
  | succ e => exact (rightQTwoNoW _ _).mpr hn

private theorem rightQTwoTailZ (e k : Nat) (R : List (TokR × Nat))
    (h : ¬HasRightQTwo ((.Z,k)::R)) : ¬HasRightQTwo (tailZR e R) := by
  have hn := (rightQTwoNoZ _ _).mp h
  cases e with
  | zero => exact hn.2
  | succ e => exact (rightQTwoNoZ _ _).mpr hn

private theorem rightQTwoPushZOnO (c : Nat) (R : List (TokR × Nat))
    (h : ¬HasRightQTwo R) : ¬HasRightQTwo (pushZ1R ((.O,c)::R)) := by
  rcases c with _ | _ | c
  · exact (rightQTwoNoZ _ _).mpr ⟨by simp [RightQTwoBase],(rightQTwoNoO _ _).mpr h⟩
  · exact rightQTwoPushW 1 _ h
  · exact (rightQTwoNoW _ _).mpr ((rightQTwoNoO _ _).mpr h)

private theorem rightQTwoPushZAfterOne (k : Nat) (R : List (TokR × Nat))
    (h : ¬HasRightQTwo R) : ¬HasRightQTwo (pushZ1R (pushOR (k+1) R)) := by
  rcases R with _ | ⟨⟨t,d⟩,R⟩
  · exact rightQTwoPushZOnO _ _ h
  cases t with
  | O => exact rightQTwoPushZOnO _ _ (rightQTwoTail _ _ h)
  | Z => exact rightQTwoPushZOnO _ _ h
  | W => exact rightQTwoPushZOnO _ _ h

private theorem rightQTwoPushZ (R : List (TokR × Nat))
    (h : ¬HasRightQTwo R) (hk : ¬RightQTwoBase R) : ¬HasRightQTwo (pushZ1R R) := by
  rcases R with _ | ⟨⟨t,d⟩,R⟩
  · exact h
  cases t with
  | O => exact rightQTwoPushZOnO _ _ (rightQTwoTail _ _ h)
  | Z => exact (rightQTwoNoZ _ _).mpr ((rightQTwoNoZ _ _).mp h)
  | W => exact (rightQTwoNoZ _ _).mpr ⟨hk,h⟩

private theorem rightQTwoNoInBaseShape (R : List (TokR × Nat)) (h : RightQTwoBase R) :
    ∃ T, R=(.W,0)::(.O,1)::T := by
  unfold RightQTwoBase at h
  split at h
  · exact ⟨_,rfl⟩
  · exact h.elim

private theorem aWriteRightQTwoStep (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hL : ShortLeftHead ⟨.mAR,L,(.O,d)::R⟩)
    (hN : ¬ALongQTwoWriter ⟨.mAR,L,(.O,d)::R⟩)
    (h : ¬HasRightQTwo ((.O,d)::R)) :
    RightQTwoScope ⟨.mFL,L,pushZ1R (tailOR d R)⟩ := by
  have hn := rightQTwoTail _ _ h
  cases d with
  | succ d => exact .none _ (rightQTwoPushZOnO _ _ hn)
  | zero =>
    by_cases hk : RightQTwoBase R
    · obtain ⟨k,T,hT,hk'⟩ := hL
      change L=_ at hT
      subst L
      rcases hk' with rfl | rfl
      · obtain ⟨U,rfl⟩ := rightQTwoNoInBaseShape _ hk
        exact .fHead _ _ hk hn
      · exact (hN ⟨rfl,⟨T,rfl⟩,R,rfl,hk⟩).elim
    · exact .none _ (rightQTwoPushZ _ hn hk)

#print axioms aWriteRightQTwoStep
private theorem qTwoScopeConsumeB (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (h : ¬HasRightQTwo R) (hs : stepMacro ⟨.mBR,L,(.O,0)::(.Z,0)::R⟩=some s) : RightQTwoScope s := by
  simp only [stepMacro,Option.some.injEq] at hs
  subst s
  exact .none _ h

private theorem qTwoScopeConsumeF (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hb : RightQTwoBase R) (h : ¬HasRightQTwo R)
    (hs : stepMacro ⟨.mFL,(.O,0)::L,(.Z,0)::R⟩ = some s) : RightQTwoScope s := by
  obtain ⟨hm,hr⟩ := fRightProj 0 L ((.Z,0)::R) s rfl hs
  rcases s with ⟨m,T,S⟩
  change m=.mBR at hm
  change S=(.O,0)::(.Z,0)::R at hr
  subst m S
  exact .bHead _ _ hb h

private theorem fKeepsAbsentQTwo (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hS : ShortLeftHead ⟨.mFL,L,R⟩) (hO : startsOR R=false) (hK : ¬HasRightQTwo R)
    (hs : stepMacro ⟨.mFL,L,R⟩=some s) : RightQTwoScope s := by
  obtain ⟨k,T,hT,hk⟩ := hS
  change L=_ at hT
  subst L
  rcases hk with rfl | rfl
  · obtain ⟨_,hr⟩ := fRightProj 0 T R s rfl hs
    apply RightQTwoScope.none
    rw [hr]
    exact rightQTwoPushO _ _ hK
  · obtain ⟨_,hr⟩ := fRightProj 2 T R s rfl hs
    change s.R=pushOR 1 (push01PairsR 1 R) at hr
    rw [fPairWrite _ hO] at hr
    apply RightQTwoScope.none
    rw [hr]
    exact (rightQTwoNoO _ _).mpr ((rightQTwoNoZ _ _).mpr
      ⟨by simp [RightQTwoBase],(rightQTwoNoO _ _).mpr hK⟩)

private theorem cWriteRightPreservesNoQTwo (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hC : ¬ ThreeOrMore L) (hK : ¬HasRightQTwo R)
    (hs : stepMacro ⟨.mCL,L,R⟩=some s) : RightQTwoScope s := by
  macro_cases hs into s
  all_goals first
    | exact .none _ hK
    | exact .none _ (rightQTwoPushO 1 _ hK)
    | exact .none _ (rightQTwoPushZAfterOne 0 _ hK)
    | exact (hC ⟨_,_,rfl⟩).elim

private theorem aWriteRightPreservesQTwoScope (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hS : ShortLeftHead ⟨.mAR,L,R⟩) (hN : ¬ALongQTwoWriter ⟨.mAR,L,R⟩)
    (hK : ¬HasRightQTwo R) (hs : stepMacro ⟨.mAR,L,R⟩=some s) : RightQTwoScope s := by
  macro_cases hs into s
  all_goals first
    | exact aWriteRightQTwoStep _ _ _ hS hN hK
    | (apply RightQTwoScope.none
       dsimp only
       first
         | exact rightQTwoTail _ _ hK
         | exact rightQTwoPushO 1 _ (rightQTwoTailZ _ _ _ hK)
         | exact rightQTwoPushO 1 _ (rightQTwoTail _ _ hK)
         | simp [HasRightQTwo])

private theorem bWriteRightPreservesNoQTwo (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hK : ¬HasRightQTwo R) (hs : stepMacro ⟨.mBR,L,R⟩=some s) : RightQTwoScope s := by
  macro_cases hs into s
  all_goals
    apply RightQTwoScope.none
    dsimp only
    first
      | exact rightQTwoPushO 1 _ (rightQTwoTailZ _ _ _ hK)
      | exact rightQTwoPushO 3 _ (rightQTwoTailW _ _ hK)
      | exact rightQTwoTail _ _ (rightQTwoTail _ _ hK)
      | exact rightQTwoPushO 1 _ (rightQTwoTailZ _ _ _ (rightQTwoTail _ _ hK))
      | exact rightQTwoPushO 1 _ (rightQTwoTail _ _ (rightQTwoTail _ _ hK))
      | exact rightQTwoPushZAfterOne 0 _ (rightQTwoTailW _ _ (rightQTwoTail _ _ hK))
      | simp [HasRightQTwo,RightQTwoAtHead]

def ERightQTwoConflict (s : Config) : Prop :=
  s.mode=.mEL ∧ (∃ L, s.L=(.O,0)::L) ∧ RightQTwoBase s.R

private theorem eWriteRightPreservesNoQTwo (L : List (TokL × Nat)) (R : List (TokR × Nat)) (s : Config)
    (hN : ¬ERightQTwoConflict ⟨.mEL,L,R⟩)
    (hK : ¬HasRightQTwo R) (hs : stepMacro ⟨.mEL,L,R⟩=some s) : RightQTwoScope s := by
  macro_cases hs into s
  all_goals
    apply RightQTwoScope.none
    dsimp only
    first
      | exact hK
      | exact rightQTwoPushO 1 _ hK
      | exact rightQTwoPushW _ R hK
      | exact rightQTwoPushO 1 _ (rightQTwoPushZ R hK (fun h => hN ⟨rfl,⟨_,rfl⟩,h⟩))
      | exact rightQTwoPushW _ (pushZ1R R) (rightQTwoPushZ R hK (fun h => hN ⟨rfl,⟨_,rfl⟩,h⟩))

#print axioms eWriteRightPreservesNoQTwo
private theorem eRightQTwoConflictImpossible {i : Nat} {s : Config} (h : MacroAt i s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true) :
    ¬ERightQTwoConflict s := by
  rintro ⟨hm,⟨L,hL⟩,hK⟩
  obtain ⟨R,hR⟩ := rightQTwoNoInBaseShape _ hK
  obtain ⟨_,_,_,_,_,_,_,hsum⟩ := eNonresetOHeadNeedsBareWord h canonical guarded hm 0 0 1 L R hL hR
  omega

theorem rightQTwoScopeBeforeLongWriter {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hA : MacroPrefixAvoids n ALongQTwoWriter) :
    RightQTwoScope s := by
  induction h with
  | root => exact .none _ (by simp [macroRoot,HasRightQTwo])
  | @next k p s hp hs ih =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hok : NoAShortObstructionBefore k := fun j hj u hu => ho j (by omega) u hu
    have old := ih hok (fun j hj u hu => hA j (by omega) u hu)
    cases old with
    | fHead L R hB hK => exact qTwoScopeConsumeF L R s hB hK hs
    | bHead L R hB hK => exact qTwoScopeConsumeB L R s hK hs
    | none p hK =>
      have hF (hm : p.mode=.mAR ∨ p.mode=.mFL) :=
        shortAFBeforeObstruction hp canonical guarded hok hm
      have hcl := cNoLongLeftFromRoot p hre canonical guarded
      have hel := eRightQTwoConflictImpossible hp canonical guarded
      have hal := hA k (by omega) p hp
      rcases p with ⟨m,L,R⟩
      cases m with
      | mAR => exact aWriteRightPreservesQTwoScope L R s (hF (Or.inl rfl)) hal hK hs
      | mBR => exact bWriteRightPreservesNoQTwo L R s hK hs
      | mCL => exact cWriteRightPreservesNoQTwo L R s (hcl rfl) hK hs
      | mEL => exact eWriteRightPreservesNoQTwo L R s hel hK hs
      | mFL => exact fKeepsAbsentQTwo L R s (hF (Or.inr rfl)) (fNoORightForKey _ _ hg) hK hs

theorem aCannotRightQTwoUnderScope (s : Config) (hm : s.mode=.mAR) (h : RightQTwoScope s) :
    ¬HasRightQTwo s.R := by
  cases h with
  | none _ hn => exact hn
  | fHead => cases hm
  | bHead => cases hm

theorem bWOneTwoNeedsEarlierALongQTwo {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hB : BRightWOneOTwo s) :
    ∃ i p, i<n ∧ MacroAt i p ∧ ALongQTwoWriter p := by
  apply Classical.byContradiction
  intro hn
  have ha : MacroPrefixAvoids n ALongQTwoWriter := fun i hi p hp hp' => hn ⟨i,p,hi,hp,hp'⟩
  obtain ⟨hm,R,hr⟩ := hB
  cases h with
  | root => change []=_ at hr; cases hr
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have old := rightQTwoScopeBeforeLongWriter hp canonical guarded hpre (fun j hj u hu => ha j (by omega) u hu)
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | exact (ndRightPushOneNotWord _ _ _ hr).elim
        | (dsimp only at hr
           rw [hr] at old
           cases old with
           | none _ hN => exact hN (Or.inl trivial))
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ndRightPushOneNotWord _ _ _ hr).elim
        | (dsimp only at hr
           rw [hr] at old
           cases old with
           | none _ hN => exact hN (Or.inr (Or.inl trivial)))
    | mCL =>
      macro_cases hs into s <;> try contradiction
      exact (ndRightPushOneNotWord _ _ _ hr).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨j,T,hT,hj⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
      change L=_ at hT
      subst L
      rcases hj with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 T S s rfl hs
        exact (ndRightPushOneNotWord _ _ _ (hproj.symm.trans hr)).elim
      · obtain ⟨_,hproj⟩ := fRightProj 2 T S s rfl hs
        exact (ndRightPushOneNotWord _ _ _ (hproj.symm.trans hr)).elim

theorem aLongQTwoNeedsEarlierCThree {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hA : ALongQTwoWriter s) :
    ∃ i k L R, i+3=n ∧ MacroAt i ⟨.mCL,(.O,1)::(.Z,0)::(.W,k)::L,(.O,2)::R⟩ := by
  obtain ⟨hm,⟨L,hL⟩,T,hT,hB⟩ := hA
  obtain ⟨R,rfl⟩ := rightQTwoNoInBaseShape T hB
  cases h with
  | root => cases hm
  | @next j p s hp hs =>
    have hre := macroAtReach hp
    obtain ⟨hc,⟨k,LL,hLL⟩,hRR⟩ := aLongKeyComesFromCWord p s L
      (fun hm => ⟨cNoZeroLeftFromRoot _ hre canonical guarded hm,cNoLongLeftFromRoot _ hre canonical guarded hm⟩)
      (canonical _ hre).1 hs hm hL
    obtain ⟨i,hi,hE⟩ := cWordWithWordRightNeedsBareE hp canonical guarded hc k 0 LL _ hLL (hRR.trans hT)
    have hz : ¬ZeroRight ((.O,1)::R) := by rintro ⟨_,_,he⟩; cases he
    obtain ⟨m,q,hm,hq,hc',hL',hR'⟩ := eSingletonWordNoResetNeedsC hE canonical guarded rfl _ _ hz rfl rfl
    have hqe := macroAtReach hq
    have hQ := cWOneORightInverse q.R R 1 (by
      have hh := guarded q hqe
      rw [hc'] at hh
      exact cGuardRightO _ _ hh) (canonical _ hqe).2 hR'
    rcases q with ⟨mode,Left,Right⟩
    change mode=.mCL at hc'
    change Left=_ at hL'
    change Right=_ at hQ
    subst mode Left Right
    exact ⟨m,k,LL,R,by omega,hq⟩

#print axioms bWOneTwoNeedsEarlierALongQTwo
#print axioms aLongQTwoNeedsEarlierCThree
set_option maxHeartbeats 2600000 in
theorem aOneZWordNoRightZ {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mAR) (k d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.Z,0)::(.W,k)::L) (hr : s.R=(.Z,d)::R) : False := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hv := (canonical _ hre).2
    have hC := cNoLongLeftFromRoot p hre canonical guarded
    have hCZ := cNoZeroLeftFromRoot p hre canonical guarded
    have hA := aLeftFromRoot p hre
    have hAO := aAtLeastTwoHasRightOFromRoot p hre guarded
    have hE := eRightFromRoot p hre guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨j,U,hU⟩ := hA rfl
      cases j with
      | zero =>
        change T=_ at hU
        subst T
        have aux (n : Nat) (T : List (TokL × Nat)) :
            pushOL 1 (pushWL (n+1) (pushWL 1 T)) ≠ (.O,0)::(.Z,0)::(.W,k)::L := by
          intro h
          obtain ⟨_,_,hQ⟩ := wLeftPositive n (pushWL 1 T)
          rw [hQ] at h
          cases h
        exact aux _ _ hl
      | succ j =>
        obtain ⟨c,U,hU'⟩ := hAO rfl ⟨j,U,hU⟩
        cases hU'
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (simp at hl; done)
        | (dsimp only at hr
           rw [hr] at hv
           exact adjacentZeroR 0 d R (rightClockValidTail _ _ hv))
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hCZ rfl ⟨_,_,rfl⟩).elim
        | exact (hC rfl ⟨_,_,rfl⟩).elim
        | exact pushOL3NotSingle _ _ hl
        | (simp at hl)
    | mEL =>
      obtain ⟨v,Q,hQ⟩ := hE rfl
      change S=_ at hQ
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals simp [pushOR,pushZ1R] at hr
    | mFL => macro_cases hs into s <;> contradiction

private theorem bWordRejectsOneZeroTwoWordCore : ∀ l : Fin 8, ∀ r : Fin 22, ∀ b : Bool,
    accMode .mBR (rStepRec l .W 0)
      (dfaStepRec (dfaStepRec (dfaStepRec r .W (if b then 0 else 1)) .Z 1) .O 0)=false := by decide

private theorem bWordRejectsOneZeroTwoWord (k d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    accMode .mBR (dfaL ((.W,k)::L)) (dfaR ((.O,0)::(.Z,1)::(.W,d)::R))=false := by
  cases d
  · exact bWordRejectsOneZeroTwoWordCore _ _ true
  · exact bWordRejectsOneZeroTwoWordCore _ _ false

set_option maxHeartbeats 2600000 in
theorem bTwoZWordCannotReadWord {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mBR) (k d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.Z,0)::(.W,k)::L) (hr : s.R=(.W,d)::R) : False := by
  cases h with
  | root => cases hr
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hA := aLeftFromRoot p hre
    have hB := root_not_bad_b_zero_write _ hre canonical guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | exact (ndRightPushOneNotWord _ _ _ hr).elim
        | (obtain ⟨c,U,hU⟩ := hA rfl
           change T=_ at hU
           subst T
           have hL : (.O,c+1)::U=(.O,1)::(.Z,0)::(.W,k)::L := hl
           cases hL
           exact aOneZWordNoRightZ hp canonical guarded rfl k 0 L _ rfl rfl)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ndRightPushOneNotWord _ _ _ hr).elim
        | (rename_i _ c _ U
           have hZ := pushTwoExactTail _ _ hl
           have hno : c=0 ∨ ¬OTop T := by
             cases c with
             | zero => exact Or.inl rfl
             | succ c => exact Or.inr fun ht => hB ⟨rfl,ht,_,_,rfl⟩
           have ph : pushOL 1 (pushZL (c+1) T)=(.O,0)::(.Z,0)::(.W,k)::L := by
             rw [hZ];rfl
           obtain ⟨rfl,hT⟩ := bZWriteBeforeFZWord c k T L hno ph
           dsimp only at hr
           rw [hT,hr] at hg
           exact Bool.noConfusion ((bWordRejectsOneZeroTwoWord _ _ _ _).symm.trans hg))
    | mCL =>
      macro_cases hs into s <;> try contradiction
      exact ndRightPushOneNotWord _ _ _ hr
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      have aux {u v : Config} (hs : stepMacro u=some v) (hm : u.mode=.mFL) (hv : v.mode=.mBR) :
          StartsO v.R := by
        rcases u with ⟨mode,Left,Right⟩
        change mode=.mFL at hm
        subst mode
        macro_cases hs into v <;> try contradiction
        all_goals exact startsO_pushOne _
      obtain ⟨_,_,ho⟩ := aux hs rfl hm
      rw [hr] at ho
      cases ho

theorem cTwoZWordCannotThreeRight {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mCL) (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.Z,0)::(.W,k)::L) (hr : s.R=(.O,2)::R) : False := by
  obtain ⟨i,u,hi,hu,hInput⟩ := cTwoEntryHasEarlierAB h canonical guarded hm _ hl
  have hs := macroAtStepTo hu (hi.symm ▸ h)
  have hre := macroAtReach hu
  have hpre : NoAShortObstructionBefore i := fun j hj p hp => ho j (by omega) p hp
  have hRV := rightLanguageBeforeObstruction hu canonical guarded hpre
  cases hInput with
  | fromA d S =>
    simp only [stepMacro,Option.some.injEq] at hs
    have hR := (congrArg GLCState.R hs).trans hr
    exact ndNoLongOneAfterZ _ _ 1 _ _ (pureAList _ _ hRV) hR
  | fromBNonOne S hn =>
    rcases S with _ | ⟨⟨t,z⟩,S⟩
    · simp [stepMacro] at hs
      subst s
      cases hr
    cases t with
    | O => cases hn
    | Z => exact (bRootRightNotZero _ hre canonical rfl ⟨_,_,rfl⟩).elim
    | W => exact bTwoZWordCannotReadWord hu canonical guarded rfl k z L S rfl rfl
  | fromBWrite c z U S hL =>
    simp only [stepMacro,Option.some.injEq] at hs
    have hR := (congrArg GLCState.R hs).trans hr
    exact ndNoLongOneAfterZ _ _ 1 _ _ (ndBLongZPure _ _ _ _ hRV) hR

#print axioms aOneZWordNoRightZ
#print axioms bTwoZWordCannotReadWord
#print axioms cTwoZWordCannotThreeRight
theorem bWOneOTwoAbsentBeforeShort {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) : ¬BRightWOneOTwo s := by
  intro hB
  obtain ⟨i,p,hi,hp,hA⟩ := bWOneTwoNeedsEarlierALongQTwo h canonical guarded ho hB
  obtain ⟨j,k,L,R,hj,hC⟩ := aLongQTwoNeedsEarlierCThree hp canonical guarded hA
  exact cTwoZWordCannotThreeRight hC canonical guarded
    (fun z hz u hu => ho z (by omega) u hu) rfl k L R rfl rfl

theorem rightThreeScopeBeforeShort {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) : RightThreeScope s :=
  rightThreeScopeBeforeWOneTwo h canonical guarded ho
    (fun i hi p hp => bWOneOTwoAbsentBeforeShort hp canonical guarded (fun z hz u hu => ho z (by omega) u hu))

theorem cNoResetClockNeedsSweepsOrLargeE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ CSweepTo ELongASelectorLeft p) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) := by
  rcases cNoResetClockNeedsLongSweepOrE h canonical guarded ho hpair hwide hC hm k t b L R ht hl hr with
    ⟨i,p,hi,hp,⟨ha,_,c,S,hR⟩ | he⟩ | hE
  · obtain ⟨j,u,hj,hu,hB⟩ := aBuriedLongRightNeedsEarlierBWOneTwo hp canonical guarded
      (fun z hz q hq => ho z (by omega) q hq) ha c 1 S hR
    exact (bWOneOTwoAbsentBeforeShort hu canonical guarded (fun z hz q hq => ho z (by omega) q hq) hB).elim
  · exact Or.inl ⟨i,p,hi,hp,he⟩
  · exact Or.inr hE

#print axioms bWOneOTwoAbsentBeforeShort
#print axioms rightThreeScopeBeforeShort
#print axioms cNoResetClockNeedsSweepsOrLargeE
theorem aLongQTwoAbsentBeforeShort {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) : ¬ALongQTwoWriter s := by
  intro hA
  obtain ⟨j,k,L,R,hj,hC⟩ := aLongQTwoNeedsEarlierCThree h canonical guarded hA
  exact cTwoZWordCannotThreeRight hC canonical guarded
    (fun z hz u hu => ho z (by omega) u hu) rfl k L R rfl rfl

theorem rightQTwoScopeBeforeShort {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) : RightQTwoScope s :=
  rightQTwoScopeBeforeLongWriter h canonical guarded ho
    (fun i hi p hp => aLongQTwoAbsentBeforeShort hp canonical guarded (fun z hz u hu => ho z (by omega) u hu))

set_option maxHeartbeats 2600000 in
theorem bWordLeftCannotQTwoHead {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (hl : WordLeft s.L) (R : List (TokR × Nat))
    (hr : s.R=(.O,0)::(.Z,0)::(.W,0)::(.O,1)::R) : False := by
  cases h with
  | root => cases hr
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have old := rightQTwoScopeBeforeShort hp canonical guarded hpre
    have hRL := rightLanguageBeforeObstruction hp canonical guarded hpre
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (oNotWord _ (oPushPositive 0 _) hl).elim
        | (have hRt := pushRightOneInv _ _ hr
           rw [hRt] at old
           cases old with
           | none _ hn => exact hn (Or.inr (Or.inl trivial)))
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (oNotWord _ (oPushPositive 1 _) hl).elim
        | (have hRt := pushRightOneInv _ _ hr
           rw [hRt] at old
           cases old with
           | none _ hn => exact hn (Or.inr (Or.inr (Or.inl trivial))))
    | mCL =>
      macro_cases hs into s <;> try contradiction
      have hR := pushRightOneInv _ _ hr
      obtain ⟨c,T,hT⟩ := cGuardRightO _ _ hg
      change S=_ at hT
      rw [hR] at hT
      cases hT
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨j,T,hT,hj⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
      change L=_ at hT
      subst L
      rcases hj with rfl | rfl <;> macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [WordLeft] at hl;done)
        | exact (oNotWord _ (oPushPositive 0 _) hl).elim
        | exact (oNotWord _ (oPushPositive 2 _) hl).elim

set_option maxHeartbeats 2600000 in
theorem aOneZWordNoRightWOneTwo {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hm : s.mode=.mAR) (k : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.Z,0)::(.W,k)::L) (hr : s.R=(.W,0)::(.O,1)::R) : False := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hA := aLeftFromRoot p hre
    have hAO := aAtLeastTwoHasRightOFromRoot p hre guarded
    have hC := cNoLongLeftFromRoot p hre canonical guarded
    have hCZ := cNoZeroLeftFromRoot p hre canonical guarded
    have hB := root_not_bad_b_zero_write _ hre canonical guarded
    have hE := eRightFromRoot p hre guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨j,U,hU⟩ := hA rfl
      cases j with
      | zero =>
        change T=_ at hU
        subst T
        have aux (n : Nat) (T : List (TokL × Nat)) :
            pushOL 1 (pushWL (n+1) (pushWL 1 T)) ≠ (.O,0)::(.Z,0)::(.W,k)::L := by
          intro h
          obtain ⟨_,_,hQ⟩ := wLeftPositive n (pushWL 1 T)
          rw [hQ] at h
          cases h
        exact aux _ _ hl
      | succ j =>
        obtain ⟨c,U,hU'⟩ := hAO rfl ⟨j,U,hU⟩
        cases hU'
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (simp at hl; done)
        | (rename_i _ c _ T'
           have hno : c=0 ∨ ¬OTop T := by
             cases c with
             | zero => exact Or.inl rfl
             | succ c => exact Or.inr fun ht => hB ⟨rfl,ht,_,_,rfl⟩
           obtain ⟨rfl,hT⟩ := bZWriteBeforeFZWord c k T L hno hl
           dsimp only at hr
           rw [hr] at hp
           exact bWordLeftCannotQTwoHead hp canonical guarded hpre rfl ⟨_,_,hT⟩ R rfl)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hCZ rfl ⟨_,_,rfl⟩).elim
        | exact (hC rfl ⟨_,_,rfl⟩).elim
        | exact pushOL3NotSingle _ _ hl
        | (simp at hl)
    | mEL =>
      obtain ⟨v,Q,hQ⟩ := hE rfl
      change S=_ at hQ
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [pushOR,pushZ1R] at hr;done)
        | (dsimp only at hr
           rw [hr] at hp
           obtain ⟨_,_,_,_,_,_,_,hsum⟩ :=
             eNonresetOHeadNeedsBareWord hp canonical guarded rfl _ 0 1 _ R rfl rfl
           omega)
    | mFL => macro_cases hs into s <;> contradiction

#print axioms bWordLeftCannotQTwoHead
#print axioms aOneZWordNoRightWOneTwo
set_option maxHeartbeats 2600000 in
theorem bRawLeftKeyNoRightThree {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hm : s.mode=.mBR) (k : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.W,0)::(.Z,0)::(.W,k)::L) (hr : s.R=(.O,2)::R) : False := by
  have hw : WordLeft s.L := ⟨_,_,hl⟩
  cases h with
  | root => cases hr
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hA := aLeftFromRoot p hre
    have hAO := aAtLeastTwoHasRightOFromRoot p hre guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (oNotWord _ (oPushPositive 0 _) hw).elim
        | (rename_i _ d Rt hh
           obtain ⟨c,U,hU⟩ := hA rfl
           cases c with
           | zero =>
             change T=_ at hU
             subst T
             have hRt : Rt=(.O,1)::R := by
               rcases Rt with _ | ⟨⟨t,z⟩,Rt⟩
               · cases hr
               cases t with
               | W => cases hr
               | Z => cases hr
               | O =>
                 change (.O,z+1)::Rt=(.O,2)::R at hr
                 have hz := (Prod.mk.inj (List.cons.inj hr).1).2
                 have hq := (List.cons.inj hr).2
                 obtain rfl : z=1 := by omega
                 rw [hq]
             change pushWL (2*(d/2)) (pushWL 1 U)=_ at hl
             have kd : 2*(d/2)=0 := by
               apply Classical.byContradiction
               intro hn
               have qp : 0<2*(d/2) := by omega
               obtain ⟨b,hb⟩ : ∃ b, 2*(d/2)=b+1 := ⟨2*(d/2)-1,by omega⟩
               rw [hb] at hl
               obtain ⟨_,_,hQ⟩ := wPushAgainLong b U
               rw [hQ] at hl
               cases hl
             have hD : d=0 := by
               have hpar : d%2=0 := by simpa using hh
               omega
             subst d Rt
             have hL := pushOneWordExactTail 0 U _ hl
             exact aOneZWordNoRightWOneTwo hp canonical guarded hpre rfl k L R (by rw [hL]; rfl) rfl
           | succ c =>
             obtain ⟨b,U,hU'⟩ := hAO rfl ⟨c,U,hU⟩
             cases hU')
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (oNotWord _ (oPushPositive 1 _) hw).elim
        | (simp at hl;done)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨c,T',hT'⟩ := cGuardRightO _ _ hg
      change S=_ at hT'
      subst S
      change (.O,c+1)::T'=(.O,2)::R at hr
      have hc := (Prod.mk.inj (List.cons.inj hr).1).2
      have hR := (List.cons.inj hr).2
      obtain rfl : c=1 := by omega
      exact cNoRightTwoBeforeShortObstruction hp canonical guarded hpre rfl R (by rw [hR])
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨c,U,hU,hc⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
      change T=_ at hU
      subst T
      rcases hc with rfl | rfl <;> macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [WordLeft] at hw;done)
        | exact (oNotWord _ (oPushPositive 0 _) hw).elim
        | exact (oNotWord _ (oPushPositive 2 _) hw).elim

#print axioms bRawLeftKeyNoRightThree
private theorem aShortWordSweepNotZ (d : Nat) (L : List (TokL × Nat))
    (hS : ∃ k T, L=(.O,k)::T ∧ (k=0 ∨ k=2)) :
    ¬ZeroLeft (pushWL d (pushZ1L (pushOL 1 L))) := by
  obtain ⟨k,T,rfl,hk⟩ := hS
  have hw : ∃ c U, pushZ1L (pushOL 1 ((.O,k)::T))=(.W,c)::U := by
    rcases hk with rfl | rfl
    · exact wLeftPositive 0 T
    · exact ⟨0,_,rfl⟩
  obtain ⟨c,U,he⟩ := hw
  rw [he]
  cases d <;> simp [pushWL,ZeroLeft]

theorem bLeftZeroNeedsCOne {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (z : Nat) (L : List (TokL × Nat)) (hl : s.L=(.Z,z)::L) :
    ∃ i R, i+1=n ∧ MacroAt i ⟨.mCL,(.O,0)::(.Z,z)::L,(.O,0)::R⟩ ∧ s.R=(.O,1)::R := by
  have hZ : ZeroLeft s.L := ⟨_,_,hl⟩
  cases h with
  | root => cases hl
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hS (hm : p.mode=.mAR ∨ p.mode=.mFL) :=
      shortAFBeforeObstruction hp canonical guarded hpre hm
    have hcap := rightThreeScopeBeforeShort hp canonical guarded hpre
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (obtain ⟨j,U,he⟩ := oPushPositive 0 T
           change pushOL 1 T=_ at hl
           rw [he] at hl
           cases hl)
        | exact (aShortWordSweepNotZ _ _ (hS (Or.inl rfl)) hZ).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (obtain ⟨j,U,he⟩ := oPushPositive 1 _
           rw [he] at hl
           cases hl)
        | (simp at hl)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨j,U,hU⟩ := cGuardRightO _ _ hg
      change S=_ at hU
      subst S
      have hh : j≤1 := by cases hcap with | small _ hS => exact hS.1.elim (fun h => False.elim (h rfl)) id
      have hj : j=0 := by
        have hne : j≠1 := fun h' => cNoRightTwoBeforeShortObstruction hp canonical guarded hpre rfl U (by rw [h'])
        omega
      subst j
      dsimp only at hl
      rw [hl] at hp
      exact ⟨i,U,rfl,hp,rfl⟩
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨j,U,hU,hj⟩ := hS (Or.inr rfl)
      change T=_ at hU
      subst T
      rcases hj with rfl | rfl <;> macro_cases hs into s <;> try contradiction
      all_goals first
        | (obtain ⟨j,U,he⟩ := oPushPositive 0 _
           rw [he] at hl
           cases hl)
        | (obtain ⟨j,U,he⟩ := oPushPositive 2 _
           rw [he] at hl
           cases hl)
        | (simp at hl)

#print axioms bLeftZeroNeedsCOne
def SelectorLongZeroPayloadTop (P : List (TokL × Nat) → Prop) : List (TokL × Nat) → Prop
  | (.Z,_+1)::L => P L
  | _ => False

def HasSelectorLongZeroPayload (P : List (TokL × Nat) → Prop) : List (TokL × Nat) → Prop
  | [] => False
  | a::L => SelectorLongZeroPayloadTop P (a::L) ∨ HasSelectorLongZeroPayload P L

section GenericSelectorLongZero
variable {P : List (TokL × Nat) → Prop}

private theorem hasSelectorLongInTail (a : TokL × Nat) (L : List (TokL × Nat)) :
    HasSelectorLongZeroPayload P L → HasSelectorLongZeroPayload P (a::L) := Or.inr

private theorem oHasSelectorLong (k : Nat) (L : List (TokL × Nat)) :
    HasSelectorLongZeroPayload P ((.O,k)::L) ↔ HasSelectorLongZeroPayload P L := by
  change (False ∨ HasSelectorLongZeroPayload P L) ↔ _
  simp

private theorem wHasSelectorLong (k : Nat) (L : List (TokL × Nat)) :
    HasSelectorLongZeroPayload P ((.W,k)::L) ↔ HasSelectorLongZeroPayload P L := by
  change (False ∨ HasSelectorLongZeroPayload P L) ↔ _
  simp

private theorem z1HasSelectorLong (L : List (TokL × Nat)) :
    HasSelectorLongZeroPayload P ((.Z,0)::L) ↔ HasSelectorLongZeroPayload P L := by
  change (False ∨ HasSelectorLongZeroPayload P L) ↔ _
  simp

private theorem pushOHasSelectorLong (k : Nat) (L : List (TokL × Nat)) :
    HasSelectorLongZeroPayload P (pushOL k L) → HasSelectorLongZeroPayload P L := by
  cases k with
  | zero => exact id
  | succ k =>
    rcases L with _ | ⟨⟨t,j⟩,L⟩
    · exact (oHasSelectorLong _ _).mp
    cases t with
    | O => exact ((oHasSelectorLong _ _).trans (oHasSelectorLong _ _).symm).mp
    | W => exact (oHasSelectorLong _ _).mp
    | Z => exact (oHasSelectorLong _ _).mp

private theorem pushWHasSelectorLong (k : Nat) (L : List (TokL × Nat)) :
    HasSelectorLongZeroPayload P (pushWL k L) → HasSelectorLongZeroPayload P L := by
  cases k with
  | zero => exact id
  | succ k =>
    rcases L with _ | ⟨⟨t,j⟩,L⟩
    · exact (wHasSelectorLong _ _).mp
    cases t with
    | W => exact ((wHasSelectorLong _ _).trans (wHasSelectorLong _ _).symm).mp
    | O => exact (wHasSelectorLong _ _).mp
    | Z => exact (wHasSelectorLong _ _).mp

private theorem tailWHasSelectorLong (d k : Nat) (L : List (TokL × Nat)) :
    HasSelectorLongZeroPayload P (tailWL k L) → HasSelectorLongZeroPayload P ((.W,d)::L) := by
  cases k <;> simp [tailWL,wHasSelectorLong]

private theorem tailOHasSelectorLong (d k : Nat) (L : List (TokL × Nat)) :
    HasSelectorLongZeroPayload P (tailOL k L) → HasSelectorLongZeroPayload P ((.O,d)::L) := by
  cases k <;> simp [tailOL,oHasSelectorLong]

private theorem tailZHasSelectorLong (k d : Nat) (L : List (TokL × Nat)) (hk : k≤d) :
    HasSelectorLongZeroPayload P (tailZL k L) → HasSelectorLongZeroPayload P ((.Z,d)::L) := by
  rcases k with _ | _ | k
  · exact Or.inr
  · exact fun h => Or.inr ((z1HasSelectorLong _).mp h)
  · cases d with
    | zero => omega
    | succ d => exact id

private theorem pushZOneSelectorLongBirth (L : List (TokL × Nat))
    (h : HasSelectorLongZeroPayload P (pushZ1L L)) :
    HasSelectorLongZeroPayload P L ∨ ∃ T, L=(.Z,0)::T ∧ P T := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · exact h.elim
  cases t with
  | W => exact Or.inl ((z1HasSelectorLong _).mp h)
  | Z =>
    cases k with
    | zero =>
      rcases h with hit | h
      · exact Or.inr ⟨L,rfl,hit⟩
      · exact Or.inl (Or.inr h)
    | succ k => exact Or.inl h
  | O =>
    left
    rcases k with _ | _ | k
    · exact (z1HasSelectorLong _).mp h
    · exact (oHasSelectorLong _ _).mpr (pushWHasSelectorLong 1 _ h)
    · exact (oHasSelectorLong _ _).mpr ((oHasSelectorLong _ _).mp ((wHasSelectorLong _ _).mp h))

private theorem pushZManySelectorLongBirth (d : Nat) (L : List (TokL × Nat))
    (hn : ¬ OTop L) (h : HasSelectorLongZeroPayload P (pushZL (d+2) L)) :
    HasSelectorLongZeroPayload P L ∨ (∃ T, L=(.Z,0)::T ∧ P T) ∨ P L := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · exact h.elim
  cases t with
  | O => exact (hn ⟨k,L,rfl⟩).elim
  | W =>
    change P ((.W,k)::L) ∨ HasSelectorLongZeroPayload P ((.W,k)::L) at h
    exact h.elim (fun h => Or.inr (Or.inr h)) Or.inl
  | Z =>
    cases k with
    | zero =>
      change P L ∨ HasSelectorLongZeroPayload P L at h
      exact h.elim (fun h => Or.inr (Or.inl ⟨L,rfl,h⟩)) (fun h => Or.inl (Or.inr h))
    | succ k =>
      change P L ∨ HasSelectorLongZeroPayload P L at h
      exact Or.inl h

/-- All the writes which may make a *new* Z≥2 followed by a selected suffix. The parameter
retains any desired left suffix condition. -/
inductive SelectorLongZeroPayloadBirthFor (P : List (TokL × Nat) → Prop) : Config → Prop
  | bWord (L Rt) (n : Nat) : P L →
      SelectorLongZeroPayloadBirthFor P ⟨.mBR,L,(.O,n+1)::Rt⟩
  | bZero (L Rt) (n : Nat) : P L →
      SelectorLongZeroPayloadBirthFor P ⟨.mBR,(.Z,0)::L,(.O,n)::Rt⟩
  | eTwoZero (L R) : P L →
      SelectorLongZeroPayloadBirthFor P ⟨.mEL,(.O,1)::(.Z,0)::L,R⟩

private theorem bZWriteSelectorLongSource (L : List (TokL × Nat)) (d : Nat) (Rt : List (TokR × Nat))
    (hb : ¬ BadBZeroWrite ⟨.mBR,L,(.O,d)::Rt⟩)
    (h : HasSelectorLongZeroPayload P (pushZL (d+1) L)) :
    HasSelectorLongZeroPayload P L ∨ SelectorLongZeroPayloadBirthFor P ⟨.mBR,L,(.O,d)::Rt⟩ := by
  cases d with
  | zero =>
    rcases pushZOneSelectorLongBirth L h with hprev | ⟨T,he,hmatch⟩
    · exact Or.inl hprev
    · subst L
      exact Or.inr (.bZero T Rt 0 hmatch)
  | succ d =>
    have hn : ¬ OTop L := fun ho => hb ⟨rfl,ho,_,_,rfl⟩
    rcases pushZManySelectorLongBirth d L hn h with hprev | ⟨T,he,hmatch⟩ | h
    · exact Or.inl hprev
    · subst L
      exact Or.inr (.bZero T Rt (d+1) hmatch)
    · exact Or.inr (.bWord L Rt d h)

private theorem aShortZCannotSelectorBirth (L : List (TokL × Nat)) (ha : OTop L)
    (h : HasSelectorLongZeroPayload P (pushZ1L (pushOL 1 L))) : HasSelectorLongZeroPayload P L := by
  rcases pushZOneSelectorLongBirth _ h with h | ⟨T,he,h⟩
  · exact pushOHasSelectorLong _ _ h
  · obtain ⟨k,S,hs⟩ := ha
    subst L
    simp [pushOL] at he

private theorem eTailSelectorLongBirth (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : HasSelectorLongZeroPayload P (pushZ1L (tailOL d L))) :
    HasSelectorLongZeroPayload P ((.O,d+1)::L) ∨ SelectorLongZeroPayloadBirthFor P ⟨.mEL,(.O,d+1)::L,R⟩ := by
  rcases pushZOneSelectorLongBirth _ h with h | ⟨T,he,h⟩
  · exact Or.inl (tailOHasSelectorLong _ _ _ h)
  · cases d with
    | zero =>
      change L = _ at he
      subst L
      exact Or.inr (.eTwoZero T R ‹P T›)
    | succ d => simp [tailOL] at he

theorem oneStepSelectorLongZeroPayloadBirthFor (s t : Config)
    (ha : s.mode = .mAR → OTop s.L)
    (hc : s.mode = .mCL → ¬ ZeroLeft s.L ∧ ¬ ThreeOrMore s.L)
    (hb : ¬ BadBZeroWrite s)
    (hs : stepMacro s = some t) (ht : HasSelectorLongZeroPayload P t.L) :
    HasSelectorLongZeroPayload P s.L ∨ SelectorLongZeroPayloadBirthFor P s := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact ht
      | exact pushOHasSelectorLong 1 _ ht
      | exact aShortZCannotSelectorBirth _ (ha rfl) (pushWHasSelectorLong _ _ ht)
      | exact aShortZCannotSelectorBirth _ (ha rfl) (pushWHasSelectorLong _ _ (pushOHasSelectorLong 1 _ ht))
  | mBR =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl ht
      | exact bZWriteSelectorLongSource _ _ _ hb (pushOHasSelectorLong 1 _ ht)
      | exact bZWriteSelectorLongSource _ _ _ hb (pushOHasSelectorLong 2 _ ht)
      | (simp [HasSelectorLongZeroPayload,SelectorLongZeroPayloadTop] at ht; done)
  | mCL =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact ((hc rfl).1 ⟨_,_,rfl⟩).elim
      | exact ((hc rfl).2 ⟨_,_,rfl⟩).elim
      | exact hasSelectorLongInTail _ _ ht
      | exact tailWHasSelectorLong _ _ _ (pushOHasSelectorLong 3 _ ht)
      | (simp [HasSelectorLongZeroPayload,SelectorLongZeroPayloadTop] at ht; done)
  | mEL =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl ht
      | exact Or.inl (hasSelectorLongInTail _ _ ht)
      | exact Or.inl (hasSelectorLongInTail _ _ (hasSelectorLongInTail _ _ ht))
      | exact Or.inl (tailZHasSelectorLong _ _ _ (by omega) (pushOHasSelectorLong 1 _ ht))
      | exact Or.inl (hasSelectorLongInTail _ _ (tailZHasSelectorLong _ _ _ (by omega) (pushOHasSelectorLong 1 _ ht)))
      | exact eTailSelectorLongBirth _ _ _ (pushOHasSelectorLong 1 _ ht)
      | (simp [HasSelectorLongZeroPayload,SelectorLongZeroPayloadTop] at ht; done)
  | mFL =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact hasSelectorLongInTail _ _ ht
      | exact hasSelectorLongInTail _ _ (tailZHasSelectorLong _ _ _ (by omega) (pushOHasSelectorLong 1 _ ht))
      | exact hasSelectorLongInTail _ _ (tailWHasSelectorLong _ _ _ (pushOHasSelectorLong 3 _ ht))
      | (simp [HasSelectorLongZeroPayload,SelectorLongZeroPayloadTop] at ht; done)

theorem selectorLongFirstWriter {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hl : HasSelectorLongZeroPayload P s.L) :
    ∃ i p, i<n ∧ MacroAt i p ∧ SelectorLongZeroPayloadBirthFor P p := by
  induction h with
  | root => exact hl.elim (fun h => h.elim) False.elim
  | @next k u v hu hs ih =>
    have hr := macroAtReach hu
    rcases oneStepSelectorLongZeroPayloadBirthFor u v (aLeftFromRoot _ hr)
      (fun hm => ⟨cNoZeroLeftFromRoot _ hr canonical guarded hm,cNoLongLeftFromRoot _ hr canonical guarded hm⟩)
      (root_not_bad_b_zero_write _ hr canonical guarded) hs hl with hv | hw
    · obtain ⟨i,p,hi,hp,hB⟩ := ih hv
      exact ⟨i,p,by omega,hp,hB⟩
    · exact ⟨k,u,by omega,hu,hw⟩

end GenericSelectorLongZero
#print axioms selectorLongFirstWriter
inductive SelectorPayload : List (TokL × Nat) → Prop
  | key (k : Nat) (L : List (TokL × Nat)) :
      SelectorPayload ((.W,0)::(.Z,0)::(.W,k)::L)
  | twoWords (k : Nat) (L : List (TokL × Nat)) :
      SelectorPayload ((.W,1)::(.Z,0)::(.W,k)::L)
  | wordEven (j : Nat) (L : List (TokL × Nat)) :
      j%2=1 → LeftKeyBase L → SelectorPayload ((.W,0)::(.O,j)::L)

def ASelectorSecondSource (s : Config) : Prop :=
  s.mode=.mAR ∧ (∃ L, s.L=(.O,0)::L ∧ LeftKeyBase L) ∧ ∃ R, s.R=(.W,0)::(.O,1)::R

inductive BSelectorWordOrigin (Q : List (TokL × Nat)) : Config → Prop
  | viaC (R : List (TokR × Nat)) : BSelectorWordOrigin Q ⟨.mCL,(.O,0)::Q,R⟩
  | viaA (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      d%2=0 →
      pushWL (2*(d/2)) (pushWL 1 L)=Q →
      BSelectorWordOrigin Q ⟨.mAR,(.O,0)::L,(.W,d)::(.O,1)::R⟩

private theorem selectorPayloadWord (L : List (TokL × Nat)) (h : SelectorPayload L) :
    WordLeft L := by cases h <;> exact ⟨_,_,rfl⟩

private theorem selectorPayloadNotSingle (L : List (TokL × Nat)) (h : SelectorPayload L) :
    ∀ a, L≠[a] := by cases h <;> (intro a he; cases he)

private theorem pushRightOneLongInverse (d : Nat) (S R : List (TokR × Nat))
    (h : pushOR 1 S=(.O,d+1)::R) : S=(.O,d)::R := by
  rcases S with _ | ⟨⟨t,j⟩,S⟩
  · cases h
  cases t with
  | W => cases h
  | Z => cases h
  | O =>
    change (.O,j+1)::S=(.O,d+1)::R at h
    obtain ⟨a,b⟩ := List.cons.inj h
    have hc := (Prod.mk.inj a).2
    obtain rfl : j=d := by omega
    rw [b]

private theorem aOddWSelectorOrigin {n : Nat} {s : Config}
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (h : MacroAt n s) (ho : NoAShortObstructionBefore n)
    (m : s.mode=.mAR) (L : List (TokL × Nat)) (d c : Nat) (R : List (TokR × Nat))
    (hl : s.L=L) (hr : s.R=(.W,d)::(.O,c)::R) (hd : d%2=0) :
    c=1 ∧ ∃ T, L=(.O,0)::T := by
  have hn := aCannotWordOneBeforeShort h canonical guarded ho m
  rw [hr] at hn
  have hc : c≠0 := by intro hh; subst c; exact hn (Or.inl trivial)
  have hc' : c≤1 := by
    have h' := rightThreeScopeBeforeShort h canonical guarded ho
    cases h' with
    | small _ hs =>
      rw [hr] at hs
      exact hs.2.1.elim (fun h => False.elim (h rfl)) id
    | inB => cases m
    | inC => cases m
  obtain ⟨j,T,hT⟩ := aLeftFromRoot _ (macroAtReach h) m
  have hj : j=0 := by
    cases j with
    | zero => rfl
    | succ j =>
      obtain ⟨b,U,hU⟩ := aAtLeastTwoHasRightOFromRoot _ (macroAtReach h) guarded m ⟨j,T,hT⟩
      rw [hr] at hU
      cases hU
  subst j
  exact ⟨by omega,T,hl.symm.trans hT⟩

set_option maxHeartbeats 2600000 in
theorem bSelectorWordNeedsAOrC {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (Q : List (TokL × Nat)) (hQ : SelectorPayload Q)
    (c : Nat) (R : List (TokR × Nat))
    (hl : s.L=Q) (hr : s.R=(.O,c+1)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ BSelectorWordOrigin Q p := by
  have hw : WordLeft s.L := hl.symm ▸ selectorPayloadWord Q hQ
  cases h with
  | root => cases hr
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (oNotWord _ (oPushPositive 0 _) hw).elim
        | (rename_i _ d Rt hh
           have hRt := pushRightOneLongInverse _ _ _ hr
           subst Rt
           have hd : d%2=0 := by simpa using hh
           obtain ⟨rfl,U,hU⟩ := aOddWSelectorOrigin canonical guarded hp hpre rfl L d c R rfl rfl hd
           subst L
           exact ⟨i,_,rfl,hp,.viaA _ _ _ hd hl⟩)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (oNotWord _ (oPushPositive 1 _) hw).elim
        | exact (selectorPayloadNotSingle Q hQ _ hl.symm).elim
    | mCL =>
      macro_cases hs into s <;> try contradiction
      dsimp only at hl
      rw [hl] at hp
      exact ⟨i,_,rfl,hp,.viaC _⟩
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨d,U,hU,hd⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
      change L=_ at hU
      subst L
      rcases hd with rfl | rfl <;> macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [WordLeft] at hw;done)
        | exact (oNotWord _ (oPushPositive 0 _) hw).elim
        | exact (oNotWord _ (oPushPositive 2 _) hw).elim

#print axioms bSelectorWordNeedsAOrC
def SelectorEarlierE (s : Config) : Prop :=
  s.mode=.mEL ∧ ∃ Q, SelectorPayload Q ∧
    (s.L=(.O,1)::(.Z,0)::Q ∨
     (s.L=(.Z,0)::(.O,0)::(.Z,0)::Q ∨
      s.L=(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::Q) ∨
     (¬LeftKeyBase Q ∧
       (s.L=(.Z,0)::(.O,0)::Q ∨ s.L=(.O,0)::(.Z,0)::(.O,0)::Q)))

def SelectorEarlierELeft (L : List (TokL × Nat)) : Prop :=
  ∃ Q, SelectorPayload Q ∧
    (L=(.O,1)::(.Z,0)::Q ∨
     (L=(.Z,0)::(.O,0)::(.Z,0)::Q ∨
      L=(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::Q) ∨
     (¬LeftKeyBase Q ∧ (L=(.Z,0)::(.O,0)::Q ∨ L=(.O,0)::(.Z,0)::(.O,0)::Q)))

private theorem selectorEarlierEHasSweep {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hE : SelectorEarlierE s) :
    ∃ i p, i<n ∧ MacroAt i p ∧ CSweepTo SelectorEarlierELeft p := by
  obtain ⟨i,hi,p,hp,hP⟩ := eEndpointEarlierCSweep h hE.1 (EPeelsTo.now (show SelectorEarlierELeft s.L from hE.2)) canonical guarded
  exact ⟨i,p,hi,hp,hP⟩

private theorem selectorPayloadOddASweepSmall (d : Nat) (L Q : List (TokL × Nat))
    (hd : d%2=0) (hQ : SelectorPayload Q) (hW : pushWL (2*(d/2)) (pushWL 1 L)=Q) :
    d=0 := by
  obtain ⟨j,U,hU⟩ := wLeftPositive 0 L
  rw [hU] at hW
  cases hN : 2*(d/2) with
  | zero => omega
  | succ n =>
    have hn : n≥1 := by omega
    rw [hN] at hW
    change (.W,j+n+1)::U=Q at hW
    cases hQ <;> (have hk := (Prod.mk.inj (List.cons.inj hW).1).2; omega)

private theorem aSelectorOddSourceFilters {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (Q : List (TokL × Nat)) (hQ : SelectorPayload Q)
    (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (he : s=⟨.mAR,(.O,0)::L,(.W,d)::(.O,1)::R⟩)
    (hd : d%2=0) (hW : pushWL (2*(d/2)) (pushWL 1 L)=Q) : ASelectorSecondSource s := by
  obtain rfl := selectorPayloadOddASweepSmall d L Q hd hQ hW
  subst s
  change pushWL 1 L=Q at hW
  have hv := (canonical _ (macroAtReach h)).1
  cases hQ with
  | key k T =>
    have hL := pushOneWordExactTail 0 L _ hW
    change L=(.Z,0)::(.W,k)::T at hL
    subst L
    exact (aOneZWordNoRightWOneTwo h canonical guarded ho rfl k T R rfl rfl).elim
  | twoWords k T =>
    have hL := pushOneWordExactTail 1 L _ hW
    change L=(.W,0)::(.Z,0)::(.W,k)::T at hL
    subst L
    exact ⟨rfl,⟨_,rfl,trivial⟩,R,rfl⟩
  | wordEven j T hj hb =>
    have hL := pushOneWordExactTail 0 L _ hW
    change L=(.O,j)::T at hL
    subst L
    exact (adjacentL 0 j T hv).elim

set_option maxHeartbeats 2600000 in
theorem selectorFirstWriterNeedsEarlierEOrA {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hw : MacroPrefixAvoids n FUnpairedOddKeyWriter)
    (hL : HasSelectorLongZeroPayload SelectorPayload s.L) :
    ∃ i p, i<n ∧ MacroAt i p ∧ (SelectorEarlierE p ∨ ASelectorSecondSource p) := by
  obtain ⟨i,p,hi,hp,hP⟩ := selectorLongFirstWriter h canonical guarded hL
  have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
  cases hP with
  | eTwoZero Q R hQ =>
    exact ⟨i,_,hi,hp,Or.inl ⟨rfl,Q,hQ,Or.inl rfl⟩⟩
  | bZero Q R c hQ =>
    obtain ⟨j,S,hj,hC,hR⟩ := bLeftZeroNeedsCOne hp canonical guarded hpre rfl 0 Q rfl
    obtain ⟨t,ht,u,hu,hm,hU⟩ :=
      cOneTailHasEarlierE hC canonical guarded rfl ((.Z,0)::Q) rfl (by simp)
    exact ⟨t,u,by omega,hu,Or.inl ⟨hm,Q,hQ,Or.inr (Or.inl hU)⟩⟩
  | bWord Q R c hQ =>
    obtain ⟨j,u,hj,hu,hOrigin⟩ := bSelectorWordNeedsAOrC hp canonical guarded hpre rfl Q hQ c R rfl rfl
    cases hOrigin with
    | viaA d L R hd hW =>
      exact ⟨j,_,by omega,hu,Or.inr
        (aSelectorOddSourceFilters hu canonical guarded (fun t ht v hv => ho t (by omega) v hv)
          Q hQ d L R rfl hd hW)⟩
    | viaC R =>
      have hne : Q≠[] := by cases hQ <;> simp
      obtain ⟨t,ht,u,hu,hm,hU⟩ := cOneTailHasEarlierE hu canonical guarded rfl Q rfl hne
      by_cases hK : LeftKeyBase Q
      · have hscope := oddLeftKeyScopeBeforeUnpairedWriter hu canonical guarded
          (fun m hm v hv => ho m (by omega) v hv) (fun m hm v hv => hw m (by omega) v hv)
        have hnone := oddLeftKeyNeverAtEInScope u hm hscope
        rcases hU with hU | hU <;> rw [hU] at hnone
        · exact (hnone (Or.inr (Or.inl ⟨rfl,hK⟩))).elim
        · exact (hnone (Or.inr (Or.inr (Or.inl ⟨rfl,hK⟩)))).elim
      · exact ⟨t,u,by omega,hu,Or.inl ⟨hm,Q,hQ,Or.inr (Or.inr ⟨hK,hU⟩)⟩⟩

#print axioms selectorFirstWriterNeedsEarlierEOrA
def ASecondSourceOlder (s : Config) : Prop :=
  s.mode=.mAR ∧ (∃ k L, s.L=(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,k)::L) ∧
    ∃ R, s.R=(.O,0)::(.W,0)::(.O,1)::R

private theorem selectorMultiZeroNotW (c : Nat) (L : List (TokL × Nat)) :
    ¬WordLeft (pushZL (c+2) L) := by
  rcases h : pushZ1L L with _ | ⟨⟨t,d⟩,T⟩
  · rw [pushZL,h]
    simp [WordLeft]
  cases t <;> rw [pushZL,h] <;> simp [WordLeft]

private theorem leftZeroToWOneZOne (L : List (TokL × Nat)) (k : Nat) (T : List (TokL × Nat))
    (h : pushZ1L L=(.W,0)::(.Z,0)::(.W,k)::T) :
    L=(.O,1)::(.Z,0)::(.W,k)::T := by
  rcases L with _ | ⟨⟨t,d⟩,L⟩
  · cases h
  cases t with
  | W => cases h
  | Z => cases h
  | O =>
    rcases d with _ | _ | d
    · cases h
    · exact congrArg (fun T => (.O,1)::T) (pushOneWordExactTail 0 L _ h)
    · cases h

set_option maxHeartbeats 2600000 in
theorem aSecondSourceNeedsBTwoZ {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hA : ASelectorSecondSource s) :
    ∃ i k L R, i+1=n ∧ MacroAt i
      ⟨.mBR,(.O,1)::(.Z,0)::(.W,k)::L,(.O,0)::(.Z,0)::(.W,0)::(.O,1)::R⟩ := by
  obtain ⟨hm,⟨T,hl,hT⟩,R,hr⟩ := hA
  obtain ⟨k,L,rfl⟩ := leftKeyBaseShape T hT
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hA := aLeftFromRoot p hre
    have hAO := aAtLeastTwoHasRightOFromRoot p hre guarded
    have hC := cNoLongLeftFromRoot p hre canonical guarded
    have hCZ := cNoZeroLeftFromRoot p hre canonical guarded
    have hE := eRightFromRoot p hre guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨j,U,hU⟩ := hA rfl
      cases j with
      | zero =>
        change T=_ at hU
        subst T
        have aux (n : Nat) (T : List (TokL × Nat)) :
            pushOL 1 (pushWL (n+1) (pushWL 1 T)) ≠ (.O,0)::(.W,0)::(.Z,0)::(.W,k)::L := by
          intro h
          obtain ⟨_,_,hQ⟩ := wPushAgainLong n T
          rw [hQ] at h
          cases h
        exact (aux _ _ hl).elim
      | succ j =>
        obtain ⟨c,U,hU'⟩ := hAO rfl ⟨j,U,hU⟩
        cases hU'
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (simp at hl; done)
        | (have hZ := pushOL1SingleExposes _ _ hl
           have aux (c : Nat) (S : List (TokL × Nat))
               (hZ : pushZL (c+1) S=(.W,0)::(.Z,0)::(.W,k)::L) :
               c=0 ∧ S=(.O,1)::(.Z,0)::(.W,k)::L := by
             cases c with
             | zero => exact ⟨rfl,leftZeroToWOneZOne _ _ _ hZ⟩
             | succ c => exact (selectorMultiZeroNotW c S ⟨_,_,hZ⟩).elim
           obtain ⟨rfl,rfl⟩ := aux _ _ hZ
           dsimp only at hr
           rw [hr] at hp
           exact ⟨i,k,L,R,rfl,hp⟩)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hCZ rfl ⟨_,_,rfl⟩).elim
        | exact (hC rfl ⟨_,_,rfl⟩).elim
        | exact (pushOL3NotSingle _ _ hl).elim
        | (simp at hl)
    | mEL =>
      obtain ⟨v,Q,hQ⟩ := hE rfl
      change S=_ at hQ
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [pushOR,pushZ1R] at hr;done)
        | (dsimp only at hr
           rw [hr] at hp
           obtain ⟨_,_,_,_,_,_,_,hsum⟩ :=
             eNonresetOHeadNeedsBareWord hp canonical guarded rfl _ 0 1 _ R rfl rfl
           omega)
    | mFL => macro_cases hs into s <;> contradiction

theorem aSecondSourceNeedsOlderA {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hA : ASelectorSecondSource s) :
    ∃ i u, i+3=n ∧ MacroAt i u ∧ ASecondSourceOlder u := by
  obtain ⟨i,k,L,R,hi,hB⟩ := aSecondSourceNeedsBTwoZ h canonical guarded hA
  obtain ⟨j,hj,hF⟩ := bWithRightPairZeroWordNeedsFOne hB canonical guarded
    (fun z hz u hu => ho z (by omega) u hu) rfl _ 0 _ rfl rfl
  obtain ⟨l,hl,hA'⟩ := fOneRightZeroWordNeedsA hF canonical guarded
    (fun z hz u hu => ho z (by omega) u hu) rfl _ 0 _ rfl rfl
  exact ⟨l,_,by omega,hA',rfl,⟨k,L,rfl⟩,_,rfl⟩

#print axioms aSecondSourceNeedsOlderA
private theorem leftTailZToSingleZero (e c : Nat) (T U : List (TokL × Nat))
    (hv : validSideL ((.Z,c)::T)=true) (h : tailZL e T=(.Z,0)::U) :
    e=1 ∧ T=U := by
  rcases e with _ | _ | e
  · change T=_ at h
    subst T
    exact (adjacentL c 0 U hv).elim
  · exact ⟨rfl,(List.cons.inj h).2⟩
  · cases h

private theorem leftZeroToPairOne (L T : List (TokL × Nat))
    (h : pushZ1L L=(.Z,0)::(.O,0)::T) : L=(.O,0)::T := by
  rcases L with _ | ⟨⟨t,c⟩,L⟩
  · cases h
  cases t with
  | W => cases h
  | Z => cases h
  | O =>
    rcases c with _ | _ | c
    · exact (List.cons.inj h).2
    · obtain ⟨_,_,hU⟩ := wLeftPositive 0 L
      change pushWL 1 L=_ at h
      rw [hU] at h
      cases h
    · cases h

private theorem fOOneToBOneZWordInverse (Q : List (TokL × Nat)) (S : List (TokR × Nat)) (u : Config)
    (k : Nat) (L : List (TokL × Nat)) (hv : validSideL ((.O,0)::Q)=true) (hl : u.L=(.O,0)::(.Z,0)::(.W,k)::L)
    (hs : stepMacro ⟨.mFL,(.O,0)::Q,S⟩=some u) :
    Q=(.Z,1)::(.W,k)::L := by
  macro_cases hs into u <;> try contradiction
  all_goals first
    | (simp at hl;done)
    | exact (pushOL3NotSingle _ _ hl).elim
    | (rename_i _ e T
       have hZ := pushOL1SingleExposes _ _ hl
       rcases e with _ | _ | e
       · change T=_ at hZ
         rw [hZ] at hv
         exact (adjacentL 0 0 ((.W,k)::L) (validAfterOZ 0 0 _ hv)).elim
       · exact congrArg (fun T => (.Z,1)::T) (List.cons.inj hZ).2
       · cases hZ)

set_option maxHeartbeats 2600000 in
theorem aSecondOlderNeedsPairedF {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hA : ASecondSourceOlder s) :
    ∃ i k L R, i+2=n ∧ MacroAt i
      ⟨.mFL,(.O,0)::(.Z,1)::(.W,k)::L,(.Z,0)::(.O,0)::(.W,0)::(.O,1)::R⟩ := by
  obtain ⟨hm,⟨k,L,hl⟩,R,hr⟩ := hA
  obtain ⟨i,p,hi,hp,hP⟩ := aOneOneNeedsPairedBOrLongE h canonical guarded ho hm _ _ hl (by simp) hr
  have hre := macroAtReach hp
  have hv := (canonical _ hre).1
  cases hP with
  | bareE d T S hz =>
    obtain ⟨rfl,rfl⟩ := leftTailZToSingleZero _ _ _ _ hv hz
    exact (hpair i (by omega) _ hp (Or.inl (Or.inl (by decide)))).elim
  | oneE d T S hz =>
    obtain ⟨rfl,rfl⟩ := leftTailZToSingleZero _ _ _ _ (validAfterOZ _ _ _ hv) hz
    exact (hpair i (by omega) _ hp (Or.inr (Or.inl (Or.inl (by decide))))).elim
  | paired T S hz =>
    have hstep := macroAtStepTo hp (hi.symm ▸ h)
    simp only [stepMacro,Option.some.injEq] at hstep
    have hR' := (congrArg GLCState.R hstep).trans hr
    have hS := (List.cons.inj hR').2
    subst S
    have hT := leftZeroToPairOne _ _ hz
    subst T
    obtain ⟨j,U,hj,hF⟩ := bRightPairNeedsFOrigins hp canonical guarded (fun z hz u hu => ho z (by omega) u hu) rfl _ rfl
    rcases hF with hF | hF
    · have hstep := macroAtStepTo hF (hj.symm ▸ hp)
      have hU := fOOneToBOneZWordInverse U _ _ k L (canonical _ (macroAtReach hF)).1 rfl hstep
      subst U
      exact ⟨j,k,L,R,by omega,hF⟩
    · exact (fThreeCannotHaveRightWord hF canonical guarded (fun z hz u hu => ho z (by omega) u hu)
        rfl _ rfl ⟨0,_,rfl⟩).elim

#print axioms aSecondOlderNeedsPairedF
private theorem bZToTwoWord (c k : Nat) (L T : List (TokL × Nat)) (R : List (TokR × Nat))
    (hB : ¬BadBZeroWrite ⟨.mBR,L,(.O,c)::R⟩)
    (h : pushZL (c+1) L=(.Z,1)::(.W,k)::T) :
    (c=1 ∧ L=(.W,k)::T) ∨ (c=0 ∧ L=(.Z,0)::(.W,k)::T) := by
  rcases L with _ | ⟨⟨t,d⟩,L⟩
  · rcases c with _ | _ | c <;> cases h
  cases t with
  | W =>
    rcases c with _ | _ | c
    · cases h
    · exact Or.inl ⟨rfl,(List.cons.inj h).2⟩
    · cases h
  | Z =>
    have hz : d+1+c=1 := by
      cases c with
      | zero => exact (Prod.mk.inj (List.cons.inj h).1).2
      | succ c => exact (Prod.mk.inj (List.cons.inj h).1).2
    have hc : c=0 := by omega
    have hd : d=0 := by omega
    subst c d
    exact Or.inr ⟨rfl,by rw [(List.cons.inj h).2]⟩
  | O =>
    cases c with
    | zero =>
      rcases d with _ | _ | d
      · cases h
      · obtain ⟨_,_,hW⟩ := wLeftPositive 0 L
        change pushWL 1 L=_ at h
        rw [hW] at h
        cases h
      · cases h
    | succ c => exact (hB ⟨rfl,⟨d,L,rfl⟩,c,R,rfl⟩).elim

set_option maxHeartbeats 2600000 in
theorem fSecondPairedNeedsBWordFold {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mFL) (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.Z,1)::(.W,k)::L) (hr : s.R=(.Z,0)::(.O,0)::(.W,0)::(.O,1)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mBR,(.W,k)::L,(.O,1)::(.W,1)::(.O,1)::R⟩ := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hv := (canonical _ hre).2
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hB := root_not_bad_b_zero_write _ hre canonical guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨rfl,rfl⟩ := restoreLongerOneAny _ _ _ hv hr
      exact (aOneZTailNoLongRight hp canonical guarded hpre rfl ((.W,k)::L) 1 0 _ hl rfl).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      have hv' := rightClockValidTail _ _ hv
      obtain ⟨rfl,rfl⟩ := restoreLongerWordAny _ 0 _ _ hv' hr
      have hZ := pushOL1SingleExposes _ _ hl
      rcases bZToTwoWord _ k _ L _ hB hZ with ⟨rfl,hT⟩ | ⟨rfl,hT⟩
      · rw [hT] at hp
        exact ⟨i,rfl,hp⟩
      · rw [hT] at hp
        obtain ⟨_,Q,_,_,hR⟩ := bLeftZeroNeedsCOne hp canonical guarded hpre rfl 0 ((.W,k)::L) rfl
        cases hR
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨c,U,hU,hc⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
      change T=_ at hU
      subst T
      rcases hc with rfl | rfl <;> macro_cases hs into s <;> contradiction

set_option maxHeartbeats 2600000 in
theorem bSecondWordFoldNeedsC {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.W,k)::L) (hr : s.R=(.O,1)::(.W,1)::(.O,1)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mCL,(.O,0)::(.W,k)::L,(.O,0)::(.W,1)::(.O,1)::R⟩ := by
  cases h with
  | root => cases hr
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have old := rightWordOneScopeBeforeShort hp canonical guarded hpre
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (oNotWord _ (oPushPositive 0 _) ⟨_,_,hl⟩).elim
        | (have hRt := pushRightOneLongInverse _ _ _ hr
           rw [hRt] at old
           cases old with | none _ hN => exact (hN (Or.inl trivial)).elim)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (oNotWord _ (oPushPositive 1 _) ⟨_,_,hl⟩).elim
        | (have hRt := pushRightOneLongInverse _ _ _ hr
           rw [hRt] at old
           cases old with
           | none _ hN => exact (hN (Or.inr (Or.inl trivial))).elim
           | inB => contradiction)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      have hR := pushRightOneLongInverse _ _ _ hr
      dsimp only at hl
      rw [hl,hR] at hp
      exact ⟨i,rfl,hp⟩
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨d,U,hU,hd⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
      change T=_ at hU
      subst T
      rcases hd with rfl | rfl <;> macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (oNotWord _ (oPushPositive 0 _) ⟨_,_,hl⟩).elim
        | exact (oNotWord _ (oPushPositive 2 _) ⟨_,_,hl⟩).elim
        | (simp at hl)

#print axioms fSecondPairedNeedsBWordFold
#print axioms bSecondWordFoldNeedsC
theorem cOneWTwoRightNeedsBareE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mCL) (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.W,k)::L) (hr : s.R=(.O,0)::(.W,1)::(.O,1)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.O,0)::(.W,k)::L,(.W,1)::(.O,1)::R⟩ := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    obtain ⟨he,hL⟩ := cOneTailFromE p s ((.W,k)::L)
      (aLeftFromRoot _ hre)
      (fun hm hL => bOneWithTailFromRoot _ _ hre canonical hm hL (by simp))
      (cNoLongLeftFromRoot _ hre canonical guarded) hs hm hl
    obtain ⟨d,U,hU⟩ := eRightFromRoot p hre guarded he
    rcases p with ⟨m,T,S⟩
    change m=.mEL at he
    change S=_ at hU
    subst m S
    rcases hL with hL | hL
    · change T=_ at hL
      subst T
      simp only [stepMacro,Option.some.injEq] at hs
      have hR' := (congrArg GLCState.R hs).trans hr
      change pushOR 1 ((.W,d)::U)=(.O,0)::(.W,1)::(.O,1)::R at hR'
      have hS := pushRightOneInv _ _ hR'
      rw [hS] at hp
      exact ⟨i,rfl,hp⟩
    · change T=_ at hL
      subst T
      simp only [stepMacro,Option.some.injEq] at hs
      have hR' := (congrArg GLCState.R hs).trans hr
      cases hR'

private theorem cWTwoOTwoRightInverse (S R : List (TokR × Nat))
    (hO : StartsO S) (h : pushZ1R (pushOR 1 S)=(.W,1)::(.O,1)::R) :
    S=(.O,0)::(.W,0)::(.O,1)::R := by
  obtain ⟨a,T,rfl⟩ := hO
  cases a with
  | zero =>
    change pushWR 1 T=_ at h
    exact congrArg (fun T => (.O,0)::T) (pushOneWordLongInverse 0 1 T R h)
  | succ a => cases h

set_option maxHeartbeats 2600000 in
theorem ePairWTwoOTwoNeedsCOrigins {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mEL) (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.Z,0)::(.O,0)::(.W,k)::L) (hr : s.R=(.W,1)::(.O,1)::R) :
    (∃ i, i+1=n ∧ MacroAt i ⟨.mCL,(.O,1)::(.Z,0)::(.O,0)::(.W,k)::L,(.O,0)::(.W,0)::(.O,1)::R⟩) ∨
    (∃ i, i+2=n ∧ MacroAt i ⟨.mCL,(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,k)::L,(.O,2)::R⟩) := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hc := cNoLongLeftFromRoot p hre canonical guarded
    have he := eRightFromRoot p hre guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR => macro_cases hs into s <;> contradiction
    | mBR => macro_cases hs into s <;> contradiction
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hc rfl ⟨_,_,rfl⟩).elim
        | (have hS := cWTwoOTwoRightInverse _ _ (cGuardRightO _ _ hg) hr
           dsimp only at hS hl
           rw [hS,hl] at hp
           exact Or.inl ⟨i,rfl,hp⟩)
    | mEL =>
      obtain ⟨v,Q,hQ⟩ := he rfl
      change S=_ at hQ
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (change (.W,_)::(.Z,0)::(.W,v)::Q=_ at hr; cases hr)
        | (rename_i _ j T
           change (.W,v+j+1)::Q=(.W,1)::(.O,1)::R at hr
           have hc := (Prod.mk.inj (List.cons.inj hr).1).2
           have hQ := (List.cons.inj hr).2
           obtain rfl : v=0 := by omega
           obtain rfl : j=0 := by omega
           dsimp only at hl
           rw [hQ,hl] at hp
           have hn : ¬ZeroRight ((.O,1)::R) := by rintro ⟨_,_,he⟩; cases he
           obtain ⟨j,q,hj,hq,hc,hL,hRight⟩ :=
             eSingletonWordNoResetNeedsC hp canonical guarded rfl _ _ hn rfl rfl
           have hqe := macroAtReach hq
           have hS := cWOneORightInverse q.R R 1 (by
             have hG := guarded q hqe
             rw [hc] at hG
             exact cGuardRightO _ _ hG) (canonical _ hqe).2 hRight
           rcases q with ⟨m,L,S⟩
           change m=.mCL at hc
           change L=_ at hL
           change S=_ at hS
           subst m L S
           exact Or.inr ⟨j,by omega,hq⟩)
    | mFL => macro_cases hs into s <;> contradiction

#print axioms cOneWTwoRightNeedsBareE
#print axioms ePairWTwoOTwoNeedsCOrigins
theorem aZRightWordBelowOneIsLong {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mAR) (L : List (TokL × Nat)) (a b : TokL × Nat)
    (hl : s.L=(.O,0)::a::b::L) (d : Nat) (R : List (TokR × Nat)) (hr : s.R=(.Z,d)::R) :
    ∃ k T, s.L=(.O,0)::(.W,k+1)::T := by
  obtain ⟨i,j,p,_,hp,ha,hR,hj,hs⟩ :=
    aZeroRightWithLeftTailComesFromA h canonical guarded hm L a b hl d R hr
  have hre := macroAtReach hp
  obtain ⟨c,T,hT⟩ := aLeftFromRoot p hre ha
  have hc : c=0 := by
    cases c with
    | zero => rfl
    | succ c =>
      obtain ⟨d,U,hU⟩ := aAtLeastTwoHasRightOFromRoot p hre guarded ha ⟨c,T,hT⟩
      rw [hR] at hU
      cases hU
  subst c
  rcases p with ⟨m,U,S⟩
  change m=.mAR at ha
  change U=_ at hT
  change S=_ at hR
  subst m U S
  have hbool : (j%2 == 0)=false := by simp [hj]
  simp only [stepMacro,hbool,Bool.false_eq_true,ite_false,Option.some.injEq] at hs
  obtain ⟨k,U,hU⟩ := wPushAgainLong (2*(j/2)) T
  have hstep := (congrArg GLCState.L hs).symm
  change s.L=pushOL 1 (pushWL (2*(j/2)+1) (pushWL 1 T)) at hstep
  rw [hU] at hstep
  exact ⟨k,U,hstep⟩

set_option maxHeartbeats 2600000 in
theorem bOHeadLongRightZeroNeedsFOne {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (hl : OTop s.L) (d : Nat) (R : List (TokR × Nat))
    (hr : s.R=(.O,0)::(.Z,d+1)::R) :
    ∃ i T, i+1=n ∧ MacroAt i ⟨.mFL,(.O,0)::T,(.Z,d+1)::R⟩ ∧
      stepMacro ⟨.mFL,(.O,0)::T,(.Z,d+1)::R⟩=some s := by
  cases h with
  | root => change []=_ at hr; cases hr
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hRL := rightLanguageBeforeObstruction hp canonical guarded hpre
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr; rw [hr] at hRL; exact (badZORightAtA _ _ _ _ hRL).elim)
        | exact (aWordLeftNonO _ _ hl).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp [OTop] at hl;done)
        | (dsimp only at hr; rw [hr] at hRL
           exact (badSecondZORightAtB _ _ _ _ _ hRL).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      have hR := pushRightOneInv _ _ hr
      obtain ⟨c,T,hT⟩ := cGuardRightO _ _ hg
      change S=_ at hT
      rw [hR] at hT
      cases hT
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨j,T,hT,hj⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
      change L=_ at hT
      subst L
      have hn := fNoORightForKey _ _ hg
      rcases hj with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 T S s rfl hs
        have hS := pushRightOneInv _ _ (hproj.symm.trans hr)
        change S=_ at hS
        subst S
        exact ⟨i,T,rfl,hp,hs⟩
      · obtain ⟨_,hproj⟩ := fRightProj 2 T S s rfl hs
        change s.R=pushOR 1 (push01PairsR 1 S) at hproj
        rw [fPairWrite _ hn,hr] at hproj
        cases hproj

private theorem fOOneToBOneWordInverse (Q : List (TokL × Nat)) (S : List (TokR × Nat)) (u : Config)
    (k : Nat) (L : List (TokL × Nat)) (hl : u.L=(.O,0)::(.W,k)::L)
    (hs : stepMacro ⟨.mFL,(.O,0)::Q,S⟩=some u) :
    Q=(.Z,0)::(.W,k)::L := by
  macro_cases hs into u <;> try contradiction
  all_goals first
    | (simp at hl;done)
    | exact (pushOL3NotSingle _ _ hl).elim
    | (rename_i _ e T
       have hZ := pushOL1SingleExposes _ _ hl
       cases e with
       | zero => exact congrArg (fun T => (.Z,0)::T) hZ
       | succ e => cases hZ)

private theorem selectorZOneNeverO (L T : List (TokL × Nat)) :
    pushZ1L L ≠ (.O,0)::T := by
  intro h
  rcases L with _ | ⟨⟨t,d⟩,L⟩
  · cases h
  cases t with
  | W => cases h
  | Z => cases h
  | O =>
    rcases d with _ | _ | d
    · cases h
    · obtain ⟨j,U,hU⟩ := wLeftPositive 0 L
      change pushWL 1 L=_ at h
      rw [hU] at h
      cases h
    · cases h

private theorem pushManyZerosNeverX (c : Nat) (L T : List (TokL × Nat)) :
    pushZL (c+2) L ≠ (.Z,0)::(.O,0)::T := by
  intro h
  rcases hh : pushZ1L L with _ | ⟨⟨t,d⟩,L⟩
  · rw [pushZL,hh] at h; cases h
  cases t <;> rw [pushZL,hh] at h
  · cases h
  · cases h
    exact selectorZOneNeverO _ _ hh
  · cases h

set_option maxHeartbeats 2600000 in
theorem cDirectSecondRareNeedsB {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mCL) (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.Z,0)::(.O,0)::(.W,k)::L)
    (hr : s.R=(.O,0)::(.W,0)::(.O,1)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mBR,(.O,0)::(.W,k)::L,(.O,0)::(.Z,2)::(.W,0)::(.O,1)::R⟩ := by
  obtain ⟨i,u,hi,hu,hInput⟩ := cTwoEntryHasEarlierAB h canonical guarded hm _ hl
  have hs := macroAtStepTo hu (hi.symm ▸ h)
  have hre := macroAtReach hu
  cases hInput with
  | fromA d S =>
    simp only [stepMacro,Option.some.injEq] at hs
    have hR := (congrArg GLCState.R hs).trans hr
    have hS := pushRightOneInv _ _ hR
    obtain ⟨rfl,rfl⟩ := ndTailZRToWord _ _ _ _ hS
    obtain ⟨j,T,hT⟩ := aZRightWordBelowOneIsLong hu canonical guarded rfl _ _ _ rfl _ _ rfl
    cases hT
  | fromBNonOne S hn =>
    rcases S with _ | ⟨⟨t,z⟩,S⟩
    · simp [stepMacro] at hs
      subst s
      cases hr
    cases t with
    | O => cases hn
    | Z => exact (bRootRightNotZero _ hre canonical rfl ⟨_,_,rfl⟩).elim
    | W =>
      simp only [stepMacro,Option.some.injEq] at hs
      exact (pushRightThreeNotOne _ _ ((congrArg GLCState.R hs).trans hr)).elim
  | fromBWrite c z U S hL =>
    simp only [stepMacro,Option.some.injEq] at hs
    have hR := (congrArg GLCState.R hs).trans hr
    have hS := pushRightOneInv _ _ hR
    obtain ⟨rfl,rfl⟩ := ndTailZRToWord _ _ _ _ hS
    cases c with
    | zero =>
      have hU := pushZOneXInverse _ _ hL
      subst U
      exact ⟨i,hi,hu⟩
    | succ c => exact (pushManyZerosNeverX _ _ _ hL).elim

set_option maxHeartbeats 2600000 in
theorem ePairWTwoOTwoDirectCImpossible {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hm : s.mode=.mCL)
    (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.Z,0)::(.O,0)::(.W,k)::L) (hr : s.R=(.O,0)::(.W,0)::(.O,1)::R) :
    False := by
  obtain ⟨i,hi,hB⟩ := cDirectSecondRareNeedsB h canonical guarded hm k L R hl hr
  obtain ⟨j,T,hj,hF,hs⟩ := bOHeadLongRightZeroNeedsFOne hB canonical guarded (fun z hz u hu => ho z (by omega) u hu)
    rfl ⟨0,_,rfl⟩ 1 _ rfl
  have hT := fOOneToBOneWordInverse T _ _ k L rfl hs
  subst T
  obtain ⟨l,hl',hA⟩ := fLongRightZeroNeedsA hF canonical guarded (fun z hz u hu => ho z (by omega) u hu)
    rfl _ 1 _ rfl rfl
  obtain ⟨a,p,ha,hp,hP⟩ := aOneOneNeedsPairedBOrLongE hA canonical guarded (fun z hz u hu => ho z (by omega) u hu)
    rfl _ _ rfl (by simp) rfl
  have hstep := macroAtStepTo hp (ha.symm ▸ hA)
  have hre := macroAtReach hp
  cases hP with
  | paired T' S hz =>
    have hz' : pushZL 1 T'=(.Z,0)::(.W,k)::L := hz
    obtain ⟨_,hT'⟩ := bZWriteBeforeFZWord 0 k T' L (Or.inl rfl)
      (by change pushOL 1 (pushZL 1 T')=_; rw [hz']; rfl)
    exact bWordLeftCannotRightPairOnShort hp canonical guarded (fun z hz u hu => ho z (by omega) u hu)
      rfl ⟨_,_,hT'⟩ ⟨S,rfl⟩
  | bareE d T' S hz =>
    obtain ⟨v,U,hU⟩ := eRightFromRoot _ hre guarded rfl
    dsimp only at hU
    subst S
    simp [stepMacro,pushOR] at hstep
  | oneE d T' S hz =>
    obtain ⟨v,U,hU⟩ := eRightFromRoot _ hre guarded rfl
    dsimp only at hU
    subst S
    simp [stepMacro,pushOR,pushZ1R] at hstep

#print axioms ePairWTwoOTwoDirectCImpossible
theorem cTwoWithRightThreeNeedsBWord {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mCL) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::L) (hr : s.R=(.O,2)::R) :
    ∃ i d S, i+1=n ∧ MacroAt i ⟨.mBR,(.O,1)::L,(.W,d)::S⟩ := by
  obtain ⟨i,u,hi,hu,hInput⟩ := cTwoEntryHasEarlierAB h canonical guarded hm _ hl
  have hs := macroAtStepTo hu (hi.symm ▸ h)
  have hre := macroAtReach hu
  have hpre : NoAShortObstructionBefore i := fun j hj p hp => ho j (by omega) p hp
  have hRV := rightLanguageBeforeObstruction hu canonical guarded hpre
  cases hInput with
  | fromA d S =>
    simp only [stepMacro,Option.some.injEq] at hs
    have hR := (congrArg GLCState.R hs).trans hr
    exact (ndNoLongOneAfterZ _ _ 1 _ _ (pureAList _ _ hRV) hR).elim
  | fromBNonOne S hn =>
    rcases S with _ | ⟨⟨t,z⟩,S⟩
    · simp [stepMacro] at hs
      subst s
      cases hr
    cases t with
    | O => cases hn
    | Z => exact (bRootRightNotZero _ hre canonical rfl ⟨_,_,rfl⟩).elim
    | W => exact ⟨i,z,S,hi,hu⟩
  | fromBWrite c z U S hL =>
    simp only [stepMacro,Option.some.injEq] at hs
    have hR := (congrArg GLCState.R hs).trans hr
    exact (ndNoLongOneAfterZ _ _ 1 _ _ (ndBLongZPure _ _ _ _ hRV) hR).elim

private theorem selectorZeroToWOneX (L T : List (TokL × Nat))
    (h : pushZ1L L=(.W,0)::(.Z,0)::(.O,0)::T) :
    L=(.O,1)::(.Z,0)::(.O,0)::T := by
  rcases L with _ | ⟨⟨t,d⟩,L⟩
  · cases h
  cases t with
  | W => cases h
  | Z => cases h
  | O =>
    rcases d with _ | _ | d
    · cases h
    · exact congrArg (fun T => (.O,1)::T) (pushOneWordExactTail 0 L _ h)
    · cases h

set_option maxHeartbeats 2600000 in
theorem bTwoWordXWordNeedsBLongZero {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hm : s.mode=.mBR)
    (L : List (TokL × Nat)) (d : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.W,0)::(.Z,0)::(.O,0)::L) (hr : s.R=(.W,d)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mBR,(.O,1)::(.Z,0)::(.O,0)::L,(.O,0)::(.Z,1)::(.W,d)::R⟩ := by
  cases h with
  | root => cases hr
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hS (hm : p.mode=.mAR ∨ p.mode=.mFL) :=
      shortAFBeforeObstruction hp canonical guarded (fun j hj u hu => ho j (by omega) u hu) hm
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | exact (ndRightPushOneNotWord _ _ _ hr).elim
        | (obtain ⟨a,U,hU,ha⟩ := hS (Or.inl rfl)
           change T=_ at hU
           subst T
           rcases ha with rfl | rfl
           · change (.O,1)::U=_ at hl
             have hU := (List.cons.inj hl).2
             subst U
             obtain ⟨k,Q,hQ⟩ := aZRightWordBelowOneIsLong hp canonical guarded rfl _ _ _ rfl _ _ rfl
             cases hQ
           · cases hl)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ndRightPushOneNotWord _ _ _ hr).elim
        | (have hZ := pushTwoExactTail _ _ hl
           have aux (c : Nat) (U V : List (TokL × Nat))
               (hZ : pushZL (c+1) U=(.W,0)::(.Z,0)::(.O,0)::V) :
               c=0 ∧ U=(.O,1)::(.Z,0)::(.O,0)::V := by
             cases c with
             | zero => exact ⟨rfl,selectorZeroToWOneX _ _ hZ⟩
             | succ c => exact (selectorMultiZeroNotW c U ⟨_,_,hZ⟩).elim
           obtain ⟨rfl,rfl⟩ := aux _ _ _ hZ
           dsimp only at hr
           rw [hr] at hp
           exact ⟨i,rfl,hp⟩)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      exact (ndRightPushOneNotWord _ _ _ hr).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,U,hU,ha⟩ := hS (Or.inr rfl)
      change T=_ at hU
      subst T
      rcases ha with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 U S s rfl hs
        exact (ndRightPushOneNotWord _ _ _ (hproj.symm.trans hr)).elim
      · obtain ⟨_,hproj⟩ := fRightProj 2 U S s rfl hs
        exact (ndRightPushOneNotWord _ _ _ (hproj.symm.trans hr)).elim

theorem ePairWTwoOTwoOneStripCImpossible {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hm : s.mode=.mCL) (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,k)::L) (hr : s.R=(.O,2)::R) :
    False := by
  obtain ⟨i,d,S,hi,hB⟩ := cTwoWithRightThreeNeedsBWord h canonical guarded ho hm _ R hl hr
  obtain ⟨j,hj,hB'⟩ := bTwoWordXWordNeedsBLongZero hB canonical guarded (fun z hz u hu => ho z (by omega) u hu)
    rfl ((.W,k)::L) d S rfl rfl
  obtain ⟨l,T,hl',hF,hs⟩ := bOHeadLongRightZeroNeedsFOne hB' canonical guarded (fun z hz u hu => ho z (by omega) u hu)
    rfl ⟨1,_,rfl⟩ 0 _ rfl
  have hT := fTwoLeftComesFromX T _ _ _ (canonical _ (macroAtReach hF)).1 hs rfl
  subst T
  exact hpair l (by omega) _ hF (Or.inr (Or.inl (Or.inr trivial)))

theorem ePairWTwoOTwoAbsent {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hm : s.mode=.mEL) (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.Z,0)::(.O,0)::(.W,k)::L) (hr : s.R=(.W,1)::(.O,1)::R) :
    False := by
  rcases ePairWTwoOTwoNeedsCOrigins h canonical guarded hm k L R hl hr with ⟨i,hi,hC⟩ | ⟨i,hi,hC⟩
  · exact ePairWTwoOTwoDirectCImpossible hC canonical guarded
      (fun z hz u hu => ho z (by omega) u hu) rfl k L R rfl rfl
  · exact ePairWTwoOTwoOneStripCImpossible hC canonical guarded
      (fun z hz u hu => ho z (by omega) u hu) (fun z hz u hu => hpair z (by omega) u hu) rfl k L R rfl rfl

#print axioms ePairWTwoOTwoAbsent
theorem aSecondSourceAbsentBeforePair {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L)) : ¬ASelectorSecondSource s := by
  intro hA
  obtain ⟨i,u,hi,hu,huA⟩ := aSecondSourceNeedsOlderA h canonical guarded ho hA
  obtain ⟨j,k,L,R,hj,hF⟩ := aSecondOlderNeedsPairedF hu canonical guarded
    (fun z hz q hq => ho z (by omega) q hq) (fun z hz q hq => hpair z (by omega) q hq) huA
  obtain ⟨l,hl,hB⟩ := fSecondPairedNeedsBWordFold hF canonical guarded
    (fun z hz q hq => ho z (by omega) q hq) rfl k L R rfl rfl
  obtain ⟨m,hm,hC⟩ := bSecondWordFoldNeedsC hB canonical guarded
    (fun z hz q hq => ho z (by omega) q hq) rfl k L R rfl rfl
  obtain ⟨a,ha,hE⟩ := cOneWTwoRightNeedsBareE hC canonical guarded rfl k L R rfl rfl
  exact ePairWTwoOTwoAbsent hE canonical guarded (fun z hz q hq => ho z (by omega) q hq)
    (fun z hz q hq => hpair z (by omega) q hq) rfl k L R rfl rfl

theorem eLongSelectorNeedsEarlierEWriter {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hw : MacroPrefixAvoids n FUnpairedOddKeyWriter)
    (hL : ELongASelectorLeft s.L) :
    ∃ i p, i<n ∧ MacroAt i p ∧ SelectorEarlierE p := by
  have hh : HasSelectorLongZeroPayload SelectorPayload s.L := by
    generalize hEq : s.L = U at hL ⊢
    cases hL with
    | bareZ3 T hK =>
      obtain ⟨k,L,rfl⟩ := leftKeyBaseShape T hK
      exact Or.inl (.key k L)
    | oneZ3 T hK =>
      obtain ⟨k,L,rfl⟩ := leftKeyBaseShape T hK
      exact Or.inr (Or.inl (.key k L))
    | bareW2 k L => exact Or.inl (.twoWords k L)
    | oneW2 k L => exact Or.inr (Or.inl (.twoWords k L))
    | bareEven j T hj hK => exact Or.inl (.wordEven j T hj hK)
    | oneEven j T hj hK => exact Or.inr (Or.inl (.wordEven j T hj hK))
  obtain ⟨i,p,hi,hp,hP | hA⟩ := selectorFirstWriterNeedsEarlierEOrA h canonical guarded ho hw hh
  · exact ⟨i,p,hi,hp,hP⟩
  · exact (aSecondSourceAbsentBeforePair hp canonical guarded (fun z hz q hq => ho z (by omega) q hq)
      (fun z hz q hq => hpair z (by omega) q hq) hA).elim

theorem cNoResetClockNeedsEarlierRawSweepOrLargeE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ CSweepTo SelectorEarlierELeft p) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) := by
  rcases cNoResetClockNeedsUnpairedFOrLargeE h canonical guarded ho hpair hwide hC hm k t b L R ht hl hr with
    ⟨i,p,hi,hpi,hFi,_⟩ | he
  · obtain ⟨m,p,hmle,hp,hF,hmin⟩ := firstUnpairedWriterThrough i ⟨p,hpi,hFi⟩
    obtain ⟨j,u,hj,hu,hA⟩ := unpairedOddWriterNeedsAOne hp canonical guarded (fun z hz q hq => ho z (by omega) q hq) hF
    obtain ⟨l,v,hl',hv,hV⟩ := aOneSelectorNeedsPairedEvenOrLongE hu canonical guarded (fun z hz q hq => ho z (by omega) q hq) hA
    rcases hV with hB | ⟨hm,hE⟩
    · obtain ⟨a,w,ha,hw,hW⟩ := bPairedEvenNeedsEarlierOddWordB hv canonical guarded
        (fun z hz q hq => ho z (by omega) q hq) (fun z hz q hq => hmin z (by omega) q hq) hB
      obtain ⟨b,y,hb,hy,hLong⟩ := bOddWordNeedsEarlierALongSelector hw canonical guarded
        (fun z hz q hq => ho z (by omega) q hq) (fun z hz q hq => hmin z (by omega) q hq) hW
      obtain ⟨d,x,hd,hx,⟨ha',_,c,S,hR⟩⟩ := aThreeOddSelectorNeedsWTwoLong hy canonical guarded
        (fun z hz q hq => ho z (by omega) q hq) hLong
      obtain ⟨r,q,hq,hqr,hBad⟩ := aBuriedLongRightNeedsEarlierBWOneTwo hx canonical guarded
        (fun z hz u hu => ho z (by omega) u hu) ha' c 1 S hR
      exact (bWOneOTwoAbsentBeforeShort hqr canonical guarded (fun z hz u hu => ho z (by omega) u hu) hBad).elim
    · obtain ⟨a,w,ha,hw,hE'⟩ := eLongSelectorNeedsEarlierEWriter hv canonical guarded
        (fun z hz q hq => ho z (by omega) q hq) (fun z hz q hq => hpair z (by omega) q hq)
        (fun z hz q hq => hmin z (by omega) q hq) hE
      obtain ⟨b,y,hb,hy,hY⟩ := selectorEarlierEHasSweep hw canonical guarded hE'
      exact Or.inl ⟨b,y,by omega,hy,hY⟩
  · exact Or.inr he

#print axioms aSecondSourceAbsentBeforePair
#print axioms eLongSelectorNeedsEarlierEWriter
#print axioms cNoResetClockNeedsEarlierRawSweepOrLargeE
private theorem rawPushTwoNeverSingle (L T : List (TokL × Nat)) :
    pushOL 2 L ≠ (.O,0)::T := by
  intro h
  rcases L with _ | ⟨⟨t,d⟩,L⟩
  · cases h
  cases t <;> cases h

set_option maxHeartbeats 2600000 in
/-- A B with O1/Z1/word on the left cannot manufacture that prefix itself.
On the short prefix its preceding F already had the same word below Z2. -/
theorem bOneZWordNeedsEarlierFLongZero {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (k : Nat) (L : List (TokL × Nat))
    (hl : s.L=(.O,0)::(.Z,0)::(.W,k)::L) :
    ∃ i j R, i+1=n ∧ (j=0 ∨ j=2) ∧ MacroAt i ⟨.mFL,(.O,j)::(.Z,1)::(.W,k)::L,R⟩ := by
  cases h with
  | root => change [(TokL.O,0)] = _ at hl; cases hl
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hv := (canonical _ hre).1
    have hA := aLeftFromRoot p hre
    have hf := shortAFBeforeObstruction hp canonical guarded (fun z hz u hu => ho z (by omega) u hu)
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (obtain ⟨j,U,hU⟩ := hA rfl
           change T=_ at hU
           rw [hU] at hl
           cases hl)
        | exact (aWordLeftNonO _ _ ⟨0,_,hl⟩).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (rawPushTwoNeverSingle _ _ hl).elim
        | (simp at hl)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      dsimp only at hl
      rw [hl] at hv
      exact (adjacentL 0 0 _ hv).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨j,U,hU,hj⟩ := hf (Or.inr rfl)
      change T=_ at hU
      subst T
      have aux (c : Nat) (T : List (TokL × Nat))
          (hv : validSideL ((.O,j)::(.Z,c)::T)=true)
          (hz : tailZL c T=(.Z,0)::(.W,k)::L) :
          (.Z,c)::T = (.Z,1)::(.W,k)::L := by
        cases c with
        | zero =>
          change T=_ at hz
          subst T
          exact (adjacentL 0 0 ((.W,k)::L) (by simpa [validSideL] using hv)).elim
        | succ c =>
          cases c with
          | zero =>
            change (.Z,0)::T=_ at hz
            rw [(List.cons.inj hz).2]
          | succ c => cases hz
      rcases hj with rfl | rfl <;> macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hl;done)
        | exact (pushOL3NotSingle _ _ hl).elim
        | (have hz := pushOL1SingleExposes _ _ hl
           have hT := aux _ _ hv hz
           rw [hT] at hp
           exact ⟨i,_,S,rfl,by simp,hp⟩)

#print axioms bOneZWordNeedsEarlierFLongZero
section GenericRawX
variable {P : List (TokL × Nat) → Prop}

def ScopedXTop (P : List (TokL × Nat) → Prop) : List (TokL × Nat) → Prop
  | (.Z,0)::(.O,0)::Q => P Q
  | _ => False

def HasScopedX (P : List (TokL × Nat) → Prop) : List (TokL × Nat) → Prop
  | [] => False
  | a::L => ScopedXTop P (a::L) ∨ HasScopedX P L

private theorem rawXInTail (a : TokL × Nat) (L : List (TokL × Nat)) :
    HasScopedX P L → HasScopedX P (a::L) := Or.inr

private theorem rawXOverO (d : Nat) (L : List (TokL × Nat)) :
    HasScopedX P ((.O,d)::L) ↔ HasScopedX P L := by
  change (False ∨ _) ↔ _
  simp

private theorem rawXOverW (d : Nat) (L : List (TokL × Nat)) :
    HasScopedX P ((.W,d)::L) ↔ HasScopedX P L := by
  change (False ∨ _) ↔ _
  simp

private theorem rawXOverLongZ (d : Nat) (L : List (TokL × Nat)) :
    HasScopedX P ((.Z,d+1)::L) ↔ HasScopedX P L := by
  change (False ∨ _) ↔ _
  simp

private theorem rawXPushO (d : Nat) (L : List (TokL × Nat)) :
    HasScopedX P (pushOL d L) → HasScopedX P L := by
  cases d with
  | zero => exact id
  | succ d =>
    rcases L with _ | ⟨⟨t,k⟩,L⟩
    · exact (rawXOverO _ _).mp
    cases t with
    | O => exact fun h => (rawXOverO _ _).mpr ((rawXOverO _ _).mp h)
    | W => exact (rawXOverO _ _).mp
    | Z => exact (rawXOverO _ _).mp

private theorem rawXPushW (d : Nat) (L : List (TokL × Nat)) :
    HasScopedX P (pushWL d L) → HasScopedX P L := by
  cases d with
  | zero => exact id
  | succ d =>
    rcases L with _ | ⟨⟨t,k⟩,L⟩
    · exact (rawXOverW _ _).mp
    cases t with
    | W => exact fun h => (rawXOverW _ _).mpr ((rawXOverW _ _).mp h)
    | O => exact (rawXOverW _ _).mp
    | Z => exact (rawXOverW _ _).mp

private theorem rawXTailW (d k : Nat) (L : List (TokL × Nat)) :
    HasScopedX P (tailWL d L) → HasScopedX P ((.W,k)::L) := by
  cases d <;> simp [tailWL,rawXOverW]

private theorem rawXPairTail (k : Nat) (L : List (TokL × Nat))
    (hk : k>0) (hp : ¬ HasPairObstruction ((.Z,k)::L)) :
    ¬ ScopedXTop P ((.Z,0)::L) := by
  rcases L with _ | ⟨⟨t,j⟩,L⟩
  · intro h; cases h
  cases t with
  | Z => intro h; cases h
  | W => intro h; cases h
  | O =>
    cases j with
    | succ j => intro h; cases h
    | zero => exact fun _ => hp (Or.inl (Or.inl hk))

private theorem rawXTailZ (d k : Nat) (L : List (TokL × Nat)) (hk : d≤k)
    (hp : ¬ HasPairObstruction ((.Z,k)::L)) :
    HasScopedX P (tailZL d L) → HasScopedX P ((.Z,k)::L) := by
  cases d with
  | zero => exact Or.inr
  | succ d =>
    cases d with
    | zero => exact fun h => Or.inr (h.resolve_left (rawXPairTail _ _ (by omega) hp))
    | succ d => exact fun h => Or.inr ((rawXOverLongZ _ _).mp h)

private theorem rawXPushZ1 (L : List (TokL × Nat)) :
    HasScopedX P (pushZ1L L) → HasScopedX P L ∨ ∃ Q, L=(.O,0)::Q ∧ P Q := by
  rcases L with _ | ⟨⟨t,d⟩,L⟩
  · exact False.elim
  cases t with
  | Z => exact fun h => Or.inl (Or.inr ((rawXOverLongZ _ _).mp h))
  | W => exact fun h => Or.inl (h.resolve_left (by simp [ScopedXTop]))
  | O =>
    rcases d with _ | _ | d
    · intro h
      rcases h with h | h
      · exact Or.inr ⟨L,rfl,h⟩
      · exact Or.inl h
    · exact fun h => Or.inl (Or.inr (rawXPushW 1 L h))
    · exact fun h => Or.inl (Or.inr ((rawXOverO _ _).mp ((rawXOverW _ _).mp h)))

private theorem rawXPushZMany (d : Nat) (L : List (TokL × Nat)) (ho : ¬OTop L) :
    HasScopedX P (pushZL (d+2) L) → HasScopedX P L := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · exact False.elim
  cases t with
  | O => exact (ho ⟨k,L,rfl⟩).elim
  | Z => exact fun h => Or.inr ((rawXOverLongZ _ _).mp h)
  | W =>
    exact fun h => (rawXOverLongZ d ((.W,k)::L)).mp h

inductive ScopedXWriter (P : List (TokL × Nat) → Prop) : Config → Prop
  | bOne (Q : List (TokL × Nat)) (R : List (TokR × Nat)) :
      P Q → ScopedXWriter P ⟨.mBR,(.O,0)::Q,(.O,0)::R⟩
  | eThree (Q : List (TokL × Nat)) (R : List (TokR × Nat)) :
      P Q → ScopedXWriter P ⟨.mEL,(.O,2)::Q,R⟩

private theorem rawXBWriter (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hb : ¬BadBZeroWrite ⟨.mBR,L,(.O,d)::R⟩) (ht : HasScopedX P (pushZL (d+1) L)) :
    HasScopedX P L ∨ ScopedXWriter P ⟨.mBR,L,(.O,d)::R⟩ := by
  cases d with
  | zero =>
    rcases rawXPushZ1 L ht with h | ⟨Q,rfl,hQ⟩
    · exact Or.inl h
    · exact Or.inr (.bOne _ _ hQ)
  | succ d => exact Or.inl (rawXPushZMany d L (fun h => hb ⟨rfl,h,d,R,rfl⟩) ht)

private theorem rawXEWriter (d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hv : validSideL ((.O,d+1)::L)=true) (ht : HasScopedX P (pushZ1L (tailOL d L))) :
    HasScopedX P ((.O,d+1)::L) ∨ ScopedXWriter P ⟨.mEL,(.O,d+1)::L,R⟩ := by
  rcases rawXPushZ1 _ ht with h | ⟨Q,hQ,hP⟩
  · exact Or.inl (Or.inr (by cases d <;> simpa [tailOL,rawXOverO] using h))
  · rcases d with _ | _ | d
    · change L=_ at hQ
      subst L
      exact (adjacentL 1 0 _ hv).elim
    · change (.O,0)::L=_ at hQ
      obtain rfl := (List.cons.inj hQ).2
      exact Or.inr (.eThree _ _ hP)
    · cases hQ

private theorem rawXAfterASweepZeros (L : List (TokL × Nat)) (ho : OTop L) :
    HasScopedX P (pushZ1L (pushOL 1 L)) → HasScopedX P L := by
  intro h
  rcases rawXPushZ1 _ h with h | ⟨Q,he,hQ⟩
  · exact rawXPushO 1 _ h
  · obtain ⟨j,T,rfl⟩ := ho
    cases he

set_option maxHeartbeats 2600000 in
theorem oneStepScopedXWriter (s t : Config)
    (hv : validSideL s.L=true) (hp : ¬ HasPairObstruction s.L)
    (ha : s.mode=.mAR → OTop s.L)
    (hc : s.mode=.mCL → ¬ ZeroLeft s.L ∧ ¬ ThreeOrMore s.L)
    (hb : ¬ BadBZeroWrite s)
    (hs : stepMacro s=some t) (ht : HasScopedX P t.L) :
    HasScopedX P s.L ∨ ScopedXWriter P s := by
  rcases s with ⟨m,L,R⟩
  cases m with
  | mAR =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact ht
      | exact rawXPushO 1 _ ht
      | exact rawXAfterASweepZeros _ (ha rfl) (rawXPushW _ _ ht)
      | exact rawXAfterASweepZeros _ (ha rfl) (rawXPushW _ _ (rawXPushO 1 _ ht))
  | mBR =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl ht
      | (simp [HasScopedX,ScopedXTop] at ht;done)
      | exact rawXBWriter _ _ _ hb (rawXPushO 1 _ ht)
      | exact rawXBWriter _ _ _ hb (rawXPushO 2 _ ht)
  | mCL =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact ((hc rfl).1 ⟨_,_,rfl⟩).elim
      | exact ((hc rfl).2 ⟨_,_,rfl⟩).elim
      | exact rawXInTail _ _ ht
      | exact rawXTailW _ _ _ (rawXPushO 3 _ ht)
      | (simp [HasScopedX,ScopedXTop] at ht;done)
  | mEL =>
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact Or.inl ht
      | exact Or.inl (rawXInTail _ _ ht)
      | exact Or.inl (rawXInTail _ _ (rawXInTail _ _ ht))
      | exact Or.inl (rawXTailZ _ _ _ (by omega) hp (rawXPushO 1 _ ht))
      | exact Or.inl (rawXInTail _ _ (rawXTailZ _ _ _ (by omega) (fun h => hp (pairInTail _ _ h)) (rawXPushO 1 _ ht)))
      | exact rawXEWriter _ _ _ hv (rawXPushO 1 _ ht)
      | (simp [HasScopedX,ScopedXTop] at ht;done)
  | mFL =>
    left
    macro_cases hs into t
    all_goals dsimp only at ht ⊢
    all_goals first
      | exact rawXInTail _ _ ht
      | exact rawXInTail _ _ (rawXTailZ _ _ _ (by omega) (fun h => hp (pairInTail _ _ h)) (rawXPushO 1 _ ht))
      | exact rawXInTail _ _ (rawXTailW _ _ _ (rawXPushO 3 _ ht))
      | (simp [HasScopedX,ScopedXTop] at ht;done)

theorem scopedXFirstWriter {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L)) (hX : HasScopedX P s.L) :
    ∃ i p, i<n ∧ MacroAt i p ∧ ScopedXWriter P p := by
  induction h with
  | root => simp [macroRoot,HasScopedX,ScopedXTop] at hX
  | @next k u v hu hs ih =>
    have hr := macroAtReach hu
    rcases oneStepScopedXWriter u v (canonical _ hr).1 (hpair k (by omega) u hu) (aLeftFromRoot _ hr)
      (fun hm => ⟨cNoZeroLeftFromRoot _ hr canonical guarded hm,cNoLongLeftFromRoot _ hr canonical guarded hm⟩)
      (root_not_bad_b_zero_write _ hr canonical guarded) hs hX with hv | hw
    · obtain ⟨i,p,hi,hp,hB⟩ := ih (fun i hi p hp => hpair i (by omega) p hp) hv
      exact ⟨i,p,by omega,hp,hB⟩
    · exact ⟨k,u,by omega,hu,hw⟩

end GenericRawX

#print axioms scopedXFirstWriter
/-- The guarded prefix's wide obstruction already forbids any Z followed
by W1 and an O run. Drop that payload family before using firstness. -/
inductive NonWideSelector : List (TokL × Nat) → Prop
  | key (k : Nat) (L : List (TokL × Nat)) : NonWideSelector ((.W,0)::(.Z,0)::(.W,k)::L)
  | twoWords (k : Nat) (L : List (TokL × Nat)) : NonWideSelector ((.W,1)::(.Z,0)::(.W,k)::L)

private theorem nonWideSelectorPayload {Q : List (TokL × Nat)} (h : NonWideSelector Q) :
    SelectorPayload Q := by
  cases h with
  | key k L => exact .key k L
  | twoWords k L => exact .twoWords k L

def NonWideSelectorZ (L : List (TokL × Nat)) : Prop :=
  ∃ Q, L=(.Z,0)::Q ∧ NonWideSelector Q

def SelectorBeforeRawE (P : List (TokL × Nat) → Prop) (s : Config) : Prop :=
  s.mode=.mEL ∧ ∃ Q, P Q ∧
    (s.L=(.O,1)::(.Z,0)::Q ∨
     (s.L=(.Z,0)::(.O,0)::(.Z,0)::Q ∨
      s.L=(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::Q) ∨
     (¬LeftKeyBase Q ∧
       (s.L=(.Z,0)::(.O,0)::Q ∨ s.L=(.O,0)::(.Z,0)::(.O,0)::Q)))

set_option maxHeartbeats 2600000 in
theorem selectorPayloadFirstWriterAlternatives {P : List (TokL × Nat) → Prop}
    (payload : ∀ Q, P Q → SelectorPayload Q)
    {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hw : MacroPrefixAvoids n FUnpairedOddKeyWriter)
    (hL : HasSelectorLongZeroPayload P s.L) :
    ∃ i p, i<n ∧ MacroAt i p ∧ (SelectorBeforeRawE P p ∨ ASelectorSecondSource p) := by
  obtain ⟨i,p,hi,hp,hP⟩ := selectorLongFirstWriter h canonical guarded hL
  have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
  cases hP with
  | eTwoZero Q R hQ =>
    exact ⟨i,_,hi,hp,Or.inl ⟨rfl,Q,hQ,Or.inl rfl⟩⟩
  | bZero Q R c hQ =>
    obtain ⟨j,S,hj,hC,hR⟩ := bLeftZeroNeedsCOne hp canonical guarded hpre rfl 0 Q rfl
    obtain ⟨t,ht,u,hu,hm,hU⟩ :=
      cOneTailHasEarlierE hC canonical guarded rfl ((.Z,0)::Q) rfl (by simp)
    exact ⟨t,u,by omega,hu,Or.inl ⟨hm,Q,hQ,Or.inr (Or.inl hU)⟩⟩
  | bWord Q R c hQ =>
    have hS := payload Q hQ
    obtain ⟨j,u,hj,hu,hOrigin⟩ := bSelectorWordNeedsAOrC hp canonical guarded hpre rfl Q hS c R rfl rfl
    cases hOrigin with
    | viaA d L R hd hW =>
      exact ⟨j,_,by omega,hu,Or.inr
        (aSelectorOddSourceFilters hu canonical guarded (fun t ht v hv => ho t (by omega) v hv)
          Q hS d L R rfl hd hW)⟩
    | viaC R =>
      have hne : Q≠[] := by cases hS <;> simp
      obtain ⟨t,ht,u,hu,hm,hU⟩ := cOneTailHasEarlierE hu canonical guarded rfl Q rfl hne
      by_cases hK : LeftKeyBase Q
      · have hscope := oddLeftKeyScopeBeforeUnpairedWriter hu canonical guarded
          (fun m hm v hv => ho m (by omega) v hv) (fun m hm v hv => hw m (by omega) v hv)
        have hnone := oddLeftKeyNeverAtEInScope u hm hscope
        rcases hU with hU | hU <;> rw [hU] at hnone
        · exact (hnone (Or.inr (Or.inl ⟨rfl,hK⟩))).elim
        · exact (hnone (Or.inr (Or.inr (Or.inl ⟨rfl,hK⟩)))).elim
      · exact ⟨t,u,by omega,hu,Or.inl ⟨hm,Q,hQ,Or.inr (Or.inr ⟨hK,hU⟩)⟩⟩

private theorem selectorNonWideFactor (L : List (TokL × Nat))
    (h : ELongASelectorLeft L) (hw : ¬HasWideZeroWord L) :
    HasSelectorLongZeroPayload NonWideSelector L := by
  cases h with
  | bareZ3 T hK =>
    obtain ⟨k,U,rfl⟩ := leftKeyBaseShape T hK
    exact Or.inl (.key k U)
  | oneZ3 T hK =>
    obtain ⟨k,U,rfl⟩ := leftKeyBaseShape T hK
    exact Or.inr (Or.inl (.key k U))
  | bareW2 k T => exact Or.inl (.twoWords k T)
  | oneW2 k T => exact Or.inr (Or.inl (.twoWords k T))
  | bareEven j T hj hK => exact (hw (Or.inl trivial)).elim
  | oneEven j T hj hK => exact (hw (Or.inr (Or.inl trivial))).elim

private theorem firstNonWideLongThrough {n : Nat}
    (h : ∃ s, MacroAt n s ∧ HasSelectorLongZeroPayload NonWideSelector s.L) :
    ∃ i s, i≤n ∧ MacroAt i s ∧ HasSelectorLongZeroPayload NonWideSelector s.L ∧
      MacroPrefixAvoids i (fun u => HasSelectorLongZeroPayload NonWideSelector u.L) := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    by_cases earlier : ∃ j<k, ∃ u, MacroAt j u ∧ HasSelectorLongZeroPayload NonWideSelector u.L
    · obtain ⟨j,hj,u,hu,hU⟩ := earlier
      obtain ⟨i,s,hi,hs,hS,hfirst⟩ := ih j hj ⟨u,hu,hU⟩
      exact ⟨i,s,by omega,hs,hS,hfirst⟩
    · obtain ⟨s,hs,hS⟩ := h
      exact ⟨k,s,Nat.le_refl k,hs,hS,fun j hj u hu hU => earlier ⟨j,hj,u,hu,hU⟩⟩

def DonorELeft (L : List (TokL × Nat)) : Prop :=
  (∃ Q d, NonWideSelector Q ∧ (d=1 ∨ d=2) ∧ L=(.O,d)::(.Z,0)::Q) ∨
  (∃ k T, L=(.Z,0)::(.O,0)::(.W,1)::(.Z,0)::(.W,k)::T ∨
           L=(.O,0)::(.Z,0)::(.O,0)::(.W,1)::(.Z,0)::(.W,k)::T)

private theorem xZeroSelectorNeedsEThree {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hfirst : MacroPrefixAvoids n (fun u => HasSelectorLongZeroPayload NonWideSelector u.L))
    (hX : HasScopedX NonWideSelectorZ s.L) :
    ∃ i u, i<n ∧ MacroAt i u ∧ u.mode=.mEL ∧ DonorELeft u.L := by
  obtain ⟨i,u,hi,hu,hw⟩ := scopedXFirstWriter h canonical guarded hpair hX
  cases hw with
  | bOne V R hV =>
    obtain ⟨Q,rfl,hQ⟩ := hV
    obtain ⟨k,T,rfl⟩ := selectorPayloadWord Q (nonWideSelectorPayload hQ)
    obtain ⟨j,d,S,hj,hd,hF⟩ := bOneZWordNeedsEarlierFLongZero hu canonical guarded
      (fun z hz p hp => ho z (by omega) p hp) rfl k T rfl
    exact (hfirst j (by omega) _ hF (Or.inr (Or.inl hQ))).elim
  | eThree V R hV =>
    obtain ⟨Q,rfl,hQ⟩ := hV
    exact ⟨i,_,hi,hu,rfl,Or.inl ⟨Q,2,hQ,Or.inr rfl,rfl⟩⟩

theorem eNonWideLongSelectorNeedsDonor {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hw : MacroPrefixAvoids n FUnpairedOddKeyWriter)
    (hL : ELongASelectorLeft s.L) (hwide : ¬HasWideZeroWord s.L) :
    ∃ i p, i<n ∧ MacroAt i p ∧ p.mode=.mEL ∧ DonorELeft p.L := by
  obtain ⟨m,u,hm,hu,hF,hfirst⟩ := firstNonWideLongThrough ⟨s,h,selectorNonWideFactor s.L hL hwide⟩
  obtain ⟨j,v,hj,hv,hE | hA⟩ := selectorPayloadFirstWriterAlternatives
    (fun _ hP => nonWideSelectorPayload hP) hu canonical guarded
    (fun z hz p hp => ho z (by omega) p hp) (fun z hz p hp => hw z (by omega) p hp) hF
  · obtain ⟨mode,Q,hQ,hraw⟩ := hE
    rcases hraw with he | he | ⟨hK,he⟩
    · exact ⟨j,v,by omega,hv,mode,Or.inl ⟨Q,1,hQ,Or.inl rfl,he⟩⟩
    · have hX : HasScopedX NonWideSelectorZ v.L := by
        rcases he with he | he <;> rw [he]
        · exact Or.inl ⟨Q,rfl,hQ⟩
        · exact Or.inr (Or.inl ⟨Q,rfl,hQ⟩)
      obtain ⟨k,p,hk,hp,hM,hD⟩ := xZeroSelectorNeedsEThree hv canonical guarded
        (fun z hz p hp => ho z (by omega) p hp)
        (fun z hz p hp => hpair z (by omega) p hp)
        (fun z hz p hp => hfirst z (by omega) p hp) hX
      exact ⟨k,p,by omega,hp,hM,hD⟩
    · cases hQ with
      | key k T => exact (hK trivial).elim
      | twoWords k T => exact ⟨j,v,by omega,hv,mode,Or.inr ⟨k,T,he⟩⟩
  · exact (aSecondSourceAbsentBeforePair hv canonical guarded
      (fun z hz p hp => ho z (by omega) p hp) (fun z hz p hp => hpair z (by omega) p hp) hA).elim

#print axioms eNonWideLongSelectorNeedsDonor
theorem cNoResetClockNeedsDonorOrLargeE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ CSweepTo DonorELeft p) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) := by
  rcases cNoResetClockNeedsUnpairedFOrLargeE h canonical guarded ho hpair hwide hC hm k t b L R ht hl hr with
    ⟨i,p,hi,hpi,hFi,_⟩ | he
  · obtain ⟨m,p,hmle,hp,hF,hmin⟩ := firstUnpairedWriterThrough i ⟨p,hpi,hFi⟩
    obtain ⟨j,u,hj,hu,hA⟩ := unpairedOddWriterNeedsAOne hp canonical guarded (fun z hz q hq => ho z (by omega) q hq) hF
    obtain ⟨l,v,hl',hv,hV⟩ := aOneSelectorNeedsPairedEvenOrLongE hu canonical guarded (fun z hz q hq => ho z (by omega) q hq) hA
    rcases hV with hB | ⟨hm,hE⟩
    · obtain ⟨a,w,ha,hw,hW⟩ := bPairedEvenNeedsEarlierOddWordB hv canonical guarded
        (fun z hz q hq => ho z (by omega) q hq) (fun z hz q hq => hmin z (by omega) q hq) hB
      obtain ⟨b,y,hb,hy,hLong⟩ := bOddWordNeedsEarlierALongSelector hw canonical guarded
        (fun z hz q hq => ho z (by omega) q hq) (fun z hz q hq => hmin z (by omega) q hq) hW
      obtain ⟨d,x,hd,hx,⟨ha',_,c,S,hR⟩⟩ := aThreeOddSelectorNeedsWTwoLong hy canonical guarded
        (fun z hz q hq => ho z (by omega) q hq) hLong
      obtain ⟨r,q,hq,hqr,hBad⟩ := aBuriedLongRightNeedsEarlierBWOneTwo hx canonical guarded
        (fun z hz u hu => ho z (by omega) u hu) ha' c 1 S hR
      exact (bWOneOTwoAbsentBeforeShort hqr canonical guarded (fun z hz u hu => ho z (by omega) u hu) hBad).elim
    · obtain ⟨a,w,ha,hw,hEm,hEL⟩ := eNonWideLongSelectorNeedsDonor hv canonical guarded
        (fun z hz q hq => ho z (by omega) q hq) (fun z hz q hq => hpair z (by omega) q hq)
        (fun z hz q hq => hmin z (by omega) q hq) hE (hwide l (by omega) v hv)
      obtain ⟨b,hb,y,hy,hY⟩ := eEndpointEarlierCSweep hw hEm (EPeelsTo.now hEL) canonical guarded
      exact Or.inl ⟨b,y,by omega,hy,hY⟩
  · exact Or.inr he

#print axioms cNoResetClockNeedsDonorOrLargeE
set_option maxHeartbeats 2600000 in
/-- A B with O1/Z1/word on the left cannot manufacture that prefix itself.
On the short prefix its preceding F already had the same word below Z2. -/
theorem bOneWordNeedsEarlierFSingletonZero {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (k : Nat) (L : List (TokL × Nat))
    (hl : s.L=(.O,0)::(.W,k)::L) :
    ∃ i j R, i+1=n ∧ (j=0 ∨ j=2) ∧ MacroAt i ⟨.mFL,(.O,j)::(.Z,0)::(.W,k)::L,R⟩ := by
  cases h with
  | root => change [(TokL.O,0)] = _ at hl; cases hl
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hv := (canonical _ hre).1
    have hA := aLeftFromRoot p hre
    have hf := shortAFBeforeObstruction hp canonical guarded (fun z hz u hu => ho z (by omega) u hu)
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (obtain ⟨j,U,hU⟩ := hA rfl
           change T=_ at hU
           rw [hU] at hl
           cases hl)
        | exact (aWordLeftNonO _ _ ⟨0,_,hl⟩).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (rawPushTwoNeverSingle _ _ hl).elim
        | (simp at hl)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      dsimp only at hl
      rw [hl] at hv
      exact (adjacentL 0 0 _ hv).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨j,U,hU,hj⟩ := hf (Or.inr rfl)
      change T=_ at hU
      subst T
      have aux (c : Nat) (T : List (TokL × Nat))
          (hz : tailZL c T=(.W,k)::L) :
          (.Z,c)::T = (.Z,0)::(.W,k)::L := by
        cases c with
        | zero => change T=_ at hz; rw [hz]
        | succ c => cases hz
      rcases hj with rfl | rfl <;> macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hl;done)
        | exact (pushOL3NotSingle _ _ hl).elim
        | (have hz := pushOL1SingleExposes _ _ hl
           have hT := aux _ _ hz
           rw [hT] at hp
           exact ⟨i,_,S,rfl,by simp,hp⟩)

#print axioms bOneWordNeedsEarlierFSingletonZero

private theorem firstLargeOddThrough {n : Nat}
    (h : ∃ s, MacroAt n s ∧ HasLargeOddEWord s.L) :
    ∃ i s, i≤n ∧ MacroAt i s ∧ HasLargeOddEWord s.L ∧
      MacroPrefixAvoids i (fun u => HasLargeOddEWord u.L) := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    by_cases earlier : ∃ j<k, ∃ u, MacroAt j u ∧ HasLargeOddEWord u.L
    · obtain ⟨j,hj,u,hu,hU⟩ := earlier
      obtain ⟨i,s,hi,hs,hS,hfirst⟩ := ih j hj ⟨u,hu,hU⟩
      exact ⟨i,s,by omega,hs,hS,hfirst⟩
    · obtain ⟨s,hs,hS⟩ := h
      exact ⟨k,s,Nat.le_refl k,hs,hS,fun j hj u hu hU => earlier ⟨j,hj,u,hu,hU⟩⟩

def BigOddDonorLeft (L : List (TokL × Nat)) : Prop :=
  ∃ Q d, LargeOddWordTail Q ∧ (d=1 ∨ d=2) ∧ L=(.O,d)::Q

def BigOddASweepSource (s : Config) : Prop :=
  ∃ a j b L R, a%2=0 ∧ j%2=0 ∧ 3≤a+j+1 ∧
    s=⟨.mAR,(.O,0)::tailWL a ((.Z,1)::(.W,b)::L),(.W,j)::R⟩

theorem largeOddEWordNeedsDonorOrASweep {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hf : HasLargeOddEWord s.L) :
    ∃ i p, i<n ∧ MacroAt i p ∧ (BigOddASweepSource p ∨ CSweepTo BigOddDonorLeft p) := by
  obtain ⟨m,v,hm,hv,hV,hfirst⟩ := firstLargeOddThrough ⟨s,h,hf⟩
  obtain ⟨j,hj,u,hu,hB⟩ := largeOddEWordNeedsEarlierBirth hv canonical guarded hV
  cases hB with
  | eInsert L R hL =>
    have hD : BigOddDonorLeft ((.O,1)::L) := ⟨L,1,hL,Or.inl rfl,rfl⟩
    obtain ⟨i,hi,p,hp,hP⟩ := eEndpointEarlierCSweep hu rfl (EPeelsTo.now hD) canonical guarded
    exact ⟨i,p,by omega,hp,Or.inr hP⟩
  | bInsert d L R hL =>
    obtain ⟨t,b,T,rfl,ht,hlarge⟩ := largeOddWordTailShape L hL
    obtain ⟨i,p,hi,hp,hAC⟩ := largeOddBWriterNeedsAC hu canonical guarded rfl t b T ht hlarge rfl
    cases hAC with
    | viaA a c b L R ha hc hsize => exact ⟨i,_,by omega,hp,Or.inl ⟨a,c,b,L,R,ha,hc,hsize,rfl⟩⟩
    | viaC t b T R ht hbig =>
      let Q := [(TokL.W,t),(TokL.Z,1),(TokL.W,b)] ++ T
      have hQ : LargeOddWordTail Q := ⟨ht,hbig⟩
      obtain ⟨l,hl,e,he,hE,hL⟩ := cOneTailHasEarlierE hp canonical guarded rfl Q rfl (by simp [Q])
      have hX : HasScopedX LargeOddWordTail e.L := by
        rcases hL with hr | hr <;> rw [hr]
        · exact Or.inl hQ
        · exact Or.inr (Or.inl hQ)
      obtain ⟨a,w,ha,hw,hwriter⟩ := scopedXFirstWriter he canonical guarded
        (fun z hz p hp => hpair z (by omega) p hp) hX
      cases hwriter with
      | bOne V R hV =>
        obtain ⟨k,c,U,rfl,hd,hlarge⟩ := largeOddWordTailShape V hV
        obtain ⟨f,d,S,hf,hd',hF⟩ := bOneWordNeedsEarlierFSingletonZero hw canonical guarded
          (fun z hz p hp => ho z (by omega) p hp) rfl k _ rfl
        exact (hfirst f (by omega) _ hF (Or.inr (Or.inl ⟨hd,hlarge⟩))).elim
      | eThree V R hV =>
        have hD : BigOddDonorLeft ((.O,2)::V) := ⟨V,2,hV,Or.inr rfl,rfl⟩
        obtain ⟨f,hf,p,hp,hP⟩ := eEndpointEarlierCSweep hw rfl (EPeelsTo.now hD) canonical guarded
        exact ⟨f,p,by omega,hp,Or.inr hP⟩

#print axioms largeOddEWordNeedsDonorOrASweep
theorem cNoResetClockNeedsDonorFrontiers {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ CSweepTo DonorELeft p) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R ∧
      ∃ j p, j<i ∧ MacroAt j p ∧ (BigOddASweepSource p ∨ CSweepTo BigOddDonorLeft p)) := by
  rcases cNoResetClockNeedsDonorOrLargeE h canonical guarded ho hpair hwide hC hm k t b L R ht hl hr with
    raw | ⟨i,d,S,hi,he,hR⟩
  · exact Or.inl raw
  · have hf : HasLargeOddEWord ((.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L) :=
      Or.inl ⟨by omega,by omega⟩
    obtain ⟨j,p,hj,hp,hF⟩ := largeOddEWordNeedsDonorOrASweep he canonical guarded
      (fun z hz q hq => ho z (by omega) q hq) (fun z hz q hq => hpair z (by omega) q hq) hf
    exact Or.inr ⟨i,d,S,hi,he,hR,j,p,hj,hp,hF⟩

#print axioms cNoResetClockNeedsDonorFrontiers
inductive BigOddASweepParent (a j b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) : Config → Prop
  | bInsert : a=0 →
      BigOddASweepParent a j b L R ⟨.mBR,(.W,b)::L,(.O,1)::(.Z,0)::(.W,j)::R⟩
  | bAdd (p : Nat) : a=p+1 →
      BigOddASweepParent a j b L R ⟨.mBR,(.O,1)::tailWL p ((.Z,1)::(.W,b)::L),(.O,0)::(.Z,0)::(.W,j)::R⟩
  | eInsert : a=0 →
      BigOddASweepParent a j b L R ⟨.mEL,(.O,1)::(.Z,0)::(.W,b)::L,(.W,j)::R⟩
  | eAdd (p : Nat) : a=p+1 →
      BigOddASweepParent a j b L R ⟨.mEL,(.O,3)::tailWL p ((.Z,1)::(.W,b)::L),(.W,j)::R⟩

set_option maxHeartbeats 2600000 in
theorem bigOddASweepNeedsBE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mAR) (a j b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::tailWL a ((.Z,1)::(.W,b)::L)) (hr : s.R=(.W,j)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ BigOddASweepParent a j b L R p := by
  obtain ⟨u,v,T,hT⟩ := zeroWordHasTwoEntries a b L
  have hL : s.L=(.O,0)::u::v::T := hl.trans (congrArg (fun T => (.O,0)::T) hT)
  obtain ⟨i,p,hi,hp,hmode,hs⟩ := aWordRightWithLeftTailComesFromBE h canonical guarded hm T u v hL j R hr
  have hre := macroAtReach hp
  have hbad := root_not_bad_b_zero_write _ hre canonical guarded
  have hz := bZeroLeftFromRoot _ hre guarded
  have he := eRightFromRoot _ hre guarded
  have hv := (canonical _ hre).1
  rcases p with ⟨m,T,S⟩
  rcases hmode with hmP | hmP
  · change m=.mBR at hmP
    subst m
    macro_cases hs into s <;> try contradiction
    all_goals first
      | (simp at hr; done)
      | (rw [hT] at hl; simp at hl; done)
      | (dsimp only at hr
         rw [hr] at hp hbad hz
         have hAux (d : Nat)
             (hb : ¬BadBZeroWrite ⟨.mBR,T,(.O,d)::(.Z,0)::(.W,j)::R⟩)
             (hz : (.mBR : ListCounterMode)=.mBR → ZeroLeft T →
                ∃ n Rt, (.O,d)::(.Z,0)::(.W,j)::R = (.O,n+1)::Rt)
             (hl : pushOL 1 (pushZL (d+1) T) = (.O,0)::tailWL a ((.Z,1)::(.W,b)::L)) :
             (a=0 ∧ d=1 ∧ T=(.W,b)::L) ∨ ∃ p, a=p+1 ∧ d=0 ∧ T=(.O,1)::tailWL p ((.Z,1)::(.W,b)::L) := by
           have hO : d=0 ∨ ¬OTop T := by
             cases d with
             | zero => exact Or.inl rfl
             | succ d => exact Or.inr fun ho => hb ⟨rfl,ho,_,_,rfl⟩
           have hZ : d=0 → ¬ZeroLeft T := by
             rintro rfl h
             obtain ⟨n,S,hS⟩ := hz rfl h
             simp at hS
           exact bWriteSelfRouteInverse d a b T L hO hZ hl
         rcases hAux _ hbad hz hl with ⟨ht,rfl,rfl⟩ | ⟨p,ht,rfl,rfl⟩
         · exact ⟨i,_,hi,hp,.bInsert ht⟩
         · exact ⟨i,_,hi,hp,.bAdd p ht⟩)
  · change m=.mEL at hmP
    subst m
    obtain ⟨c,U,hU⟩ := he rfl
    change S=_ at hU
    subst S
    macro_cases hs into s <;> try contradiction
    all_goals first
      | (simp [pushOR,pushZ1R] at hr;done)
      | (dsimp only at hr
         rw [hr] at hp
         rcases eWriteSelfRouteInverse _ a b _ L hv hl with ⟨ht,rfl,rfl⟩ | ⟨p,ht,rfl,rfl⟩
         · exact ⟨i,_,hi,hp,.eInsert ht⟩
         · exact ⟨i,_,hi,hp,.eAdd p ht⟩)

#print axioms bigOddASweepNeedsBE

set_option maxHeartbeats 2600000 in
theorem bWordRightTwoZeroOneNeedsCOne {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (b j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.W,b)::L) (hr : s.R=(.O,1)::(.Z,0)::(.W,j)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mCL,(.O,0)::(.W,b)::L,(.O,0)::(.Z,0)::(.W,j)::R⟩ := by
  cases h with
  | root => cases hl
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hpre : NoAShortObstructionBefore i := fun z hz u hu => ho z (by omega) u hu
    have hA (hm : p.mode=.mAR) := aCannotWordOneBeforeShort hp canonical guarded hpre hm
    have hB (hm : p.mode=.mBR) (hl : p.L=[]) := wOneBEmptyNoPattern hp canonical guarded hpre hm hl
    have hF (hm : p.mode=.mFL) := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr hm)
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ndNoWordOnPushO 0 _ _ _ hl).elim
        | (have hRt := pushRightOneLongInverse 0 _ _ hr
           have bad := hA rfl
           rw [hRt] at bad
           exact (bad (Or.inl trivial)).elim)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ndNoWordOnPushO 1 _ _ _ hl).elim
        | (have hRt := pushRightOneLongInverse 0 _ _ hr
           have bad := hB rfl rfl
           rw [hRt] at bad
           exact (bad (Or.inr (Or.inl trivial))).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      have hR := pushRightOneLongInverse 0 _ _ hr
      dsimp only at hl
      rw [hl,hR] at hp
      exact ⟨i,rfl,hp⟩
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨c,U,hU,hc⟩ := hF rfl
      change T=_ at hU
      subst T
      rcases hc with rfl | rfl <;> macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hl;done)
        | exact (ndNoWordOnPushO 0 _ _ _ hl).elim
        | exact (ndNoWordOnPushO 2 _ _ _ hl).elim

set_option maxHeartbeats 2600000 in
theorem cOneWordAndRightPairNeedsEOneX {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mCL) (b j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.W,b)::L) (hr : s.R=(.O,0)::(.Z,0)::(.W,j)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mEL,(.O,0)::(.Z,0)::(.O,0)::(.W,b)::L,(.W,j)::R⟩ := by
  cases h with
  | root => cases hm
  | @next i u s hu hs =>
    have hre := macroAtReach hu
    obtain ⟨hmU,hL⟩ := cOneTailFromE u s ((.W,b)::L) (aLeftFromRoot _ hre)
      (fun hm hL => bOneWithTailFromRoot _ ((.W,b)::L) hre canonical hm hL (by simp))
      (cNoLongLeftFromRoot _ hre canonical guarded) hs hm hl
    obtain ⟨d,S,hS⟩ := eRightFromRoot _ hre guarded hmU
    rcases u with ⟨m,T,U⟩
    change m=.mEL at hmU
    change U=_ at hS
    subst m U
    rcases hL with hL | hL
    · change T=_ at hL
      subst T
      simp only [stepMacro,Option.some.injEq] at hs
      have hR' := (congrArg GLCState.R hs).trans hr
      cases hR'
    · change T=_ at hL
      subst T
      simp only [stepMacro,Option.some.injEq] at hs
      have hR' := (congrArg GLCState.R hs).trans hr
      change (.O,0)::(.Z,0)::(.W,d)::S=_ at hR'
      have hW := (List.cons.inj (List.cons.inj hR').2).2
      obtain ⟨hd,hU⟩ := List.cons.inj hW
      have hd' := (Prod.mk.inj hd).2
      subst d S
      exact ⟨i,rfl,hu⟩

#print axioms bWordRightTwoZeroOneNeedsCOne
#print axioms cOneWordAndRightPairNeedsEOneX

inductive BigOddASweepEarlierFrame : Config → Prop
  | eZero (j b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      j%2=0 → 2≤j →
      BigOddASweepEarlierFrame ⟨.mEL,(.O,1)::(.Z,0)::(.W,b)::L,(.W,j)::R⟩
  | eOneX (j b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      j%2=0 → 2≤j →
      BigOddASweepEarlierFrame ⟨.mEL,(.O,0)::(.Z,0)::(.O,0)::(.W,b)::L,(.W,j)::R⟩
  | eAdd (p j b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      p%2=1 → j%2=0 →
      BigOddASweepEarlierFrame ⟨.mEL,(.O,3)::tailWL p ((.Z,1)::(.W,b)::L),(.W,j)::R⟩
  | fAdd (p j b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
      p%2=1 → j%2=0 →
      BigOddASweepEarlierFrame ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::tailWL p ((.Z,1)::(.W,b)::L),(.Z,0)::(.W,j)::R⟩

theorem bigOddASweepNeedsEarlierFrames {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hA : BigOddASweepSource s) :
    ∃ i p, i<n ∧ MacroAt i p ∧ BigOddASweepEarlierFrame p := by
  obtain ⟨a,j,b,L,R,ha,hj,hs,rfl⟩ := hA
  obtain ⟨i,p,hi,hp,hP⟩ := bigOddASweepNeedsBE h canonical guarded rfl a j b L R rfl rfl
  cases hP with
  | bInsert hz =>
    obtain ⟨f,hf,hC⟩ := bWordRightTwoZeroOneNeedsCOne hp canonical guarded
      (fun z hz u hu => ho z (by omega) u hu) rfl b j L R rfl rfl
    obtain ⟨e,he,hE⟩ := cOneWordAndRightPairNeedsEOneX hC canonical guarded rfl b j L R rfl rfl
    exact ⟨e,_,by omega,hE,.eOneX _ _ _ _ hj (by omega)⟩
  | bAdd p hsum =>
    obtain ⟨f,hf,hF⟩ := bWithRightPairZeroWordNeedsFOne hp canonical guarded
      (fun z hz u hu => ho z (by omega) u hu) rfl _ j R rfl rfl
    exact ⟨f,_,by omega,hF,.fAdd _ _ _ _ _ (by omega) hj⟩
  | eInsert hz => exact ⟨i,_,by omega,hp,.eZero _ _ _ _ hj (by omega)⟩
  | eAdd p hsum => exact ⟨i,_,by omega,hp,.eAdd _ _ _ _ _ (by omega) hj⟩

#print axioms bigOddASweepNeedsEarlierFrames
/-- With the observed W2/O2/W clock, the E/O3 donor does create X,
but the eight-boundary packet buries it behind W1 and O2. -/
theorem wordTwoClockBuriesX {n : Nat} (Q : List (TokL × Nat)) (j : Nat) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mEL,(.O,2)::Q,(.W,1)::(.O,1)::(.W,j)::R⟩) :
    MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,j)::R⟩ := by
  exact .next (.next (.next (.next (.next (.next (.next (.next h rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl

/-- A zero in front of the shielding W1 sends E to C, not to an exposed
X. This five-boundary packet consumes X and increases the odd word by one. -/
theorem zeroShieldConsumesX {n : Nat} (k b j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,k)::(.Z,1)::(.W,b)::L,(.W,j)::R⟩) :
    MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,k+1)::(.Z,1)::(.W,b)::L,(.O,0)::(.Z,0)::(.W,j)::R⟩ := by
  exact .next (.next (.next (.next (.next h rfl) rfl) rfl) rfl) rfl

#print axioms wordTwoClockBuriesX
#print axioms zeroShieldConsumesX

theorem cNoResetClockNeedsRefinedDonorFrontiers {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ CSweepTo DonorELeft p) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R ∧
      ∃ j p, j<i ∧ MacroAt j p ∧ (BigOddASweepEarlierFrame p ∨ CSweepTo BigOddDonorLeft p)) := by
  rcases cNoResetClockNeedsDonorFrontiers h canonical guarded ho hpair hwide hC hm k t b L R ht hl hr with
    raw | ⟨i,d,S,hi,he,hR,j,p,hj,hp,hA | hE⟩
  · exact Or.inl raw
  · obtain ⟨a,u,ha,hu,hU⟩ := bigOddASweepNeedsEarlierFrames hp canonical guarded
      (fun z hz q hq => ho z (by omega) q hq) hA
    exact Or.inr ⟨i,d,S,hi,he,hR,a,u,by omega,hu,Or.inl hU⟩
  · exact Or.inr ⟨i,d,S,hi,he,hR,j,p,hj,hp,Or.inr hE⟩

#print axioms cNoResetClockNeedsRefinedDonorFrontiers
macro "clock_step" : tactic =>
  `(tactic| first
    | rfl
    | (simp [stepMacro,pushOL,pushWL,pushZ1L,pushZL,pushOR,pushZ1R,pushWR,
        push01PairsR,tailOL,tailWL,tailZL,tailOR,tailZR,tailWR,
        Nat.add_mod,Nat.mul_mod,Nat.add_assoc] <;> omega))

def ClockHidden (Q : List (TokL × Nat)) (s : Config) : Prop :=
  s.mode≠.mEL ∨ (s.L≠(.Z,0)::(.O,0)::Q ∧ s.L≠(.O,0)::(.Z,0)::(.O,0)::Q)

def ClockQuiet (Q : List (TokL × Nat)) (n k : Nat) : Prop :=
  ∀ i≤k, ∀ s, MacroAt (n+i) s → ClockHidden Q s

private theorem clockQuietRoot {Q : List (TokL × Nat)} {n : Nat} {s : Config}
    (h : MacroAt n s) (hQ : ClockHidden Q s) : ClockQuiet Q n 0 := by
  intro i hi u hu
  obtain rfl : i=0 := by omega
  have he := macroAtUnique h hu
  exact he ▸ hQ

private theorem clockQuietExtend {Q : List (TokL × Nat)} {n k : Nat} {s : Config}
    (h : MacroAt (n+(k+1)) s) (hQ : ClockHidden Q s) (old : ClockQuiet Q n k) :
    ClockQuiet Q n (k+1) := by
  intro i hi u hu
  by_cases hk : i≤k
  · exact old i hk u hu
  · obtain rfl : i=k+1 := by omega
    exact (macroAtUnique h hu) ▸ hQ

macro "clock_hidden" : tactic =>
  `(tactic| first
    | (left; intro h; cases h; done)
    | (right
       constructor <;> intro hh
       all_goals first
         | (cases hh;done)
         | (have hlen := congrArg List.length hh
            dsimp only at hlen
            simp only [List.length_cons] at hlen
            omega)))
-- BEGIN GENERATED EVEN CLOCK
set_option maxHeartbeats 6000000 in
theorem evenLongClockRecoversX {n : Nat} (a b : Nat) (Q : List (TokL × Nat))
    (h : MacroAt n ⟨.mEL,(.O,2)::Q,(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::[]⟩) :
    MacroAt (n+131) ⟨.mBR,(.O,1)::Q,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,2*b+11)::[]⟩ ∧ ClockQuiet Q n 131 := by
  have q0 : ClockQuiet Q n 0 := clockQuietRoot h (by clock_hidden)
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::Q,(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::[]⟩ := .next h (by
    clock_step)
  have q1 : ClockQuiet Q n 1 := clockQuietExtend (k := 0) h1 (by clock_hidden) q0
  have h2 : MacroAt (n+2) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::Q,(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::[]⟩ := .next h1 (by
    clock_step)
  have q2 : ClockQuiet Q n 2 := clockQuietExtend (k := 1) h2 (by clock_hidden) q1
  have h3 : MacroAt (n+3) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::Q,(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::[]⟩ := .next h2 (by
    clock_step)
  have q3 : ClockQuiet Q n 3 := clockQuietExtend (k := 2) h3 (by clock_hidden) q2
  have h4 : MacroAt (n+4) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::[]⟩ := .next h3 (by
    clock_step)
  have q4 : ClockQuiet Q n 4 := clockQuietExtend (k := 3) h4 (by clock_hidden) q3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::[]⟩ := .next h4 (by
    clock_step)
  have q5 : ClockQuiet Q n 5 := clockQuietExtend (k := 4) h5 (by clock_hidden) q4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::[]⟩ := .next h5 (by
    clock_step)
  have q6 : ClockQuiet Q n 6 := clockQuietExtend (k := 5) h6 (by clock_hidden) q5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::[]⟩ := .next h6 (by
    clock_step)
  have q7 : ClockQuiet Q n 7 := clockQuietExtend (k := 6) h7 (by clock_hidden) q6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*a+3)::(.O,1)::(.W,2*b+3)::[]⟩ := .next h7 (by
    clock_step)
  have q8 : ClockQuiet Q n 8 := clockQuietExtend (k := 7) h8 (by clock_hidden) q7
  have h9 : MacroAt (n+9) ⟨.mAR,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,1)::(.W,2*b+3)::[]⟩ := .next h8 (by
    clock_step)
  have q9 : ClockQuiet Q n 9 := clockQuietExtend (k := 8) h9 (by clock_hidden) q8
  have h10 : MacroAt (n+10) ⟨.mFL,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.Z,0)::(.O,0)::(.W,2*b+3)::[]⟩ := .next h9 (by
    clock_step)
  have q10 : ClockQuiet Q n 10 := clockQuietExtend (k := 9) h10 (by clock_hidden) q9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,2)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+3)::[]⟩ := .next h10 (by
    clock_step)
  have q11 : ClockQuiet Q n 11 := clockQuietExtend (k := 10) h11 (by clock_hidden) q10
  have h12 : MacroAt (n+12) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.W,2*b+3)::[]⟩ := .next h11 (by
    clock_step)
  have q12 : ClockQuiet Q n 12 := clockQuietExtend (k := 11) h12 (by clock_hidden) q11
  have h13 : MacroAt (n+13) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.Z,0)::(.W,2*b+3)::[]⟩ := .next h12 (by
    clock_step)
  have q13 : ClockQuiet Q n 13 := clockQuietExtend (k := 12) h13 (by clock_hidden) q12
  have h14 : MacroAt (n+14) ⟨.mBR,(.O,3)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.W,2*b+3)::[]⟩ := .next h13 (by
    clock_step)
  have q14 : ClockQuiet Q n 14 := clockQuietExtend (k := 13) h14 (by clock_hidden) q13
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+3)::[]⟩ := .next h14 (by
    clock_step)
  have q15 : ClockQuiet Q n 15 := clockQuietExtend (k := 14) h15 (by clock_hidden) q14
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,2*b+4)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,[]⟩ := .next h15 (by
    clock_step)
  have q16 : ClockQuiet Q n 16 := clockQuietExtend (k := 15) h16 (by clock_hidden) q15
  have h17 : MacroAt (n+17) ⟨.mBR,(.O,1)::(.W,2*b+4)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,[]⟩ := .next h16 (by
    clock_step)
  have q17 : ClockQuiet Q n 17 := clockQuietExtend (k := 16) h17 (by clock_hidden) q16
  have h18 : MacroAt (n+18) ⟨.mCL,(.O,1)::(.W,2*b+4)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::[]⟩ := .next h17 (by
    clock_step)
  have q18 : ClockQuiet Q n 18 := clockQuietExtend (k := 17) h18 (by clock_hidden) q17
  have h19 : MacroAt (n+19) ⟨.mEL,(.W,2*b+4)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,0)::[]⟩ := .next h18 (by
    clock_step)
  have q19 : ClockQuiet Q n 19 := clockQuietExtend (k := 18) h19 (by clock_hidden) q18
  have h20 : MacroAt (n+20) ⟨.mEL,(.O,1)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+5)::[]⟩ := .next h19 (by
    clock_step)
  have q20 : ClockQuiet Q n 20 := clockQuietExtend (k := 19) h20 (by clock_hidden) q19
  have h21 : MacroAt (n+21) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+5)::[]⟩ := .next h20 (by
    clock_step)
  have q21 : ClockQuiet Q n 21 := clockQuietExtend (k := 20) h21 (by clock_hidden) q20
  have h22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,2*b+5)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,[]⟩ := .next h21 (by
    clock_step)
  have q22 : ClockQuiet Q n 22 := clockQuietExtend (k := 21) h22 (by clock_hidden) q21
  have h23 : MacroAt (n+23) ⟨.mBR,(.O,1)::(.W,2*b+5)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,[]⟩ := .next h22 (by
    clock_step)
  have q23 : ClockQuiet Q n 23 := clockQuietExtend (k := 22) h23 (by clock_hidden) q22
  have h24 : MacroAt (n+24) ⟨.mCL,(.O,1)::(.W,2*b+5)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::[]⟩ := .next h23 (by
    clock_step)
  have q24 : ClockQuiet Q n 24 := clockQuietExtend (k := 23) h24 (by clock_hidden) q23
  have h25 : MacroAt (n+25) ⟨.mEL,(.W,2*b+5)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,0)::[]⟩ := .next h24 (by
    clock_step)
  have q25 : ClockQuiet Q n 25 := clockQuietExtend (k := 24) h25 (by clock_hidden) q24
  have h26 : MacroAt (n+26) ⟨.mEL,(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+6)::[]⟩ := .next h25 (by
    clock_step)
  have q26 : ClockQuiet Q n 26 := clockQuietExtend (k := 25) h26 (by clock_hidden) q25
  have h27 : MacroAt (n+27) ⟨.mCL,(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.W,2*b+6)::[]⟩ := .next h26 (by
    clock_step)
  have q27 : ClockQuiet Q n 27 := clockQuietExtend (k := 26) h27 (by clock_hidden) q26
  have h28 : MacroAt (n+28) ⟨.mAR,(.O,2)::(.W,2*a+2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.W,2*b+6)::[]⟩ := .next h27 (by
    clock_step)
  have q28 : ClockQuiet Q n 28 := clockQuietExtend (k := 27) h28 (by clock_hidden) q27
  have h29 : MacroAt (n+29) ⟨.mFL,(.O,2)::(.W,2*a+2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.Z,0)::(.W,2*b+6)::[]⟩ := .next h28 (by
    clock_step)
  have q29 : ClockQuiet Q n 29 := clockQuietExtend (k := 28) h29 (by clock_hidden) q28
  have h30 : MacroAt (n+30) ⟨.mBR,(.O,2)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+6)::[]⟩ := .next h29 (by
    clock_step)
  have q30 : ClockQuiet Q n 30 := clockQuietExtend (k := 29) h30 (by clock_hidden) q29
  have h31 : MacroAt (n+31) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.W,2*b+6)::[]⟩ := .next h30 (by
    clock_step)
  have q31 : ClockQuiet Q n 31 := clockQuietExtend (k := 30) h31 (by clock_hidden) q30
  have h32 : MacroAt (n+32) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.Z,1)::(.W,2*b+6)::[]⟩ := .next h31 (by
    clock_step)
  have q32 : ClockQuiet Q n 32 := clockQuietExtend (k := 31) h32 (by clock_hidden) q31
  have h33 : MacroAt (n+33) ⟨.mBR,(.O,3)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,1)::(.W,2*b+6)::[]⟩ := .next h32 (by
    clock_step)
  have q33 : ClockQuiet Q n 33 := clockQuietExtend (k := 32) h33 (by clock_hidden) q32
  have h34 : MacroAt (n+34) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+6)::[]⟩ := .next h33 (by
    clock_step)
  have q34 : ClockQuiet Q n 34 := clockQuietExtend (k := 33) h34 (by clock_hidden) q33
  have h35 : MacroAt (n+35) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,2)::(.W,2*b+5)::[]⟩ := .next h34 (by
    clock_step)
  have q35 : ClockQuiet Q n 35 := clockQuietExtend (k := 34) h35 (by clock_hidden) q34
  have h36 : MacroAt (n+36) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,0)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h35 (by
    clock_step)
  have q36 : ClockQuiet Q n 36 := clockQuietExtend (k := 35) h36 (by clock_hidden) q35
  have h37 : MacroAt (n+37) ⟨.mEL,(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h36 (by
    clock_step)
  have q37 : ClockQuiet Q n 37 := clockQuietExtend (k := 36) h37 (by clock_hidden) q36
  have h38 : MacroAt (n+38) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h37 (by
    clock_step)
  have q38 : ClockQuiet Q n 38 := clockQuietExtend (k := 37) h38 (by clock_hidden) q37
  have h39 : MacroAt (n+39) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,1)::(.W,2*b+5)::[]⟩ := .next h38 (by
    clock_step)
  have q39 : ClockQuiet Q n 39 := clockQuietExtend (k := 38) h39 (by clock_hidden) q38
  have h40 : MacroAt (n+40) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.Z,0)::(.O,0)::(.W,2*b+5)::[]⟩ := .next h39 (by
    clock_step)
  have q40 : ClockQuiet Q n 40 := clockQuietExtend (k := 39) h40 (by clock_hidden) q39
  have h41 : MacroAt (n+41) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+5)::[]⟩ := .next h40 (by
    clock_step)
  have q41 : ClockQuiet Q n 41 := clockQuietExtend (k := 40) h41 (by clock_hidden) q40
  have h42 : MacroAt (n+42) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.W,2*b+5)::[]⟩ := .next h41 (by
    clock_step)
  have q42 : ClockQuiet Q n 42 := clockQuietExtend (k := 41) h42 (by clock_hidden) q41
  have h43 : MacroAt (n+43) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.Z,0)::(.W,2*b+5)::[]⟩ := .next h42 (by
    clock_step)
  have q43 : ClockQuiet Q n 43 := clockQuietExtend (k := 42) h43 (by clock_hidden) q42
  have h44 : MacroAt (n+44) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.W,2*b+5)::[]⟩ := .next h43 (by
    clock_step)
  have q44 : ClockQuiet Q n 44 := clockQuietExtend (k := 43) h44 (by clock_hidden) q43
  have h45 : MacroAt (n+45) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+5)::[]⟩ := .next h44 (by
    clock_step)
  have q45 : ClockQuiet Q n 45 := clockQuietExtend (k := 44) h45 (by clock_hidden) q44
  have h46 : MacroAt (n+46) ⟨.mAR,(.O,0)::(.W,2*b+6)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,[]⟩ := .next h45 (by
    clock_step)
  have q46 : ClockQuiet Q n 46 := clockQuietExtend (k := 45) h46 (by clock_hidden) q45
  have h47 : MacroAt (n+47) ⟨.mBR,(.O,1)::(.W,2*b+6)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,[]⟩ := .next h46 (by
    clock_step)
  have q47 : ClockQuiet Q n 47 := clockQuietExtend (k := 46) h47 (by clock_hidden) q46
  have h48 : MacroAt (n+48) ⟨.mCL,(.O,1)::(.W,2*b+6)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::[]⟩ := .next h47 (by
    clock_step)
  have q48 : ClockQuiet Q n 48 := clockQuietExtend (k := 47) h48 (by clock_hidden) q47
  have h49 : MacroAt (n+49) ⟨.mEL,(.W,2*b+6)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,0)::[]⟩ := .next h48 (by
    clock_step)
  have q49 : ClockQuiet Q n 49 := clockQuietExtend (k := 48) h49 (by clock_hidden) q48
  have h50 : MacroAt (n+50) ⟨.mEL,(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+7)::[]⟩ := .next h49 (by
    clock_step)
  have q50 : ClockQuiet Q n 50 := clockQuietExtend (k := 49) h50 (by clock_hidden) q49
  have h51 : MacroAt (n+51) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+7)::[]⟩ := .next h50 (by
    clock_step)
  have q51 : ClockQuiet Q n 51 := clockQuietExtend (k := 50) h51 (by clock_hidden) q50
  have h52 : MacroAt (n+52) ⟨.mAR,(.O,0)::(.W,2*b+7)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,[]⟩ := .next h51 (by
    clock_step)
  have q52 : ClockQuiet Q n 52 := clockQuietExtend (k := 51) h52 (by clock_hidden) q51
  have h53 : MacroAt (n+53) ⟨.mBR,(.O,1)::(.W,2*b+7)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,[]⟩ := .next h52 (by
    clock_step)
  have q53 : ClockQuiet Q n 53 := clockQuietExtend (k := 52) h53 (by clock_hidden) q52
  have h54 : MacroAt (n+54) ⟨.mCL,(.O,1)::(.W,2*b+7)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::[]⟩ := .next h53 (by
    clock_step)
  have q54 : ClockQuiet Q n 54 := clockQuietExtend (k := 53) h54 (by clock_hidden) q53
  have h55 : MacroAt (n+55) ⟨.mEL,(.W,2*b+7)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,0)::[]⟩ := .next h54 (by
    clock_step)
  have q55 : ClockQuiet Q n 55 := clockQuietExtend (k := 54) h55 (by clock_hidden) q54
  have h56 : MacroAt (n+56) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+8)::[]⟩ := .next h55 (by
    clock_step)
  have q56 : ClockQuiet Q n 56 := clockQuietExtend (k := 55) h56 (by clock_hidden) q55
  have h57 : MacroAt (n+57) ⟨.mCL,(.W,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.W,2*b+8)::[]⟩ := .next h56 (by
    clock_step)
  have q57 : ClockQuiet Q n 57 := clockQuietExtend (k := 56) h57 (by clock_hidden) q56
  have h58 : MacroAt (n+58) ⟨.mAR,(.O,2)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.W,2*b+8)::[]⟩ := .next h57 (by
    clock_step)
  have q58 : ClockQuiet Q n 58 := clockQuietExtend (k := 57) h58 (by clock_hidden) q57
  have h59 : MacroAt (n+59) ⟨.mFL,(.O,2)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.Z,0)::(.W,2*b+8)::[]⟩ := .next h58 (by
    clock_step)
  have q59 : ClockQuiet Q n 59 := clockQuietExtend (k := 58) h59 (by clock_hidden) q58
  have h60 : MacroAt (n+60) ⟨.mBR,(.O,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+8)::[]⟩ := .next h59 (by
    clock_step)
  have q60 : ClockQuiet Q n 60 := clockQuietExtend (k := 59) h60 (by clock_hidden) q59
  have h61 : MacroAt (n+61) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.W,2*b+8)::[]⟩ := .next h60 (by
    clock_step)
  have q61 : ClockQuiet Q n 61 := clockQuietExtend (k := 60) h61 (by clock_hidden) q60
  have h62 : MacroAt (n+62) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.Z,1)::(.W,2*b+8)::[]⟩ := .next h61 (by
    clock_step)
  have q62 : ClockQuiet Q n 62 := clockQuietExtend (k := 61) h62 (by clock_hidden) q61
  have h63 : MacroAt (n+63) ⟨.mBR,(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,1)::(.W,2*b+8)::[]⟩ := .next h62 (by
    clock_step)
  have q63 : ClockQuiet Q n 63 := clockQuietExtend (k := 62) h63 (by clock_hidden) q62
  have h64 : MacroAt (n+64) ⟨.mBR,(.O,1)::(.W,2*a+2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+8)::[]⟩ := .next h63 (by
    clock_step)
  have q64 : ClockQuiet Q n 64 := clockQuietExtend (k := 63) h64 (by clock_hidden) q63
  have h65 : MacroAt (n+65) ⟨.mCL,(.O,1)::(.W,2*a+2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,2)::(.W,2*b+7)::[]⟩ := .next h64 (by
    clock_step)
  have q65 : ClockQuiet Q n 65 := clockQuietExtend (k := 64) h65 (by clock_hidden) q64
  have h66 : MacroAt (n+66) ⟨.mEL,(.W,2*a+2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,0)::(.O,1)::(.W,2*b+7)::[]⟩ := .next h65 (by
    clock_step)
  have q66 : ClockQuiet Q n 66 := clockQuietExtend (k := 65) h66 (by clock_hidden) q65
  have h67 : MacroAt (n+67) ⟨.mEL,(.O,1)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*a+3)::(.O,1)::(.W,2*b+7)::[]⟩ := .next h66 (by
    clock_step)
  have q67 : ClockQuiet Q n 67 := clockQuietExtend (k := 66) h67 (by clock_hidden) q66
  have h68 : MacroAt (n+68) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*a+3)::(.O,1)::(.W,2*b+7)::[]⟩ := .next h67 (by
    clock_step)
  have q68 : ClockQuiet Q n 68 := clockQuietExtend (k := 67) h68 (by clock_hidden) q67
  have h69 : MacroAt (n+69) ⟨.mAR,(.O,0)::(.W,2*a+3)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,1)::(.W,2*b+7)::[]⟩ := .next h68 (by
    clock_step)
  have q69 : ClockQuiet Q n 69 := clockQuietExtend (k := 68) h69 (by clock_hidden) q68
  have h70 : MacroAt (n+70) ⟨.mFL,(.O,0)::(.W,2*a+3)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.Z,0)::(.O,0)::(.W,2*b+7)::[]⟩ := .next h69 (by
    clock_step)
  have q70 : ClockQuiet Q n 70 := clockQuietExtend (k := 69) h70 (by clock_hidden) q69
  have h71 : MacroAt (n+71) ⟨.mBR,(.O,2)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+7)::[]⟩ := .next h70 (by
    clock_step)
  have q71 : ClockQuiet Q n 71 := clockQuietExtend (k := 70) h71 (by clock_hidden) q70
  have h72 : MacroAt (n+72) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.W,2*b+7)::[]⟩ := .next h71 (by
    clock_step)
  have q72 : ClockQuiet Q n 72 := clockQuietExtend (k := 71) h72 (by clock_hidden) q71
  have h73 : MacroAt (n+73) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.Z,0)::(.W,2*b+7)::[]⟩ := .next h72 (by
    clock_step)
  have q73 : ClockQuiet Q n 73 := clockQuietExtend (k := 72) h73 (by clock_hidden) q72
  have h74 : MacroAt (n+74) ⟨.mBR,(.O,3)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.W,2*b+7)::[]⟩ := .next h73 (by
    clock_step)
  have q74 : ClockQuiet Q n 74 := clockQuietExtend (k := 73) h74 (by clock_hidden) q73
  have h75 : MacroAt (n+75) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+7)::[]⟩ := .next h74 (by
    clock_step)
  have q75 : ClockQuiet Q n 75 := clockQuietExtend (k := 74) h75 (by clock_hidden) q74
  have h76 : MacroAt (n+76) ⟨.mAR,(.O,0)::(.W,2*b+8)::(.O,1)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,[]⟩ := .next h75 (by
    clock_step)
  have q76 : ClockQuiet Q n 76 := clockQuietExtend (k := 75) h76 (by clock_hidden) q75
  have h77 : MacroAt (n+77) ⟨.mBR,(.O,1)::(.W,2*b+8)::(.O,1)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,[]⟩ := .next h76 (by
    clock_step)
  have q77 : ClockQuiet Q n 77 := clockQuietExtend (k := 76) h77 (by clock_hidden) q76
  have h78 : MacroAt (n+78) ⟨.mCL,(.O,1)::(.W,2*b+8)::(.O,1)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::[]⟩ := .next h77 (by
    clock_step)
  have q78 : ClockQuiet Q n 78 := clockQuietExtend (k := 77) h78 (by clock_hidden) q77
  have h79 : MacroAt (n+79) ⟨.mEL,(.W,2*b+8)::(.O,1)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,0)::[]⟩ := .next h78 (by
    clock_step)
  have q79 : ClockQuiet Q n 79 := clockQuietExtend (k := 78) h79 (by clock_hidden) q78
  have h80 : MacroAt (n+80) ⟨.mEL,(.O,1)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+9)::[]⟩ := .next h79 (by
    clock_step)
  have q80 : ClockQuiet Q n 80 := clockQuietExtend (k := 79) h80 (by clock_hidden) q79
  have h81 : MacroAt (n+81) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+9)::[]⟩ := .next h80 (by
    clock_step)
  have q81 : ClockQuiet Q n 81 := clockQuietExtend (k := 80) h81 (by clock_hidden) q80
  have h82 : MacroAt (n+82) ⟨.mAR,(.O,0)::(.W,2*b+9)::(.Z,0)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,[]⟩ := .next h81 (by
    clock_step)
  have q82 : ClockQuiet Q n 82 := clockQuietExtend (k := 81) h82 (by clock_hidden) q81
  have h83 : MacroAt (n+83) ⟨.mBR,(.O,1)::(.W,2*b+9)::(.Z,0)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,[]⟩ := .next h82 (by
    clock_step)
  have q83 : ClockQuiet Q n 83 := clockQuietExtend (k := 82) h83 (by clock_hidden) q82
  have h84 : MacroAt (n+84) ⟨.mCL,(.O,1)::(.W,2*b+9)::(.Z,0)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::[]⟩ := .next h83 (by
    clock_step)
  have q84 : ClockQuiet Q n 84 := clockQuietExtend (k := 83) h84 (by clock_hidden) q83
  have h85 : MacroAt (n+85) ⟨.mEL,(.W,2*b+9)::(.Z,0)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,0)::[]⟩ := .next h84 (by
    clock_step)
  have q85 : ClockQuiet Q n 85 := clockQuietExtend (k := 84) h85 (by clock_hidden) q84
  have h86 : MacroAt (n+86) ⟨.mEL,(.Z,0)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+10)::[]⟩ := .next h85 (by
    clock_step)
  have q86 : ClockQuiet Q n 86 := clockQuietExtend (k := 85) h86 (by clock_hidden) q85
  have h87 : MacroAt (n+87) ⟨.mCL,(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.W,2*b+10)::[]⟩ := .next h86 (by
    clock_step)
  have q87 : ClockQuiet Q n 87 := clockQuietExtend (k := 86) h87 (by clock_hidden) q86
  have h88 : MacroAt (n+88) ⟨.mAR,(.O,2)::(.W,2*a+1)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.W,2*b+10)::[]⟩ := .next h87 (by
    clock_step)
  have q88 : ClockQuiet Q n 88 := clockQuietExtend (k := 87) h88 (by clock_hidden) q87
  have h89 : MacroAt (n+89) ⟨.mFL,(.O,2)::(.W,2*a+1)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.Z,0)::(.W,2*b+10)::[]⟩ := .next h88 (by
    clock_step)
  have q89 : ClockQuiet Q n 89 := clockQuietExtend (k := 88) h89 (by clock_hidden) q88
  have h90 : MacroAt (n+90) ⟨.mBR,(.O,2)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+10)::[]⟩ := .next h89 (by
    clock_step)
  have q90 : ClockQuiet Q n 90 := clockQuietExtend (k := 89) h90 (by clock_hidden) q89
  have h91 : MacroAt (n+91) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.W,2*b+10)::[]⟩ := .next h90 (by
    clock_step)
  have q91 : ClockQuiet Q n 91 := clockQuietExtend (k := 90) h91 (by clock_hidden) q90
  have h92 : MacroAt (n+92) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.Z,1)::(.W,2*b+10)::[]⟩ := .next h91 (by
    clock_step)
  have q92 : ClockQuiet Q n 92 := clockQuietExtend (k := 91) h92 (by clock_hidden) q91
  have h93 : MacroAt (n+93) ⟨.mBR,(.O,3)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,1)::(.W,2*b+10)::[]⟩ := .next h92 (by
    clock_step)
  have q93 : ClockQuiet Q n 93 := clockQuietExtend (k := 92) h93 (by clock_hidden) q92
  have h94 : MacroAt (n+94) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+10)::[]⟩ := .next h93 (by
    clock_step)
  have q94 : ClockQuiet Q n 94 := clockQuietExtend (k := 93) h94 (by clock_hidden) q93
  have h95 : MacroAt (n+95) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,2)::(.W,2*b+9)::[]⟩ := .next h94 (by
    clock_step)
  have q95 : ClockQuiet Q n 95 := clockQuietExtend (k := 94) h95 (by clock_hidden) q94
  have h96 : MacroAt (n+96) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,0)::(.O,1)::(.W,2*b+9)::[]⟩ := .next h95 (by
    clock_step)
  have q96 : ClockQuiet Q n 96 := clockQuietExtend (k := 95) h96 (by clock_hidden) q95
  have h97 : MacroAt (n+97) ⟨.mEL,(.O,1)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,1)::(.O,1)::(.W,2*b+9)::[]⟩ := .next h96 (by
    clock_step)
  have q97 : ClockQuiet Q n 97 := clockQuietExtend (k := 96) h97 (by clock_hidden) q96
  have h98 : MacroAt (n+98) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,1)::(.O,1)::(.W,2*b+9)::[]⟩ := .next h97 (by
    clock_step)
  have q98 : ClockQuiet Q n 98 := clockQuietExtend (k := 97) h98 (by clock_hidden) q97
  have h99 : MacroAt (n+99) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,1)::(.W,2*b+9)::[]⟩ := .next h98 (by
    clock_step)
  have q99 : ClockQuiet Q n 99 := clockQuietExtend (k := 98) h99 (by clock_hidden) q98
  have h100 : MacroAt (n+100) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.Z,0)::(.O,0)::(.W,2*b+9)::[]⟩ := .next h99 (by
    clock_step)
  have q100 : ClockQuiet Q n 100 := clockQuietExtend (k := 99) h100 (by clock_hidden) q99
  have h101 : MacroAt (n+101) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+9)::[]⟩ := .next h100 (by
    clock_step)
  have q101 : ClockQuiet Q n 101 := clockQuietExtend (k := 100) h101 (by clock_hidden) q100
  have h102 : MacroAt (n+102) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.W,2*b+9)::[]⟩ := .next h101 (by
    clock_step)
  have q102 : ClockQuiet Q n 102 := clockQuietExtend (k := 101) h102 (by clock_hidden) q101
  have h103 : MacroAt (n+103) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.Z,0)::(.W,2*b+9)::[]⟩ := .next h102 (by
    clock_step)
  have q103 : ClockQuiet Q n 103 := clockQuietExtend (k := 102) h103 (by clock_hidden) q102
  have h104 : MacroAt (n+104) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.W,2*b+9)::[]⟩ := .next h103 (by
    clock_step)
  have q104 : ClockQuiet Q n 104 := clockQuietExtend (k := 103) h104 (by clock_hidden) q103
  have h105 : MacroAt (n+105) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+9)::[]⟩ := .next h104 (by
    clock_step)
  have q105 : ClockQuiet Q n 105 := clockQuietExtend (k := 104) h105 (by clock_hidden) q104
  have h106 : MacroAt (n+106) ⟨.mAR,(.O,0)::(.W,2*b+10)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,[]⟩ := .next h105 (by
    clock_step)
  have q106 : ClockQuiet Q n 106 := clockQuietExtend (k := 105) h106 (by clock_hidden) q105
  have h107 : MacroAt (n+107) ⟨.mBR,(.O,1)::(.W,2*b+10)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,[]⟩ := .next h106 (by
    clock_step)
  have q107 : ClockQuiet Q n 107 := clockQuietExtend (k := 106) h107 (by clock_hidden) q106
  have h108 : MacroAt (n+108) ⟨.mCL,(.O,1)::(.W,2*b+10)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::[]⟩ := .next h107 (by
    clock_step)
  have q108 : ClockQuiet Q n 108 := clockQuietExtend (k := 107) h108 (by clock_hidden) q107
  have h109 : MacroAt (n+109) ⟨.mEL,(.W,2*b+10)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,0)::[]⟩ := .next h108 (by
    clock_step)
  have q109 : ClockQuiet Q n 109 := clockQuietExtend (k := 108) h109 (by clock_hidden) q108
  have h110 : MacroAt (n+110) ⟨.mEL,(.O,1)::(.W,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+11)::[]⟩ := .next h109 (by
    clock_step)
  have q110 : ClockQuiet Q n 110 := clockQuietExtend (k := 109) h110 (by clock_hidden) q109
  have h111 : MacroAt (n+111) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+11)::[]⟩ := .next h110 (by
    clock_step)
  have q111 : ClockQuiet Q n 111 := clockQuietExtend (k := 110) h111 (by clock_hidden) q110
  have h112 : MacroAt (n+112) ⟨.mAR,(.O,0)::(.W,2*b+11)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,[]⟩ := .next h111 (by
    clock_step)
  have q112 : ClockQuiet Q n 112 := clockQuietExtend (k := 111) h112 (by clock_hidden) q111
  have h113 : MacroAt (n+113) ⟨.mBR,(.O,1)::(.W,2*b+11)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,[]⟩ := .next h112 (by
    clock_step)
  have q113 : ClockQuiet Q n 113 := clockQuietExtend (k := 112) h113 (by clock_hidden) q112
  have h114 : MacroAt (n+114) ⟨.mCL,(.O,1)::(.W,2*b+11)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::[]⟩ := .next h113 (by
    clock_step)
  have q114 : ClockQuiet Q n 114 := clockQuietExtend (k := 113) h114 (by clock_hidden) q113
  have h115 : MacroAt (n+115) ⟨.mEL,(.W,2*b+11)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,0)::[]⟩ := .next h114 (by
    clock_step)
  have q115 : ClockQuiet Q n 115 := clockQuietExtend (k := 114) h115 (by clock_hidden) q114
  have h116 : MacroAt (n+116) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+12)::[]⟩ := .next h115 (by
    clock_step)
  have q116 : ClockQuiet Q n 116 := clockQuietExtend (k := 115) h116 (by clock_hidden) q115
  have h117 : MacroAt (n+117) ⟨.mCL,(.W,0)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.W,2*b+12)::[]⟩ := .next h116 (by
    clock_step)
  have q117 : ClockQuiet Q n 117 := clockQuietExtend (k := 116) h117 (by clock_hidden) q116
  have h118 : MacroAt (n+118) ⟨.mAR,(.O,2)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.W,2*b+12)::[]⟩ := .next h117 (by
    clock_step)
  have q118 : ClockQuiet Q n 118 := clockQuietExtend (k := 117) h118 (by clock_hidden) q117
  have h119 : MacroAt (n+119) ⟨.mFL,(.O,2)::(.Z,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.Z,0)::(.W,2*b+12)::[]⟩ := .next h118 (by
    clock_step)
  have q119 : ClockQuiet Q n 119 := clockQuietExtend (k := 118) h119 (by clock_hidden) q118
  have h120 : MacroAt (n+120) ⟨.mBR,(.O,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+12)::[]⟩ := .next h119 (by
    clock_step)
  have q120 : ClockQuiet Q n 120 := clockQuietExtend (k := 119) h120 (by clock_hidden) q119
  have h121 : MacroAt (n+121) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,0)::(.W,2*b+12)::[]⟩ := .next h120 (by
    clock_step)
  have q121 : ClockQuiet Q n 121 := clockQuietExtend (k := 120) h121 (by clock_hidden) q120
  have h122 : MacroAt (n+122) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.Z,1)::(.W,2*b+12)::[]⟩ := .next h121 (by
    clock_step)
  have q122 : ClockQuiet Q n 122 := clockQuietExtend (k := 121) h122 (by clock_hidden) q121
  have h123 : MacroAt (n+123) ⟨.mBR,(.O,1)::(.W,2*a)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.Z,1)::(.W,2*b+12)::[]⟩ := .next h122 (by
    clock_step)
  have q123 : ClockQuiet Q n 123 := clockQuietExtend (k := 122) h123 (by clock_hidden) q122
  have h124 : MacroAt (n+124) ⟨.mBR,(.O,1)::(.W,2*a+1)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*b+12)::[]⟩ := .next h123 (by
    clock_step)
  have q124 : ClockQuiet Q n 124 := clockQuietExtend (k := 123) h124 (by clock_hidden) q123
  have h125 : MacroAt (n+125) ⟨.mCL,(.O,1)::(.W,2*a+1)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.O,2)::(.W,2*b+11)::[]⟩ := .next h124 (by
    clock_step)
  have q125 : ClockQuiet Q n 125 := clockQuietExtend (k := 124) h125 (by clock_hidden) q124
  have h126 : MacroAt (n+126) ⟨.mEL,(.W,2*a+1)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,0)::(.O,1)::(.W,2*b+11)::[]⟩ := .next h125 (by
    clock_step)
  have q126 : ClockQuiet Q n 126 := clockQuietExtend (k := 125) h126 (by clock_hidden) q125
  have h127 : MacroAt (n+127) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::Q,(.W,2*a+2)::(.O,1)::(.W,2*b+11)::[]⟩ := .next h126 (by
    clock_step)
  have q127 : ClockQuiet Q n 127 := clockQuietExtend (k := 126) h127 (by clock_hidden) q126
  have h128 : MacroAt (n+128) ⟨.mCL,(.W,0)::(.Z,0)::(.O,0)::Q,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,2*b+11)::[]⟩ := .next h127 (by
    clock_step)
  have q128 : ClockQuiet Q n 128 := clockQuietExtend (k := 127) h128 (by clock_hidden) q127
  have h129 : MacroAt (n+129) ⟨.mAR,(.O,2)::(.Z,0)::(.O,0)::Q,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,2*b+11)::[]⟩ := .next h128 (by
    clock_step)
  have q129 : ClockQuiet Q n 129 := clockQuietExtend (k := 128) h129 (by clock_hidden) q128
  have h130 : MacroAt (n+130) ⟨.mFL,(.O,2)::(.Z,0)::(.O,0)::Q,(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,2*b+11)::[]⟩ := .next h129 (by
    clock_step)
  have q130 : ClockQuiet Q n 130 := clockQuietExtend (k := 129) h130 (by clock_hidden) q129
  have h131 : MacroAt (n+131) ⟨.mBR,(.O,1)::Q,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,2*b+11)::[]⟩ := .next h130 (by
    clock_step)
  have q131 : ClockQuiet Q n 131 := clockQuietExtend (k := 130) h131 (by clock_hidden) q130
  exact ⟨h131,q131⟩
-- END GENERATED EVEN CLOCK

theorem evenLongClockConsumesX {n : Nat} (a b k : Nat) (Q : List (TokL × Nat))
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,k)::Q,[(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,2*b+3)]⟩) :
    MacroAt (n+132) ⟨.mAR,(.O,0)::(.W,k+1)::Q,
      [(.O,0),(.Z,0),(.W,2*a+2),(.O,1),(.W,2*b+11)]⟩ ∧ ClockQuiet ((.W,k)::Q) n 132 := by
  obtain ⟨h131,q131⟩ := evenLongClockRecoversX a b ((.W,k)::Q) h
  have h132 : MacroAt (n+132) ⟨.mAR,(.O,0)::(.W,k+1)::Q,
      [(.O,0),(.Z,0),(.W,2*a+2),(.O,1),(.W,2*b+11)]⟩ := .next h131 rfl
  exact ⟨h132,clockQuietExtend (k := 131) h132 (by clock_hidden) q131⟩

#print axioms evenLongClockRecoversX
#print axioms evenLongClockConsumesX
theorem eTallOnTwoWordClockNeedsC {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mEL) (j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,j+2)::L) (hr : s.R=(.W,1)::(.O,1)::R) :
    ∃ i, i+2=n ∧ MacroAt i ⟨.mCL,(.O,1)::(.W,0)::(.O,j+2)::L,(.O,2)::R⟩ := by
  obtain ⟨i,p,g,b,hi,hp,hE,hL,hR,hsum⟩ :=
    eNonresetOHeadNeedsBareWord h canonical guarded hm (j+2) 1 1 L R hl hr
  obtain rfl : g=0 := by omega
  obtain rfl : b=0 := by omega
  have hn : ¬ZeroRight ((.O,1)::R) := by rintro ⟨_,_,hh⟩; cases hh
  obtain ⟨k,q,hk,hq,hc,hQL,hQR⟩ :=
    eSingletonWordNoResetNeedsC hp canonical guarded hE _ _ hn hL hR
  have hre := macroAtReach hq
  have hQ := cWOneORightInverse q.R R 1 (by
    have hg := guarded _ hre
    rw [hc] at hg
    exact cGuardRightO _ _ hg) (canonical _ hre).2 hQR
  rcases q with ⟨m,T,S⟩
  change m=.mCL at hc
  change T=_ at hQL
  change S=_ at hQ
  subst m T S
  exact ⟨k,by omega,hq⟩

private theorem tallZeroToWordOne (U L : List (TokL × Nat)) (j : Nat)
    (hv : validSideL U=true)
    (h : pushZ1L U=(.W,0)::(.O,j+2)::L) : U=(.O,j+4)::L := by
  rcases U with _ | ⟨⟨t,c⟩,U⟩
  · cases h
  cases t with
  | W => cases h
  | Z => cases h
  | O =>
    rcases c with _ | _ | c
    · cases h
    · have hU := pushOneWordExactTail 0 U _ h
      change U=(.O,j+2)::L at hU
      subst U
      exact (adjacentL 1 (j+2) _ hv).elim
    · change (.W,0)::(.O,c)::U=_ at h
      have hh := (List.cons.inj h).2
      cases hh
      rfl

set_option maxHeartbeats 2600000 in
theorem bTwoWordTallNeedsBLongZero {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hm : s.mode=.mBR)
    (j : Nat) (L : List (TokL × Nat)) (d : Nat) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.W,0)::(.O,j+2)::L) (hr : s.R=(.W,d)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mBR,(.O,j+4)::L,(.O,0)::(.Z,1)::(.W,d)::R⟩ := by
  cases h with
  | root => cases hr
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hv := (canonical _ hre).1
    have hS (hm : p.mode=.mAR ∨ p.mode=.mFL) :=
      shortAFBeforeObstruction hp canonical guarded (fun j hj u hu => ho j (by omega) u hu) hm
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | exact (ndRightPushOneNotWord _ _ _ hr).elim
        | (obtain ⟨a,U,hU,ha⟩ := hS (Or.inl rfl)
           change T=_ at hU
           subst T
           rcases ha with rfl | rfl
           · change (.O,1)::U=_ at hl
             have hU := (List.cons.inj hl).2
             subst U
             obtain ⟨k,Q,hQ⟩ := aZRightWordBelowOneIsLong hp canonical guarded rfl _ _ _ rfl _ _ rfl
             cases hQ
           · cases hl)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (ndRightPushOneNotWord _ _ _ hr).elim
        | (have hZ := pushTwoExactTail _ _ hl
           have aux (c : Nat) (U V : List (TokL × Nat))
               (hv : validSideL U=true)
               (hZ : pushZL (c+1) U=(.W,0)::(.O,j+2)::V) :
               c=0 ∧ U=(.O,j+4)::V := by
             cases c with
             | zero => exact ⟨rfl,tallZeroToWordOne _ _ j hv hZ⟩
             | succ c => exact (selectorMultiZeroNotW c U ⟨_,_,hZ⟩).elim
           obtain ⟨rfl,rfl⟩ := aux _ _ _ hv hZ
           dsimp only at hr
           rw [hr] at hp
           exact ⟨i,rfl,hp⟩)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      exact (ndRightPushOneNotWord _ _ _ hr).elim
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,U,hU,ha⟩ := hS (Or.inr rfl)
      change T=_ at hU
      subst T
      rcases ha with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 U S s rfl hs
        exact (ndRightPushOneNotWord _ _ _ (hproj.symm.trans hr)).elim
      · obtain ⟨_,hproj⟩ := fRightProj 2 U S s rfl hs
        exact (ndRightPushOneNotWord _ _ _ (hproj.symm.trans hr)).elim

private theorem tallPushORThreeInv (S R : List (TokR × Nat)) :
    pushOR 3 S=(.O,2)::R → S=R := by
  intro h
  rcases S with _ | ⟨⟨t,j⟩,S⟩
  · exact (List.cons.inj h).2
  cases t with
  | O => simp [pushOR] at h
  | W => exact (List.cons.inj h).2
  | Z => exact (List.cons.inj h).2

private theorem tallTailWRInv (d r : Nat) (S R : List (TokR × Nat))
    (hv : validSideR ((.W,d)::S)=true)
    (h : tailWR d S=(.W,r)::R) : d=r+1 ∧ S=R := by
  cases d with
  | zero =>
    change S=_ at h
    subst S
    exact (adjacentWordR 0 r _ hv).elim
  | succ d =>
    change (.W,d)::S=_ at h
    cases h
    exact ⟨rfl,rfl⟩

theorem eTallClockNeedsFourEarlierB {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hm : s.mode=.mEL)
    (j w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,j+2)::L) (hr : s.R=(.W,1)::(.O,1)::(.W,w)::R) :
    ∃ i, i+4=n ∧ MacroAt i ⟨.mBR,(.O,j+4)::L,(.O,0)::(.Z,1)::(.W,w+1)::R⟩ := by
  obtain ⟨i,hi,hC⟩ := eTallOnTwoWordClockNeedsC h canonical guarded hm j L ((.W,w)::R) hl hr
  obtain ⟨k,d,S,hk,hB⟩ := cTwoWithRightThreeNeedsBWord hC canonical guarded
    (fun z hz u hu => ho z (by omega) u hu) rfl _ _ rfl rfl
  have hs := macroAtStepTo hB (hk.symm ▸ hC)
  simp only [stepMacro,Option.some.injEq] at hs
  have hR : pushOR 3 (tailWR d S)=(.O,2)::(.W,w)::R :=
    congrArg GLCState.R hs
  obtain ⟨hd,hS⟩ := tallTailWRInv d w S R (canonical _ (macroAtReach hB)).2 (tallPushORThreeInv _ _ hR)
  subst d S
  obtain ⟨a,ha,hA⟩ := bTwoWordTallNeedsBLongZero hB canonical guarded
    (fun z hz u hu => ho z (by omega) u hu) rfl j L _ R rfl rfl
  exact ⟨a,by omega,hA⟩

#print axioms eTallClockNeedsFourEarlierB

private theorem fTallLeftComesFromWordOne (j : Nat) (L T : List (TokL × Nat)) (R : List (TokR × Nat))
    (s : Config) (hv : validSideL ((.O,0)::L)=true)
    (hs : stepMacro ⟨.mFL,(.O,0)::L,R⟩=some s) (hl : s.L=(.O,j+4)::T) :
    L=(.W,0)::(.O,j+1)::T := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · simp [stepMacro] at hs
    subst s
    simp at hl
  cases t with
  | O => simp [stepMacro] at hs
  | W =>
    simp [stepMacro] at hs
    subst s
    cases k with
    | succ k => simp [tailWL,pushOL] at hl
    | zero =>
      rcases L with _ | ⟨⟨t,k⟩,L⟩
      · simp [tailWL,pushOL] at hl
      cases t with
      | W => simp [tailWL,pushOL] at hl
      | Z => simp [tailWL,pushOL] at hl
      | O =>
        simp [tailWL,pushOL] at hl
        obtain ⟨hk,rfl⟩ := hl
        have h0 : k=j+1 := by omega
        simp [h0]
  | Z =>
    simp [stepMacro] at hs
    subst s
    cases k with
    | succ k => simp [tailZL,pushOL] at hl
    | zero =>
      rcases L with _ | ⟨⟨t,k⟩,L⟩
      · simp [tailZL,pushOL] at hl
      cases t with
      | W => simp [tailZL,pushOL] at hl
      | Z => simp [tailZL,pushOL] at hl
      | O =>
        simp [tailZL,pushOL] at hl
        obtain ⟨hk,rfl⟩ := hl
        have hk' : k=j+3 := by omega
        subst k
        simp [validSideL] at hv

private theorem tallZeroToHeadPair (U L : List (TokL × Nat)) (j : Nat)
    (hv : validSideL U=true)
    (h : pushZ1L U=(.W,0)::(.O,j+1)::L) : U=(.O,j+3)::L := by
  rcases U with _ | ⟨⟨t,c⟩,U⟩
  · cases h
  cases t with
  | W => cases h
  | Z => cases h
  | O =>
    rcases c with _ | _ | c
    · cases h
    · have hU := pushOneWordExactTail 0 U _ h
      change U=(.O,j+1)::L at hU
      subst U
      exact (adjacentL 1 (j+1) _ hv).elim
    · change (.W,0)::(.O,c)::U=_ at h
      have hh := (List.cons.inj h).2
      cases hh
      rfl

theorem aTallWordOneNeedsEarlierBPair {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L)) (hm : s.mode=.mAR)
    (j w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.W,0)::(.O,j+1)::L) (hr : s.R=(.O,0)::(.Z,0)::(.W,w)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mBR,(.O,j+3)::L,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,w)::R⟩ := by
  obtain ⟨i,p,hi,hp,hP⟩ := aOneOneNeedsPairedBOrLongE h canonical guarded ho hm _ _ hl (by simp) hr
  have hre := macroAtReach hp
  have hstep := macroAtStepTo hp (hi.symm ▸ h)
  cases hP with
  | paired T S hT =>
    have hT' := tallZeroToHeadPair T L j (canonical _ hre).1 hT
    subst T
    simp only [stepMacro,Option.some.injEq] at hstep
    have hh := (congrArg GLCState.R hstep).trans hr
    change (.O,0)::S=_ at hh
    obtain rfl := (List.cons.inj hh).2
    exact ⟨i,hi,hp⟩
  | bareE d T S hT =>
    obtain ⟨rfl,rfl⟩ := ndTailZToWord _ _ _ _ hT
    exact (hwide i (by omega) _ hp (Or.inl trivial)).elim
  | oneE d T S hT =>
    obtain ⟨rfl,rfl⟩ := ndTailZToWord _ _ _ _ hT
    exact (hwide i (by omega) _ hp (Or.inr (Or.inl trivial))).elim

theorem eTallClockNeedsSevenEarlierB {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L)) (hm : s.mode=.mEL)
    (j w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,j+2)::L) (hr : s.R=(.W,1)::(.O,1)::(.W,w)::R) :
    ∃ i, i+7=n ∧ MacroAt i ⟨.mBR,(.O,j+3)::L,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,w+1)::R⟩ := by
  obtain ⟨i,hi,hB⟩ := eTallClockNeedsFourEarlierB h canonical guarded ho hm j w L R hl hr
  obtain ⟨k,T,hk,hF,hs⟩ := bOHeadLongRightZeroNeedsFOne hB canonical guarded
    (fun z hz u hu => ho z (by omega) u hu) rfl ⟨j+4,L,rfl⟩ 0 _ rfl
  have hT := fTallLeftComesFromWordOne j T L _ _ (canonical _ (macroAtReach hF)).1 hs rfl
  subst T
  obtain ⟨a,ha,hA⟩ := fLongRightZeroNeedsA hF canonical guarded
    (fun z hz u hu => ho z (by omega) u hu) rfl _ 0 _ rfl rfl
  obtain ⟨m,hm',hB'⟩ := aTallWordOneNeedsEarlierBPair hA canonical guarded
    (fun z hz u hu => ho z (by omega) u hu) (fun z hz u hu => hwide z (by omega) u hu)
    rfl j (w+1) L R rfl rfl
  exact ⟨m,by omega,hB'⟩

#print axioms eTallClockNeedsSevenEarlierB
theorem bRightOneWordNeedsFOneTall {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (R : List (TokR × Nat))
    (hr : s.R=(.O,0)::(.W,0)::R) :
    ∃ i T, i+1=n ∧ MacroAt i ⟨.mFL,(.O,0)::T,(.W,0)::R⟩ := by
  cases h with
  | root => change []=_ at hr; cases hr
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hg := guarded _ hre
    have hv := (canonical _ hre).2
    have hpre : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    have hRL := rightLanguageBeforeObstruction hp canonical guarded hpre
    rcases p with ⟨m,L,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (dsimp only at hr; rw [hr] at hRL; exact (badZORightAtA _ _ _ _ hRL).elim)
        | (have hRt := pushRightOneInv _ _ hr
           rw [hRt] at hv
           exact (adjacentWordR _ _ _ hv).elim)
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (dsimp only at hr; rw [hr] at hRL
           exact (badSecondZORightAtB _ _ _ _ _ hRL).elim)
        | (have hRt := pushRightOneInv _ _ hr
           rw [hRt] at hv
           exact (adjacentWordR _ _ _ (rightClockValidTail _ _ hv)).elim)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      have hR := pushRightOneInv _ _ hr
      obtain ⟨c,T,hT⟩ := cGuardRightO _ _ hg
      change S=_ at hT
      rw [hR] at hT
      cases hT
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨j,T,hT,hj⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
      change L=_ at hT
      subst L
      have hn := fNoORightForKey _ _ hg
      rcases hj with rfl | rfl
      · obtain ⟨_,hproj⟩ := fRightProj 0 T S s rfl hs
        have hS := pushRightOneInv _ _ (hproj.symm.trans hr)
        change S=_ at hS
        subst S
        exact ⟨i,T,rfl,hp⟩
      · obtain ⟨_,hproj⟩ := fRightProj 2 T S s rfl hs
        change s.R=pushOR 1 (push01PairsR 1 S) at hproj
        rw [fPairWrite _ hn,hr] at hproj
        cases hproj


private theorem foldZeroToOneWordO (U L : List (TokL × Nat)) (j : Nat)
    (hv : validSideL U=true)
    (h : pushZ1L U=(.W,0)::(.O,j)::L) : U=(.O,j+2)::L := by
  rcases U with _ | ⟨⟨t,c⟩,U⟩
  · cases h
  cases t with
  | W => cases h
  | Z => cases h
  | O =>
    rcases c with _ | _ | c
    · cases h
    · have hU := pushOneWordExactTail 0 U _ h
      change U=(.O,j)::L at hU
      subst U
      exact (adjacentL 1 j _ hv).elim
    · change (.W,0)::(.O,c)::U=_ at h
      cases (List.cons.inj h).2
      rfl

private theorem foldZeroToOneWordOGeneral (U L : List (TokL × Nat)) (c j : Nat)
    (hv : validSideL U=true) (h : pushZL (c+1) U=(.W,0)::(.O,j)::L) :
    c=0 ∧ U=(.O,j+2)::L := by
  cases c with
  | zero => exact ⟨rfl,foldZeroToOneWordO _ _ _ hv h⟩
  | succ c => exact (selectorMultiZeroNotW c U ⟨_,_,h⟩).elim

set_option maxHeartbeats 2600000 in
theorem fWordOneOWithWordRightNeedsFold {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hm : s.mode=.mFL)
    (j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.W,0)::(.O,j)::L) (hr : s.R=(.W,0)::R) :
    ∃ i c S, i+1=n ∧ MacroAt i ⟨.mBR,(.O,j+2)::L,(.O,0)::(.W,0)::(.O,c)::S⟩ ∧
      pushZ1R (pushOR 1 ((.O,c)::S))=(.W,0)::R := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hv := canonical _ hre
    have hg := guarded _ hre
    have hpre : NoAShortObstructionBefore i := fun z hz u hu => ho z (by omega) u hu
    have hScope := rightThreeScopeBeforeShort hp canonical guarded hpre
    have hS (hm : p.mode=.mAR ∨ p.mode=.mFL) :=
      shortAFBeforeObstruction hp canonical guarded hpre hm
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨c,hc⟩ := aWriteWordFromAtLeastThree _ _ hv.2 ⟨0,R,hr⟩
      subst_vars
      cases hScope with
      | small _ hS => exact (hS.1.elim (fun h => False.elim (h rfl)) (fun h => (by omega : False))).elim
    | mBR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨rfl,v,Rest,hR⟩ := bWriteWordConsumesSingletonW _ _ ⟨0,R,hr⟩
      subst_vars
      obtain ⟨rfl,hT⟩ := foldZeroToOneWordOGeneral _ _ _ j hv.1 (pushOL1SingleExposes _ _ hl)
      dsimp only at hT
      rw [hT] at hp
      exact ⟨i,v,Rest,rfl,hp,hr⟩
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨c,U,hU,hc⟩ := hS (Or.inr rfl)
      change T=_ at hU
      subst T
      rcases hc with rfl | rfl <;> macro_cases hs into s <;> contradiction

private theorem fFoldWordHeadFollowedByO (c u : Nat) (S R : List (TokR × Nat))
    (hv : validSideR ((.O,c)::S)=true)
    (h : pushZ1R (pushOR 1 ((.O,c)::S))=(.W,0)::(.O,u)::R) :
    c=u+1 ∧ S=R := by
  cases c with
  | zero =>
    change pushWR 1 S=_ at h
    rcases S with _ | ⟨⟨t,d⟩,S⟩
    · cases h
    cases t with
    | O => exact (adjacentR 0 d _ hv).elim
    | Z => cases h
    | W => cases h
  | succ c =>
    change (.W,0)::(.O,c)::S=_ at h
    cases h
    exact ⟨rfl,rfl⟩

private theorem fFoldWordHeadFollowedByZ (c z : Nat) (S R : List (TokR × Nat))
    (h : pushZ1R (pushOR 1 ((.O,c)::S))=(.W,0)::(.Z,z)::R) :
    c=0 ∧ S=(.Z,z)::R := by
  cases c with
  | succ c => cases h
  | zero =>
    change pushWR 1 S=_ at h
    rcases S with _ | ⟨⟨t,d⟩,S⟩
    · cases h
    cases t with
    | O => cases h
    | Z => cases h; exact ⟨rfl,rfl⟩
    | W => cases h

private theorem fFoldWordOneOTwoConflict {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hm : s.mode=.mFL)
    (j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.W,0)::(.O,j)::L) (hr : s.R=(.W,0)::(.O,1)::R) : False := by
  obtain ⟨i,c,S,hi,hB,hR⟩ := fWordOneOWithWordRightNeedsFold h canonical guarded ho hm j L _ hl hr
  have hv := (canonical _ (macroAtReach hB)).2
  obtain ⟨hc,rfl⟩ := fFoldWordHeadFollowedByO c 1 S R (rightClockValidTail _ _ (rightClockValidTail _ _ hv)) hR
  subst c
  have cap := rightThreeScopeBeforeShort hB canonical guarded (fun z hz u hu => ho z (by omega) u hu)
  cases cap with
  | small _ hCap =>
    have hBad := hCap.2.2.1
    exact hBad.elim (fun h => h rfl) (fun h => by omega)

#print axioms fFoldWordOneOTwoConflict

private theorem fAtLeastFourLeftComesFromWordOne (a j : Nat) (ha : a%2=0) (L T : List (TokL × Nat)) (R : List (TokR × Nat))
    (s : Config) (hv : validSideL ((.O,a)::L)=true)
    (hs : stepMacro ⟨.mFL,(.O,a)::L,R⟩=some s) (hl : s.L=(.O,j+3)::T) :
    L=(.W,0)::(.O,j)::T := by
  rcases L with _ | ⟨⟨t,k⟩,L⟩
  · simp [stepMacro,ha] at hs
    subst s
    simp at hl
  cases t with
  | O => simp [stepMacro,ha] at hs
  | W =>
    simp [stepMacro,ha] at hs
    subst s
    cases k with
    | succ k => simp [tailWL,pushOL] at hl
    | zero =>
      rcases L with _ | ⟨⟨t,k⟩,L⟩
      · simp [tailWL,pushOL] at hl
      cases t with
      | W => simp [tailWL,pushOL] at hl
      | Z => simp [tailWL,pushOL] at hl
      | O =>
        simp [tailWL,pushOL] at hl
        obtain ⟨hk,rfl⟩ := hl
        have h0 : k=j := by omega
        simp [h0]
  | Z =>
    simp [stepMacro,ha] at hs
    subst s
    cases k with
    | succ k => simp [tailZL,pushOL] at hl
    | zero =>
      rcases L with _ | ⟨⟨t,k⟩,L⟩
      · simp [tailZL,pushOL] at hl
      cases t with
      | W => simp [tailZL,pushOL] at hl
      | Z => simp [tailZL,pushOL] at hl
      | O =>
        simp [tailZL,pushOL] at hl
        obtain ⟨hk,rfl⟩ := hl
        have hk' : k=j+2 := by omega
        subst k
        simp [validSideL] at hv

theorem fFoldWordOneOOneConflict {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hm : s.mode=.mFL)
    (j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.W,0)::(.O,j+1)::L) (hr : s.R=(.W,0)::(.O,0)::R) : False := by
  obtain ⟨i,c,S,hi,hB,hR⟩ := fWordOneOWithWordRightNeedsFold h canonical guarded ho hm (j+1) L _ hl hr
  have hv := (canonical _ (macroAtReach hB)).2
  obtain ⟨hc,rfl⟩ := fFoldWordHeadFollowedByO c 0 S R (rightClockValidTail _ _ (rightClockValidTail _ _ hv)) hR
  subst c
  obtain ⟨k,T,hk,hF⟩ := bRightOneWordNeedsFOneTall hB canonical guarded
    (fun z hz u hu => ho z (by omega) u hu) rfl _ rfl
  have hs := macroAtStepTo hF (hk.symm ▸ hB)
  have he := fAtLeastFourLeftComesFromWordOne 0 j rfl _ _ _ _ (canonical _ (macroAtReach hF)).1 hs rfl
  subst T
  exact fFoldWordOneOTwoConflict hF canonical guarded (fun z hz u hu => ho z (by omega) u hu)
    rfl j L _ rfl rfl

theorem fFoldWordOneZeroConflict {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n) (hm : s.mode=.mFL)
    (j z : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.W,0)::(.O,j+2)::L) (hr : s.R=(.W,0)::(.Z,z)::R) : False := by
  obtain ⟨i,c,S,hi,hB,hR⟩ := fWordOneOWithWordRightNeedsFold h canonical guarded ho hm (j+2) L _ hl hr
  obtain ⟨hc,rfl⟩ := fFoldWordHeadFollowedByZ c z S R hR
  subst c
  obtain ⟨k,T,hk,hF⟩ := bRightOneWordNeedsFOneTall hB canonical guarded
    (fun a ha u hu => ho a (by omega) u hu) rfl _ rfl
  have hs := macroAtStepTo hF (hk.symm ▸ hB)
  have he := fAtLeastFourLeftComesFromWordOne 0 (j+1) rfl _ _ _ _ (canonical _ (macroAtReach hF)).1 hs rfl
  subst T
  exact fFoldWordOneOOneConflict hF canonical guarded (fun a ha u hu => ho a (by omega) u hu)
    rfl j L ((.Z,z)::R) rfl rfl

#print axioms fFoldWordOneOOneConflict
#print axioms fFoldWordOneZeroConflict

set_option maxHeartbeats 2600000 in
theorem aWordOneOHeadNoRightTwo {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (hm : s.mode=.mAR) (j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.W,0)::(.O,j)::L) (hr : s.R=(.O,1)::R) : False := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hre := macroAtReach hp
    have hcno := cNoLongLeftFromRoot p hre canonical guarded
    have hcZ := cNoZeroLeftFromRoot p hre canonical guarded
    have he := eRightFromRoot p hre guarded
    have hv := (canonical _ hre).2
    have hAL := aLeftFromRoot p hre
    have hAO := aAtLeastTwoHasRightOFromRoot p hre guarded
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      rename_i _ c Rt hc
      obtain ⟨a,U,hU⟩ := hAL rfl
      cases a with
      | zero =>
        change T=(.O,0)::U at hU
        subst T
        have hL := pushOL1SingleExposes _ _ hl
        obtain ⟨k,V,hV⟩ := wPushAgainLong (2*(c/2)) U
        change pushWL (2*(c/2)+1) (pushWL 1 U)=(.W,0)::(.O,j)::L at hL
        rw [hV] at hL
        cases hL
      | succ a =>
        obtain ⟨b,U,hV⟩ := hAO rfl ⟨a,U,hU⟩
        cases hV
    | mBR =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | (simp at hr; done)
        | (simp at hl;done)
        | (dsimp only at hr
           rw [hr] at hv
           have bad := rightClockValidTail _ _ hv
           simp [validSideR] at bad)
    | mCL =>
      macro_cases hs into s <;> try contradiction
      all_goals first
        | exact (hcno rfl ⟨_,_,rfl⟩).elim
        | exact (hcZ rfl ⟨_,_,rfl⟩).elim
        | exact (pushOL3NotSingle _ _ hl).elim
        | (simp at hl)
    | mEL =>
      obtain ⟨k,U,hU⟩ := he rfl
      change S=(.W,k)::U at hU
      subst S
      macro_cases hs into s <;> try contradiction
      all_goals simp [pushOR,pushZ1R] at hr
    | mFL => macro_cases hs into s <;> contradiction

set_option maxHeartbeats 2600000 in
theorem fPairZeroTallWordOneConflict {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mFL) (j w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.W,0)::(.O,j+3)::L)
    (hr : s.R=(.Z,0)::(.O,0)::(.Z,0)::(.W,w)::R) : False := by
  cases h with
  | root => cases hm
  | @next i p s hp hs =>
    have hpre : NoAShortObstructionBefore i := fun z hz u hu => ho z (by omega) u hu
    have hre := macroAtReach hp
    have hv := canonical _ hre
    rcases p with ⟨m,T,S⟩
    cases m with
    | mAR =>
      macro_cases hs into s <;> try contradiction
      obtain ⟨hd,hR⟩ := ndTailORToOneZWord _ _ _ _ hv.2 (ndRightPushZOneO _ R w hr)
      subst_vars
      exact aWordOneOHeadNoRightTwo hp canonical guarded rfl _ _ _ rfl rfl
    | mBR =>
      macro_cases hs into s <;> try contradiction
      have he := ndPushOROne _ _ _ (ndRightPushZOneO _ R w hr)
      obtain ⟨hd,hR⟩ := ndTailWRToZWord _ _ _ _ he
      subst_vars
      obtain ⟨rfl,hT⟩ := foldZeroToOneWordOGeneral _ _ _ (j+3) hv.1 (pushOL1SingleExposes _ _ hl)
      dsimp only at hT
      rw [hT] at hp
      obtain ⟨k,U,hk,hF⟩ := bRightOneWordNeedsFOneTall hp canonical guarded hpre rfl _ rfl
      have hs := macroAtStepTo hF (hk.symm ▸ hp)
      have hU := fAtLeastFourLeftComesFromWordOne 0 (j+2) rfl _ _ _ _ (canonical _ (macroAtReach hF)).1 hs rfl
      subst U
      exact fFoldWordOneZeroConflict hF canonical guarded (fun z hz u hu => ho z (by omega) u hu)
        rfl j 0 L ((.W,w)::R) rfl rfl
    | mCL => macro_cases hs into s <;> contradiction
    | mEL => macro_cases hs into s <;> contradiction
    | mFL =>
      obtain ⟨a,U,hU,ha⟩ := shortAFBeforeObstruction hp canonical guarded hpre (Or.inr rfl)
      change T=_ at hU
      subst T
      rcases ha with rfl | rfl <;> macro_cases hs into s <;> contradiction

theorem eTallClockExcessNeedsEarlierBuriedE {n : Nat} {s : Config} (h : MacroAt n s)
    (canonical : ∀ u, MacroReach u → validSideL u.L=true ∧ validSideR u.R=true)
    (guarded : ∀ u, MacroReach u → accMode u.mode (dfaL u.L) (dfaR u.R)=true)
    (ho : NoAShortObstructionBefore n)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L)) (hm : s.mode=.mEL)
    (j w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,j+5)::L) (hr : s.R=(.W,1)::(.O,1)::(.W,w)::R) :
    ∃ i, i+11=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,1)::(.O,j+3)::L,(.W,w+1)::R⟩ := by
  obtain ⟨i,hi,hB⟩ := eTallClockNeedsSevenEarlierB h canonical guarded ho hwide hm (j+3) w L R
    (by simpa [Nat.add_assoc] using hl) hr
  obtain ⟨k,T,hk,hF | hF⟩ := bRightPairNeedsFOrigins hB canonical guarded
    (fun z hz u hu => ho z (by omega) u hu) rfl _ rfl
  · have hs := macroAtStepTo hF (hk.symm ▸ hB)
    have hT := fAtLeastFourLeftComesFromWordOne 0 (j+3) rfl _ _ _ _ (canonical _ (macroAtReach hF)).1 hs rfl
    subst T
    exact (fPairZeroTallWordOneConflict hF canonical guarded (fun z hz u hu => ho z (by omega) u hu)
      rfl j (w+1) L R rfl rfl).elim
  · have hs := macroAtStepTo hF (hk.symm ▸ hB)
    have hT := fAtLeastFourLeftComesFromWordOne 2 (j+3) rfl _ _ _ _ (canonical _ (macroAtReach hF)).1 hs rfl
    subst T
    obtain ⟨a,ha,hE⟩ := fThreeWordPairNeedsBareE hF canonical guarded
      (fun z hz u hu => ho z (by omega) u hu) rfl 0 (w+1) _ R rfl rfl
    exact ⟨a,by omega,hE⟩

#print axioms eTallClockExcessNeedsEarlierBuriedE
end BB6.H452
