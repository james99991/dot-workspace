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

end BB6.H452
