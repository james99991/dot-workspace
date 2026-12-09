import H452SymbolicPrimitives
namespace BB6.H452.Symbolic
set_option maxHeartbeats 0

structure SymConfig where
  mode : ListCounterMode
  L : SL
  R : SR
  deriving DecidableEq

def interp (env : Nat → Nat) (s : SymConfig) : Config :=
  ⟨s.mode,evalL env s.L,evalR env s.R⟩

def sPushCountWL : Nat → List Nat → SL → Option SL
  | 0,[],xs => some xs
  | 0,_::_,_ => none
  | k+1,ts,xs => some (sPushWL k ts xs)

private theorem evalPushCountWL (env) (k) (ts : List Nat) {xs ys : SL}
    (H : sPushCountWL k ts xs = some ys) :
    evalL env ys = pushWL (k+bonus env ts) (evalL env xs) := by
  cases k with
  | zero => cases ts <;> simp_all [sPushCountWL,pushWL]
  | succ k =>
    simp only [sPushCountWL,Option.some.injEq] at H
    subst ys
    rw [evalL_pushW,Nat.succ_add]

private theorem sameParity (env) (n) (ts : List Nat) :
    (n+bonus env ts)%2=n%2 := by have H := bonus_even env ts; omega

def literal (s : SymConfig) : Option SymConfig :=
  match s.mode with
  | .mAR =>
    match s.R with
    | [] => some ⟨.mBR, spushOL 1 s.L, []⟩
    | (.Z, 0, _) :: Rt => some ⟨.mBR, spushOL 1 s.L, Rt⟩
    | (.Z, d + 1, _) :: Rt => some ⟨.mCL, spushOL 1 s.L, spushOR 1 (sTailZR d Rt)⟩
    | (.O, d, _) :: Rt => some ⟨.mFL, s.L, spushZ1R (sTailOR d Rt)⟩
    | (.W, d, ts) :: Rt =>
      do
        let l ← sPushCountWL d ts (spushZ1L (spushOL 1 s.L))
        if d % 2 == 0 then some ⟨.mBR,l,spushOR 1 Rt⟩
        else some ⟨.mAR,spushOL 1 l,Rt⟩
  | .mBR =>
    match s.R with
    | [] => some ⟨.mCL, s.L, [(.O, 0, [])]⟩
    | (.Z, d, _) :: Rt => some ⟨.mCL, s.L, spushOR 1 (sTailZR d Rt)⟩
    | (.W, d, ts) :: Rt => (sTailWR d ts Rt).map (fun r => ⟨.mCL,s.L,spushOR 3 r⟩)
    | (.O, d, _) :: Rt =>
      let L1 := spushZL (d + 1) s.L
      match Rt with
      | [] => some ⟨.mAR, spushOL 1 L1, []⟩
      | (.Z, 0, _) :: Rt2 => some ⟨.mAR, spushOL 1 L1, Rt2⟩
      | (.Z, 1, _) :: Rt2 => some ⟨.mBR, spushOL 2 L1, Rt2⟩
      | (.Z, e + 2, _) :: Rt2 => some ⟨.mCL, spushOL 2 L1, spushOR 1 (sTailZR e Rt2)⟩
      | (.W, e, ts) :: Rt2 =>
        match s.L with
        | [] =>
          if e % 2 == 0 then
            some ⟨.mAR, [(.O, 0, []), (.W, e, ts)], Rt2⟩
          else
            some ⟨.mBR, [(.W, e, ts)], spushOR 1 Rt2⟩
        | _ :: _ =>
          (sTailWR e ts Rt2).map (fun r => ⟨.mFL,spushOL 1 L1,spushZ1R (spushOR 1 r)⟩)
      | (.O, _, _) :: _ => none
  | .mCL =>
    match s.L with
    | [] => some ⟨.mAR, [(.O, 0, [])], s.R⟩
    | (.Z, d, _) :: Lt => some ⟨.mAR, spushOL 1 (sTailZL d Lt), s.R⟩
    | (.W, d, ts) :: Lt => (sTailWL d ts Lt).map (fun l => ⟨.mAR,spushOL 3 l,s.R⟩)
    | (.O, 0, _) :: Lt => some ⟨.mBR, Lt, spushOR 1 s.R⟩
    | (.O, 1, _) :: Lt => some ⟨.mEL, Lt, spushZ1R (spushOR 1 s.R)⟩
    | (.O, 2, _) :: Lt =>
      let R1 := spushZ1R (spushZ1R (spushOR 1 s.R))
      match Lt with
      | [] => some ⟨.mCL, [], spushOR 1 R1⟩
      | (.Z, 0, _) :: Lt2 => some ⟨.mCL, Lt2, spushOR 1 R1⟩
      | (.Z, e + 1, _) :: Lt2 => some ⟨.mAR, spushOL 1 (sTailZL e Lt2), spushOR 1 R1⟩
      | (.W, e, ts) :: Lt2 => some ⟨.mEL, Lt2, sPushWR e ts R1⟩
      | (.O, _, _) :: _ => none
    | (.O, d + 3, _) :: Lt =>
      some ⟨.mAR, spushOL 1 (spushZ1L (sTailOL d Lt)), spushZ1R (spushOR 1 s.R)⟩
  | .mEL =>
    match s.L with
    | [] => some ⟨.mCL, [], spushOR 1 s.R⟩
    | (.Z, 0, _) :: Lt => some ⟨.mCL, Lt, spushOR 1 s.R⟩
    | (.Z, d + 1, _) :: Lt => some ⟨.mAR, spushOL 1 (sTailZL d Lt), spushOR 1 s.R⟩
    | (.W, d, ts) :: Lt => some ⟨.mEL, Lt, sPushWR d ts s.R⟩
    | (.O, 0, _) :: Lt =>
      let R1 := spushZ1R s.R
      match Lt with
      | [] => some ⟨.mCL, [], spushOR 1 R1⟩
      | (.Z, 0, _) :: Lt2 => some ⟨.mCL, Lt2, spushOR 1 R1⟩
      | (.Z, e + 1, _) :: Lt2 => some ⟨.mAR, spushOL 1 (sTailZL e Lt2), spushOR 1 R1⟩
      | (.W, e, ts) :: Lt2 => some ⟨.mEL, Lt2, sPushWR e ts R1⟩
      | (.O, _, _) :: _ => none
    | (.O, d + 1, _) :: Lt =>
      some ⟨.mAR, spushOL 1 (spushZ1L (sTailOL d Lt)), s.R⟩
  | .mFL =>
    match s.L with
    | [] => none
    | (.Z, _, _) :: _ => none
    | (.W, _, _) :: _ => none
    | (.O, d, _) :: Lt =>
      let q := d / 2
      if d % 2 == 1 then
        some ⟨.mFL, Lt, sPushPairsR (q + 1) s.R⟩
      else
        let R1 := spushOR 1 (sPushPairsR q s.R)
        match Lt with
        | [] => some ⟨.mBR, [(.O, 0, [])], R1⟩
        | (.Z, e, _) :: Lt2 => some ⟨.mBR, spushOL 1 (sTailZL e Lt2), R1⟩
        | (.W, e, ts) :: Lt2 => (sTailWL e ts Lt2).map (fun l => ⟨.mBR,spushOL 3 l,R1⟩)
        | (.O, _, _) :: _ => none


@[simp] theorem evalL_nil (env) : evalL env []=[] := rfl
@[simp] theorem evalL_Z (env) (n) (ts : List Nat) (xs : SL) :
  evalL env ((.Z,n,ts)::xs)=(.Z,n)::evalL env xs := rfl
@[simp] theorem evalL_O (env) (n) (ts : List Nat) (xs : SL) :
  evalL env ((.O,n,ts)::xs)=(.O,n)::evalL env xs := rfl
@[simp] theorem evalL_W (env) (n) (ts : List Nat) (xs : SL) :
  evalL env ((.W,n,ts)::xs)=(.W,n+bonus env ts)::evalL env xs := rfl
@[simp] theorem evalR_nil (env) : evalR env []=[] := rfl
@[simp] theorem evalR_Z (env) (n) (ts : List Nat) (xs : SR) :
  evalR env ((.Z,n,ts)::xs)=(.Z,n)::evalR env xs := rfl
@[simp] theorem evalR_O (env) (n) (ts : List Nat) (xs : SR) :
  evalR env ((.O,n,ts)::xs)=(.O,n)::evalR env xs := rfl
@[simp] theorem evalR_W (env) (n) (ts : List Nat) (xs : SR) :
  evalR env ((.W,n,ts)::xs)=(.W,n+bonus env ts)::evalR env xs := rfl

private theorem transportTailL (env) (d) (ts : List Nat)
    (r : SR) (q : ListCounterMode) (l : SL) (u : SymConfig)
    (H : (sTailWL d ts l).map (fun ll => (⟨q,spushOL 3 ll,r⟩ : SymConfig))=some u) :
    some (⟨q,pushOL 3 (tailWL (d+bonus env ts) (evalL env l)),evalR env r⟩ : Config)=
      some (interp env u) := by
  cases V : sTailWL d ts l with
  | none => simp [V] at H
  | some l' =>
    simp only [V,Option.map_some,Option.some.injEq] at H
    subst u
    simp only [interp,evalL_pushO,evalL_tailW env d ts V]

/-- Every accepted symbolic literal step is an original macro transition
for every assignment of the independent even surpluses. -/
theorem literal_sound (env : Nat → Nat) {s t : SymConfig}
    (H : literal s=some t) : stepMacro (interp env s)=some (interp env t) := by
  rcases s with ⟨mode,l,r⟩
  cases mode with
  | mAR =>
    cases r with
    | nil =>
      simp only [literal,Option.some.injEq] at H
      subst t
      simp [interp,stepMacro]
    | cons hd r =>
      obtain ⟨tag,d,ds⟩ := hd
      cases tag with
      | Z =>
        cases d <;> (simp only [literal,Option.some.injEq] at H; subst t; simp [interp,stepMacro])
      | O =>
        simp only [literal,Option.some.injEq] at H
        subst t
        simp [interp,stepMacro]
      | W =>
        cases U : sPushCountWL d ds (spushZ1L (spushOL 1 l)) with
        | none => simp [literal,U] at H
        | some z =>
          have Q := evalPushCountWL env d ds U
          have P := sameParity env d ds
          by_cases D : d%2=0
          · simp [literal,U,D] at H
            subst t
            have E : (d+bonus env ds)%2=0 := P.trans D
            simp only [interp,evalR_W,h452PayloadAReadEven _ E,evalR_pushO,Q,evalL_pushZ,evalL_pushO]
          · simp [literal,U,D] at H
            subst t
            have E : (d+bonus env ds)%2=1 := by omega
            simp only [interp,evalR_W,h452PayloadAReadOdd _ E,evalL_pushO,Q,evalL_pushZ]
  | mBR =>
    cases r with
    | nil =>
      simp only [literal,Option.some.injEq] at H
      subst t
      simp [interp,stepMacro]
    | cons hd r =>
      obtain ⟨tag,d,ds⟩ := hd
      cases tag with
      | Z =>
        simp only [literal,Option.some.injEq] at H
        subst t
        simp [interp,stepMacro]
      | W =>
        cases V : sTailWR d ds r with
        | none => simp [literal,V] at H
        | some rr =>
          simp [literal,V] at H
          subst t
          simp [interp,stepMacro,evalR_tailW env d ds V]
      | O =>
        cases r with
        | nil =>
          simp only [literal,Option.some.injEq] at H
          subst t
          simp [interp,stepMacro]
        | cons hd2 rr =>
          obtain ⟨tag,e,es⟩ := hd2
          cases tag with
          | O => simp [literal] at H
          | Z =>
            cases e with
            | zero =>
              simp only [literal,Option.some.injEq] at H
              subst t
              simp [interp,stepMacro]
            | succ e =>
              cases e <;> (simp only [literal,Option.some.injEq] at H; subst t; simp [interp,stepMacro])
          | W =>
            cases l with
            | nil =>
              have P := sameParity env e es
              by_cases D : e%2=0 <;>
                (simp [literal,D] at H; subst t; simp [interp,stepMacro,P,D])
            | cons hd l =>
              cases V : sTailWR e es rr with
              | none => simp [literal,V] at H
              | some rs =>
                simp [literal,V] at H
                subst t
                change some (⟨.mFL,pushOL 1 (pushZL (d+1) (evalL env (hd::l))),
                  pushZ1R (pushOR 1 (tailWR (e+bonus env es) (evalR env rr)))⟩ : Config)=_ 
                simp [interp,evalR_tailW env e es V]
  | mCL =>
    cases l with
    | nil =>
      simp only [literal,Option.some.injEq] at H
      subst t
      simp [interp,stepMacro]
    | cons hd ll =>
      obtain ⟨tag,d,ds⟩ := hd
      cases tag with
      | Z =>
        simp only [literal,Option.some.injEq] at H
        subst t
        simp [interp,stepMacro]
      | W =>
        exact transportTailL env d ds r .mAR ll t H
      | O =>
        cases d with
        | zero =>
          simp only [literal,Option.some.injEq] at H
          subst t
          simp [interp,stepMacro]
        | succ d =>
          cases d with
          | zero =>
            simp only [literal,Option.some.injEq] at H
            subst t
            simp [interp,stepMacro]
          | succ d =>
            cases d with
            | succ d =>
              simp only [literal,Option.some.injEq] at H
              subst t
              simp [interp,stepMacro]
            | zero =>
              cases ll with
              | nil =>
                simp only [literal,Option.some.injEq] at H
                subst t
                simp [interp,stepMacro]
              | cons hd2 ll =>
                obtain ⟨tag,e,es⟩ := hd2
                cases tag with
                | O => simp [literal] at H
                | Z =>
                  cases e <;> (simp only [literal,Option.some.injEq] at H; subst t; simp [interp,stepMacro])
                | W =>
                  simp only [literal,Option.some.injEq] at H
                  subst t
                  simp [interp,stepMacro]
  | mEL =>
    cases l with
    | nil =>
      simp only [literal,Option.some.injEq] at H
      subst t
      simp [interp,stepMacro]
    | cons hd ll =>
      obtain ⟨tag,d,ds⟩ := hd
      cases tag with
      | Z =>
        cases d <;> (simp only [literal,Option.some.injEq] at H; subst t; simp [interp,stepMacro])
      | W =>
        simp only [literal,Option.some.injEq] at H
        subst t
        simp [interp,stepMacro]
      | O =>
        cases d with
        | succ d =>
          simp only [literal,Option.some.injEq] at H
          subst t
          simp [interp,stepMacro]
        | zero =>
          cases ll with
          | nil =>
            simp only [literal,Option.some.injEq] at H
            subst t
            simp [interp,stepMacro]
          | cons hd2 ll =>
            obtain ⟨tag,e,es⟩ := hd2
            cases tag with
            | O => simp [literal] at H
            | Z =>
              cases e <;> (simp only [literal,Option.some.injEq] at H; subst t; simp [interp,stepMacro])
            | W =>
              simp only [literal,Option.some.injEq] at H
              subst t
              simp [interp,stepMacro]
  | mFL =>
    cases l with
    | nil => simp [literal] at H
    | cons hd ll =>
      obtain ⟨tag,d,ds⟩ := hd
      cases tag with
      | Z => simp [literal] at H
      | W => simp [literal] at H
      | O =>
        by_cases D : d%2=1
        · simp [literal,D] at H
          subst t
          simp [interp,stepMacro,D]
        · cases ll with
          | nil =>
            simp [literal,D] at H
            subst t
            simp [interp,stepMacro,D]
          | cons hd2 ll =>
            obtain ⟨tag,e,es⟩ := hd2
            cases tag with
            | O => simp [literal,D] at H
            | Z =>
              simp [literal,D] at H
              subst t
              simp [interp,stepMacro,D]
            | W =>
              have A : (sTailWL e es ll).map (fun l' => (⟨.mBR,spushOL 3 l',
                  spushOR 1 (sPushPairsR (d/2) r)⟩ : SymConfig))=some t := by
                simpa [literal,D] using H
              have Out := transportTailL env e es (spushOR 1 (sPushPairsR (d/2) r)) .mBR ll t A
              simpa [interp,stepMacro,D] using Out

#print axioms literal_sound

end BB6.H452.Symbolic
