import H452LateBase
namespace BB6.H452
set_option maxHeartbeats 0

/-! Literal payload rules for symbolic replay. All lengths are stored,
i.e. one less than the physical run length. An even nonnegative
surplus leaves the two A parity tests unchanged. -/

theorem h452PayloadAReadEven (w : Nat) (Even : w%2=0)
    (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mAR,L,(.W,w)::R⟩ =
      some ⟨.mBR,pushWL w (pushZ1L (pushOL 1 L)),pushOR 1 R⟩ := by
  have E : 2*(w/2)=w := by omega
  simp [stepMacro,Even,E]

theorem h452PayloadAReadOdd (w : Nat) (Odd : w%2=1)
    (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mAR,L,(.W,w)::R⟩ =
      some ⟨.mAR,pushOL 1 (pushWL w (pushZ1L (pushOL 1 L))),R⟩ := by
  have E : 2*(w/2)+1=w := by omega
  simp [stepMacro,Odd,E]

theorem h452PayloadBReadWide (w : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mBR,L,(.W,w+1)::R⟩ = some ⟨.mCL,L,(.O,2)::(.W,w)::R⟩ := rfl

theorem h452PayloadBReadSecondWide (d w : Nat)
    (x : TokL × Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mBR,x::L,(.O,d)::(.W,w+1)::R⟩ =
      some ⟨.mFL,pushOL 1 (pushZL (d+1) (x::L)),(.Z,0)::(.O,0)::(.W,w)::R⟩ := rfl

theorem h452PayloadCReadWide (w : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mCL,(.W,w+1)::L,R⟩ = some ⟨.mAR,(.O,2)::(.W,w)::L,R⟩ := rfl

theorem h452PayloadCReadSecond (w : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mCL,(.O,2)::(.W,w)::L,R⟩ =
      some ⟨.mEL,L,pushWR (w+1) (pushZ1R (pushZ1R (pushOR 1 R)))⟩ := rfl

theorem h452PayloadERead (w : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mEL,(.W,w)::L,R⟩ = some ⟨.mEL,L,pushWR (w+1) R⟩ := rfl

theorem h452PayloadEReadSecond (w : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mEL,(.O,0)::(.W,w)::L,R⟩ =
      some ⟨.mEL,L,pushWR (w+1) (pushZ1R R)⟩ := rfl

theorem h452PayloadFReadSecondWide (d w : Nat) (Even : d%2=0)
    (L : List (TokL × Nat)) (R : List (TokR × Nat)) :
    stepMacro ⟨.mFL,(.O,d)::(.W,w+1)::L,R⟩ =
      some ⟨.mBR,(.O,2)::(.W,w)::L,pushOR 1 (push01PairsR (d/2) R)⟩ := by
  simp [stepMacro,Even,tailWL,pushOL]

/-- A proof schedule may explicitly choose the literal even if an
enlarged payload would also permit a compressed core. -/
def h452ChosenTick (core : Bool) (s : Config) : Option (Nat × Config) :=
  if core then bCertCore s else (stepMacro s).map (fun t => (1,t))

theorem h452ChosenTickSound {n k : Nat} {s t : Config} (core : Bool)
    (C : h452ChosenTick core s=some (k,t)) (H : MacroAt n s) : MacroAt (n+k) t := by
  cases core with
  | true => exact bCertCore_sound C H
  | false =>
    change (stepMacro s).map (fun t => (1,t))=some (k,t) at C
    cases E : stepMacro s with
    | none => simp [E] at C
    | some u =>
      simp only [E,Option.map_some,Option.some.injEq,Prod.mk.injEq] at C
      obtain ⟨rfl,rfl⟩ := C
      exact .next H E

def h452ChosenRun : List Bool → Config → Option (Nat × Config)
  | [], s => some (0,s)
  | c::cs, s => do
    let (a,t) ← h452ChosenTick c s
    let (b,u) ← h452ChosenRun cs t
    some (a+b,u)

theorem h452ChosenRunSound (cs : List Bool) {n k : Nat} {s t : Config}
    (Run : h452ChosenRun cs s=some (k,t)) (H : MacroAt n s) : MacroAt (n+k) t := by
  induction cs generalizing n k s with
  | nil =>
    simp only [h452ChosenRun,Option.some.injEq,Prod.mk.injEq] at Run
    obtain ⟨rfl,rfl⟩ := Run
    simpa using H
  | cons c cs ih =>
    cases E : h452ChosenTick c s with
    | none => simp [h452ChosenRun,E] at Run
    | some x =>
      obtain ⟨a,u⟩ := x
      cases F : h452ChosenRun cs u with
      | none => simp [h452ChosenRun,E,F] at Run
      | some x =>
        obtain ⟨b,v⟩ := x
        simp [h452ChosenRun,E,F] at Run
        obtain ⟨rfl,rfl⟩ := Run
        rw [←Nat.add_assoc]
        exact ih F (h452ChosenTickSound c E H)

#print axioms h452PayloadAReadEven
#print axioms h452PayloadAReadOdd
#print axioms h452PayloadBReadWide
#print axioms h452PayloadBReadSecondWide
#print axioms h452PayloadCReadWide
#print axioms h452PayloadCReadSecond
#print axioms h452PayloadERead
#print axioms h452PayloadEReadSecond
#print axioms h452PayloadFReadSecondWide
#print axioms h452ChosenRunSound
end BB6.H452
