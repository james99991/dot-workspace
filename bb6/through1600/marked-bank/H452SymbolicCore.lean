import H452SymbolicLiteral

namespace BB6.H452.Symbolic
set_option maxHeartbeats 0

abbrev Rail := Nat × List Nat

def decodeRails : SR → Option (List Rail)
  | [] => some []
  | (.O,1,_)::(.W,b,ts)::R => (decodeRails R).map (fun r => (b,ts)::r)
  | _ => none

def packRails : List Rail → SR
  | [] => []
  | (b,ts)::R => (.O,1,[])::(.W,b,ts)::packRails R

def bases (R : List Rail) : List Nat := R.map Prod.fst
def names (R : List Rail) : List (List Nat) := R.map Prod.snd
def offsets (env : Nat → Nat) (R : List Rail) : List Nat := R.map (fun x => bonus env x.2)
def align (R : List Nat) (T : List (List Nat)) : List Rail := List.zip R T

@[simp] theorem evalPack (env) (R : List Rail) :
    evalR env (packRails R) = corePack (List.zipWith Nat.add (bases R) (offsets env R)) := by
  induction R with
  | nil => rfl
  | cons h R ih =>
    obtain ⟨b,ts⟩ := h
    change (.O,1)::(.W,b+bonus env ts)::evalR env (packRails R) =
      (.O,1)::(.W,b+bonus env ts)::corePack (List.zipWith Nat.add (bases R) (offsets env R))
    rw [ih]

private theorem decodePack (T : SR) (R : List Rail) (H : decodeRails T=some R) :
    evalR env T = evalR env (packRails R) := by
  match T with
  | [] =>
    simp only [decodeRails,Option.some.injEq] at H
    subst R
    rfl
  | (.O,1,_)::(.W,b,ts)::u =>
    cases V : decodeRails u with
    | none => simp [decodeRails,V] at H
    | some rr =>
      simp only [decodeRails,V,Option.map_some,Option.some.injEq] at H
      subst R
      simp only [evalR_O,evalR_W,packRails,decodePack u rr V]
  | (.O,1,_)::[] => simp [decodeRails] at H
  | (.O,1,_)::(.O,_,_)::_ => simp [decodeRails] at H
  | (.O,1,_)::(.Z,_,_)::_ => simp [decodeRails] at H
  | (.O,0,_)::_ => simp [decodeRails] at H
  | (.O,_+2,_)::_ => simp [decodeRails] at H
  | (.W,_,_)::_ => simp [decodeRails] at H
  | (.Z,_,_)::_ => simp [decodeRails] at H

private theorem evalAlign (env) (S : List Nat) (R : List Rail)
    (L : S.length=R.length) :
    evalR env (packRails (align S (names R)))=corePack
      (List.zipWith Nat.add S (offsets env R)) := by
  induction R generalizing S with
  | nil => cases S <;> simp_all [evalR,packRails,align,names,offsets,corePack.eq_1]
  | cons h R ih =>
    cases S with
    | nil => simp at L
    | cons c S =>
      obtain ⟨b,ts⟩ := h
      have K : S.length=R.length := by simpa using L
      change ((.O,1)::(.W,c+bonus env ts)::evalR env (packRails (align S (names R)))) =
        ((.O,1)::(.W,c+bonus env ts)::corePack (List.zipWith Nat.add S (offsets env R)))
      rw [ih S K]

def coreFinish (short : Bool) (out : SL) (b : Nat) (ts : List Nat) (T : SR) :
    Option (Nat × SymConfig) := do
  let rails ← decodeRails T
  let fee := if short then 2 else 4
  if checkClockBudgetAged fee (b::bases rails) then
    match clockSweep fee (b::bases rails) with
    | [] => none
    | c::S =>
      some (if short then shortCount rails.length else coreCount rails.length,
        ⟨.mBR,out,(.W,c+1,ts)::packRails (align S (names rails))⟩)
  else none

def core : SymConfig → Option (Nat × SymConfig)
  | ⟨.mBR,(.O,2,_)::(.W,a+2,as)::L,(.O,0,_)::(.Z,0,_)::(.O,0,_)::(.W,b,bs)::R⟩ =>
    coreFinish false ((.O,1,[])::(.W,a+1,as)::L) b bs R
  | ⟨.mBR,(.O,2,_)::(.W,0,[])::(.Z,0,_)::(.W,a,as)::L,(.O,0,_)::(.Z,0,_)::(.O,0,_)::(.W,b,bs)::R⟩ =>
    coreFinish true ((.O,1,[])::(.W,a+1,as)::L) b bs R
  | _ => none

private theorem coreFinish_sound (env : Nat → Nat) (short : Bool) (a b : Nat)
    (as bs : List Nat) (L : SL) (T : SR) {n k : Nat} {t : SymConfig}
    (Run : coreFinish short ((.O,1,[])::(.W,a+1,as)::L) b bs T=some (k,t))
    (At : MacroAt n (interp env ⟨.mBR,
      (if short then (.O,2,[])::(.W,0,[])::(.Z,0,[])::(.W,a,as)::L
       else (.O,2,[])::(.W,a+2,as)::L),
      (.O,0,[])::(.Z,0,[])::(.O,0,[])::(.W,b,bs)::T⟩)) :
    MacroAt (n+k) (interp env t) := by
  cases V : decodeRails T with
  | none => simp [coreFinish,V] at Run
  | some rails =>
    let f := if short then 2 else 4
    cases G : checkClockBudgetAged f (b::bases rails)
    · simp [coreFinish,V,show (if short then 2 else 4) = f by rfl,G] at Run
    · have Budget := checkClockBudgetAgedSound f (b::bases rails) G
      cases S : clockSweep f (b::bases rails) with
      | nil => simp [coreFinish,V,show (if short then 2 else 4) = f by rfl,G,S] at Run
      | cons c rest =>
        have Len : rest.length=rails.length := by
          have K := clockSweep_length f (b::bases rails)
          rw [S] at K
          simpa [bases] using K
        have EO : (bonus env bs)%2=0 := bonus_even env bs
        have E : ∀ v∈offsets env rails,v%2=0 := by
          intro v M
          simp only [offsets,List.mem_map] at M
          obtain ⟨r,_,rfl⟩ := M
          exact bonus_even env r.2
        have Z : (bases rails).length=(offsets env rails).length := by simp [bases,offsets]
        have Read := (decodePack T rails V).trans (evalPack env rails)
        have Out := evalAlign env rest rails Len
        simp [coreFinish,V,show (if short then 2 else 4) = f by rfl,G,S] at Run
        obtain ⟨rfl,rfl⟩ := Run
        cases short
        · have Start : MacroAt n ⟨.mBR,(.O,2)::(.W,(a+bonus env as)+2)::evalL env L,
              oddRelayFeed ((b+bonus env bs)::List.zipWith Nat.add (bases rails) (offsets env rails))⟩ := by
            simpa [interp,oddRelayFeed,Read,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using At
          have F := h452TallCorePayloadExact (a+bonus env as) b c (bonus env bs) (bases rails) rest
              (offsets env rails) (evalL env L) Z EO E Budget S Start
          simpa [interp,bases,Out,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using F
        · have Start : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,a+bonus env as)::evalL env L,
              oddRelayFeed ((b+bonus env bs)::List.zipWith Nat.add (bases rails) (offsets env rails))⟩ := by
            simpa [interp,oddRelayFeed,Read] using At
          have F := h452ShortCorePayloadExact (a+bonus env as) b c (bonus env bs) (bases rails) rest
              (offsets env rails) (evalL env L) Z EO E Budget S Start
          simpa [interp,bases,Out,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using F


theorem core_sound (env : Nat → Nat) {s t : SymConfig} {n k : Nat}
    (Run : core s=some (k,t)) (At : MacroAt n (interp env s)) :
    MacroAt (n+k) (interp env t) := by
  unfold core at Run
  split at Run
  · apply coreFinish_sound env false _ _ _ _ _ _ Run
    simpa [interp] using At
  · apply coreFinish_sound env true _ _ _ _ _ _ Run
    simpa [interp] using At
  · contradiction

def tick (kernel : Bool) (x : SymConfig) : Option (Nat × SymConfig) :=
  if kernel then core x else (literal x).map (fun z => (1,z))

def replay : List Bool → SymConfig → Option (Nat × SymConfig)
  | [],s => some (0,s)
  | q::qs,s => do
    let (a,t) ← tick q s
    let (b,u) ← replay qs t
    some (a+b,u)

theorem tick_sound (env) (flag) {s t : SymConfig} {n k : Nat}
    (Run : tick flag s=some (k,t)) (At : MacroAt n (interp env s)) :
    MacroAt (n+k) (interp env t) := by
  cases flag with
  | true => exact core_sound env Run At
  | false =>
    cases V : literal s with
    | none => simp [tick,V] at Run
    | some u =>
      simp [tick,V] at Run
      obtain ⟨rfl,rfl⟩ := Run
      exact .next At (literal_sound env V)

theorem replay_sound (env) (flags : List Bool) {s t : SymConfig} {n k : Nat}
    (Run : replay flags s=some (k,t)) (At : MacroAt n (interp env s)) :
    MacroAt (n+k) (interp env t) := by
  induction flags generalizing n k s with
  | nil =>
    simp [replay] at Run
    obtain ⟨rfl,rfl⟩ := Run
    simpa using At
  | cons f fs ih =>
    cases T : tick f s with
    | none => simp [replay,T] at Run
    | some a =>
      obtain ⟨j,u⟩ := a
      cases R : replay fs u with
      | none => simp [replay,T,R] at Run
      | some b =>
        obtain ⟨m,v⟩ := b
        simp [replay,T,R] at Run
        obtain ⟨rfl,rfl⟩ := Run
        rw [←Nat.add_assoc]
        exact ih R (tick_sound env f T At)

#print axioms core_sound
#print axioms replay_sound
end BB6.H452.Symbolic
