import F368BufferedEpisode

/- Project the clocked physical scanner onto the actual wire
alphabet: 0, 1, and separator 2. A halted path has no successful
wire output. A completed path copies all unconsumed input left bits. -/
namespace BB6.F368.BufferedWire
open BB6.F368.TwoSweep
open BB6.F368.BufferedStep
open BB6.F368.BufferedEpisode
open BB6.F368.RightLanguage (Lang)

def bit (b : Bool) : Nat := if b then 1 else 0
def bits (bs : List Bool) : List Nat := bs.map bit

inductive State where
  | start | z | zo | active (t : Top) (p : Pending) | copy | halt | bad
  deriving DecidableEq, Repr

def step : State → Bool → State × List Nat
  | .start,false => (.z,[])
  | .z,true => (.zo,[])
  | .zo,false => (.active .p .e,[])
  | .copy,b => (.copy,[bit b])
  | .halt,_ => (.halt,[])
  | .active t p,b =>
    match act t p b with
    | .keep _ u p' w => (.active u p',bits w)
    | .done _ x ell w => (.copy,bits w++[2,bit x]++bits ell)
    | .stop .. => (.halt,[])
  | _,_ => (.bad,[])

def run (s : State) : List Bool → State × List Nat
  | [] => (s,[])
  | b::bs =>
    let (u,w) := step s b
    let (v,q) := run u bs
    (v,w++q)

theorem runAppend (s : State) (as bs : List Bool) :
    run s (as++bs)=
      ((run (run s as).1 bs).1,(run s as).2++(run (run s as).1 bs).2) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append,run]
    rw [ih]
    simp only [List.append_assoc]

theorem copyRun (bs : List Bool) : run .copy bs=(.copy,bits bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change ((run .copy bs).1,[bit b]++(run .copy bs).2)=_
    rw [ih]; rfl

theorem haltRun (bs : List Bool) : run .halt bs=(.halt,[]) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change ((run .halt bs).1,[]++(run .halt bs).2)=_
    rw [ih]; rfl

def ResultMatch (c : Trace) (v : State × List Nat) : Prop :=
  match c with
  | .openRun _ t p w => v=(.active t p,bits w)
  | .doneRun _ x rem w => v=(.copy,bits w++[2,bit x]++bits rem)
  | .stopRun .. => v.1=.halt

theorem frontMatch (c : Trace) (k : Nat) (w : List Bool)
    (v : State × List Nat) (H : ResultMatch c v) :
    ResultMatch (c.front k w) (v.1,bits w++v.2) := by
  cases c <;> simp only [ResultMatch,Trace.front] at H ⊢
  · rw [H]; simp [bits]
  · rw [H]; simp [bits,List.append_assoc]
  · exact H

theorem runActive (t : Top) (p : Pending) (bs : List Bool) :
    ResultMatch (stream t p bs) (run (.active t p) bs) := by
  induction bs generalizing t p with
  | nil => rfl
  | cons b bs ih =>
    cases E : act t p b with
    | keep k u p' w =>
      simp only [stream,run,step,E]
      exact frontMatch _ _ _ _ (ih _ _)
    | done k x l w =>
      simp only [stream,run,step,E,copyRun,ResultMatch,bits,List.map_append,List.append_assoc]
    | stop k w =>
      simp only [stream,run,step,E,haltRun,ResultMatch]

theorem runBoot (bs : List Bool) :
    run .start ([false,true,false]++bs)=run (.active .p .e) bs := by
  simp only [runAppend]
  rfl

def encode (x : Bool) (ell rho : List Bool) : List Nat :=
  bits rho.reverse ++ [2,bit x] ++ bits ell

private theorem finiteZeroWord (w : List Bool) : FiniteSide (pre w zeroSide) := by
  refine ⟨w.length,?_⟩
  induction w with
  | nil => intro i _; rfl
  | cons b w ih =>
    intro i H
    cases i with
    | zero => simp at H
    | succ i =>
      change pre w zeroSide i=false
      exact ih i (by simp at H; omega)

/-- All input words in the certified physical right language have
a successful wire serialization iff the buffered episode returns
A. The theorem explicitly supplies that path, or a D1 endpoint.
The outer numeric transducer's guessed alignment and its numeric
table are not assumed as part of this theorem. -/
theorem wireLiteral (x : Bool) (ell rho : List Bool)
    (pr : Prefix101 (pre rho zeroSide)) (hr : Lang (pre rho zeroSide)) :
    ∃ (v : Bool) (vs : List Bool) (T : Side) (cs : List Bool) (c : Trace),
      pre rho zeroSide=pre (rightWords (vs++[v])) (push false T) ∧
      ReverseSweep.bank x vs=[false,true,false]++cs ∧ 0<vs.length ∧
      let n := 2*(vs.length+1)+(if v then 2 else 4)+3+c.clock
      let out := run .start (ReverseSweep.bank x vs++ell++List.replicate 12 false)
      zrun n (a x (pre ell zeroSide) (pre rho zeroSide))=
        some (c.endpoint zeroSide (push false T)) ∧
      (out.1=.copy ∨ out.1=.halt) ∧ ResultMatch c out ∧
      BufferedFrame.Trace.frame c (push false T) := by
  have F : FiniteSide (pre rho zeroSide) := finiteZeroWord rho
  obtain ⟨v,vs,T,cs,shape,rank,boot,H,J,K⟩ := literalBufferedEpisode x ell (pre rho zeroSide) F pr hr
  let c := stream .p .e (cs++ell++List.replicate 12 false)
  refine ⟨v,vs,T,cs,c,shape,boot,rank,H,?_⟩
  rw [boot,List.append_assoc,List.append_assoc,runBoot]
  have A := runActive .p .e (cs++(ell++List.replicate 12 false))
  rw [←List.append_assoc] at A ⊢
  refine ⟨?_,A,K⟩
  cases C : c with
  | openRun k t p w =>
    have K := J
    change c.control=.hit ∨ c.control=.exit at K
    rw [C,Trace.control] at K
    cases t <;> cases p <;> rcases K with K|K <;> contradiction
  | doneRun k h ell w =>
    change ResultMatch c _ at A
    rw [C,ResultMatch] at A
    exact Or.inl (congrArg Prod.fst A)
  | stopRun k ell w =>
    change ResultMatch c _ at A
    rw [C,ResultMatch] at A
    exact Or.inr A

#print axioms runActive
#print axioms wireLiteral
end BB6.F368.BufferedWire
