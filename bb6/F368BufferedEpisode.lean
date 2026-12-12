import F368ReverseSweep
import F368BufferedFrame

/- The physical normalized episode as a buffered stream. This
bridges the mathematical right and left passes without trusting
the compiled numeric transition table or the guessed delimiter. -/
namespace BB6.F368.BufferedEpisode
open BB6.F368.TwoSweep
open BB6.F368.BufferedStep
open BB6.F368.ReverseSweep
open BB6.F368.RightLanguage (Lang Base firstDepositOne rightBase)

theorem bankLength (x : Bool) (vs : List Bool) :
    (bank x vs).length=2*vs.length+2 := by
  have K (ys : List Bool) : (ys.flatMap pair).length=2*ys.length := by
    induction ys with
    | nil => rfl
    | cons b ys ih => simp [pair,ih]; omega
  simp [ReverseSweep.bank,K,pair]

private theorem prefixBoot {bs : List Bool} {L T : Side} (len : 3≤bs.length)
    (H : pre bs L=pre [false,true,false] T) : ∃ cs, bs=[false,true,false]++cs := by
  cases bs with
  | nil => simp at len
  | cons a r =>
    cases r with
    | nil => simp at len
    | cons b r =>
      cases r with
      | nil => simp at len
      | cons c cs =>
        have A : a=false := congrFun H 0
        have B : b=true := congrFun H 1
        have C : c=false := congrFun H 2
        exact ⟨cs,by rw [A,B,C]; rfl⟩

private theorem zeroPad (n : Nat) : pre (List.replicate n false) zeroSide=zeroSide := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change push false (pre (List.replicate n false) zeroSide)=zeroSide
    rw [ih]
    funext j
    cases j <;> rfl

theorem rightStreamBoot (x : Bool) (L R : Side) (fr : FiniteSide R)
    (pr : Prefix101 R) (hr : Lang R) :
    ∃ (v : Bool) (vs : List Bool) (T : Side) (cs : List Bool),
      R=pre (rightWords (vs++[v])) (push false T) ∧
      0<vs.length ∧ bank x vs=[false,true,false]++cs ∧ Base (push false T) := by
  obtain ⟨j,fj⟩ := fr
  obtain ⟨n,LL,RR,H⟩ := BB6.F368.WideGate.finiteRightSweep j x L R fj
  obtain ⟨U,boot⟩ := firstDepositOne H hr pr
  obtain ⟨v,vs,T,form,rr,left⟩ := startsAtPair H pr
  have K : 0<vs.length := by
    cases vs with
    | nil =>
      obtain ⟨S,hs⟩ := pr
      have N := congrFun (form.symm.trans hs) 2
      contradiction
    | cons b vs => simp
  obtain ⟨cs,C⟩ := prefixBoot (bs:=bank x vs) (by rw [bankLength]; omega) (left.symm.trans boot)
  exact ⟨v,vs,T,cs,form,K,C,rr ▸ rightBase H hr⟩

/-- This covers whole finite A episodes, including exact endpoint,
clock, and classified end state. Increasing the tape width does not
introduce a new case. The finite-table compilation check is separate. -/
theorem literalBufferedEpisode (x : Bool) (ell : List Bool) (R : Side)
    (fr : FiniteSide R) (pr : Prefix101 R) (hr : Lang R) :
    ∃ (v : Bool) (vs : List Bool) (T : Side) (cs : List Bool),
      R=pre (rightWords (vs++[v])) (push false T) ∧
      0<vs.length ∧ bank x vs=[false,true,false]++cs ∧
      let out := stream .p .e (cs++ell++List.replicate 12 false)
      let n := 2*(vs.length+1)+(if v then 2 else 4)+3+out.clock
      zrun n (a x (pre ell zeroSide) R)=some (out.endpoint zeroSide (push false T)) ∧
      (out.control=.hit ∨ out.control=.exit) ∧ BufferedFrame.Trace.frame out (push false T) := by
  obtain ⟨v,vs,T,cs,form,len,boot,base⟩ := rightStreamBoot x (pre ell zeroSide) R fr pr hr
  refine ⟨v,vs,T,cs,form,len,boot,?_⟩
  let out := stream .p .e (cs++ell++List.replicate 12 false)
  let n := 2*(vs.length+1)+(if v then 2 else 4)
  have H := literalRightBank x v vs (pre ell zeroSide) T
  rw [← form,boot,preAppend] at H
  have Z : pre (cs++ell++List.replicate 12 false) zeroSide=pre cs (pre ell zeroSide) := by
    rw [preAppend,zeroPad,preAppend]
  have F := streamSound .p .e (cs++ell++List.replicate 12 false) zeroSide (push false T) trivial
  have J := F.2
  rw [Z] at J
  change zrun (n+3+out.clock) (a x (pre ell zeroSide) R)=
    some (out.endpoint zeroSide (push false T)) ∧ _
  refine ⟨?_,eofTerminal12 _ _ _,BufferedFrame.streamFrame _ _ _ _ (Or.inl base)⟩
  rw [zrunAdd,zrunAdd,H,Option.bind_some,neutralStart,Option.bind_some]
  exact J

#print axioms rightStreamBoot
#print axioms literalBufferedEpisode
end BB6.F368.BufferedEpisode
