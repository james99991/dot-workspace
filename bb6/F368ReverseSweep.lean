import F368RightLanguage

/- Physical right-sweep alignment and the virtual tape seen
by the fused scanner. This is the right-sweep half of the bridge
to a packed word transducer, not a proof of DSL compilation. -/
namespace BB6.F368.ReverseSweep
open BB6.F368.TwoSweep

def pair (b : Bool) : List Bool := [false,!b]
def bank (x : Bool) (vs : List Bool) : List Bool :=
  vs.reverse.flatMap pair ++ pair x

theorem depositionSnoc (x v : Bool) (vs : List Bool) :
    deposition x (vs++[v])=bank x vs := by
  induction vs generalizing x with
  | nil => rfl
  | cons w ws ih =>
    change deposition w (ws++[v]) ++ pair x=bank x (w::ws)
    rw [ih w]
    simp only [bank,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_assoc]

theorem alignment {vs ws : List Bool} {T U : Side}
    (h : pre (rightWords vs) (push false T)=pre (rightWords ws) (push false U)) :
    vs=ws ∧ T=U := by
  induction vs generalizing ws with
  | nil =>
    cases ws with
    | nil =>
      exact ⟨rfl,funext fun j => congrFun h (j+1)⟩
    | cons w ws =>
      have q := congrFun h 0
      cases q
  | cons v vs ih =>
    cases ws with
    | nil =>
      have q := congrFun h 0
      cases q
    | cons w ws =>
      have e : v=w := congrFun h 1
      subst w
      have g := ih (congrArg tail2 h)
      exact ⟨congrArg (List.cons v) g.1,g.2⟩

theorem startsAtPair {x L R n LL RR} (h : RightSweep x L R n LL RR)
    (pr : Prefix101 R) :
    ∃ v vs T, R=pre (rightWords (vs++[v])) (push false T) ∧ RR=push false T ∧
      LL=pre (bank x vs) L := by
  obtain ⟨ds,T,A,B,C⟩ := rightSweepBankSpec h
  cases hR : ds.reverse with
  | nil =>
    have E := congrArg List.reverse hR
    simp at E
    rw [E] at A
    obtain ⟨U,hU⟩ := pr
    have q := congrFun (A.symm.trans hU) 0
    cases q
  | cons v vs =>
    have E := congrArg List.reverse hR
    simp at E
    exact ⟨v,vs.reverse,T,by simpa only [←E] using A,C,
      by rw [B,E,depositionSnoc]⟩

def reversePairs (vs : List Bool) : List Bool := vs.flatMap fun b => [b,true]

theorem reverseEncoding (vs : List Bool) :
    (rightWords vs).reverse=reversePairs vs.reverse := by
  induction vs with
  | nil => rfl
  | cons b vs ih =>
    simp [rightWords,reversePairs,List.flatMap_append,List.flatMap_cons,ih,reversePairs,
      List.append_assoc]

/-- On a right-side list consisting of scanned pairs, the first
aligned zero and arbitrary farther data, the reverse stream copies
the far tail and the delimiter and then sees the discarded datum
first. Every subsequent datum feeds exactly one virtual pair. -/
theorem reversedRightInput (v : Bool) (vs ts : List Bool) :
    (rightWords (vs++[v])++false::ts).reverse=
      ts.reverse ++ [false,v,true] ++ reversePairs vs.reverse := by
  rw [List.reverse_append,reverseEncoding,List.reverse_append]
  simp [reversePairs,List.flatMap_cons,List.append_assoc]

/-- The same bank computed by that reverse stream is the literal
D0 entrance, with the original aligned delimiter still in place. -/
theorem literalRightBank (x v : Bool) (vs : List Bool) (L T : Side) :
    zrun (2*(vs.length+1)+(if v then 2 else 4))
      (a x L (pre (rightWords (vs++[v])) (push false T)))=
    some (d0 (pre (bank x vs) L) (push false T)) := by
  induction vs generalizing x L with
  | nil => cases x <;> cases v <;> rfl
  | cons b vs ih =>
    rw [show 2*((b::vs).length+1)+(if v then 2 else 4)=
      2+(2*(vs.length+1)+(if v then 2 else 4)) by simp; omega]
    rw [zrunAdd]
    rw [show (a x L (pre (rightWords ((b::vs)++[v])) (push false T)))=
      a x L (pre [true,b] (pre (rightWords (vs++[v])) (push false T))) by rfl]
    rw [rightPair,Option.bind_some,ih b (pre [false,!x] L)]
    have B : pre (bank b vs) (pre (pair x) L)=pre (bank x (b::vs)) L := by
      rw [←preAppend]
      simp [bank,List.flatMap_append,List.flatMap_cons,List.append_assoc]
    exact congrArg (fun J => some (d0 J (push false T))) B

#print axioms depositionSnoc
#print axioms alignment
#print axioms startsAtPair
#print axioms reversedRightInput
#print axioms literalRightBank
end BB6.F368.ReverseSweep
