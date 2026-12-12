import F368PhysicalPath

namespace BB6.F368.CanonicalPath
open BB6.F368.TwoSweep
open BB6.F368.ReverseSweep
open BB6.F368.BufferedStep
open BB6.F368.BufferedWire
open BB6.F368.SymbolicOuter
open BB6.F368.SymbolicPath
open BB6.F368.PhysicalPath (rightInput rightInputSide normalizedDatum splitSnoc encodedRightInput)
open BB6.F368.RightLanguage (Lang)

inductive Root where | explicit | delimiter0 | data0
  deriving DecidableEq

def Root.state : Root → Outer
  | .explicit => .far
  | .delimiter0 => .datum 0 false .start
  | .data0 => .starter 1 false .start

def Root.padding : Root → List Bool
  | .data0 => [false]
  | _ => [false,false]

def chooseRoot (v : Bool) (ts : List Bool) : Root :=
  match ts with
  | [] => if v then .delimiter0 else .data0
  | _::_ => .explicit

def inputRight (vs : List Bool) (v : Bool) (ts : List Bool) : List Bool :=
  match ts with
  | [] => rightWords vs++(if v then [true,true] else [true])
  | t::ts => rightInput vs v (t::ts)

def outputRight (v : Bool) (ts wr : List Bool) : List Bool :=
  match ts with
  | [] => wr.reverse++(chooseRoot v []).padding
  | t::ts => (wr.reverse++false::(t::ts))++(chooseRoot v (t::ts)).padding

def sees (u v : List Nat) : Prop :=
  ∃ (i : Root) (s : Outer) (w fin : List Nat), Path i.state u w s ∧ finish s=some fin ∧
    v=bits i.padding++w++fin

private theorem rightWordsAppend (as bs : List Bool) :
    rightWords (as++bs)=rightWords as++rightWords bs := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append,rightWords,ih]

private theorem pushZero : push false zeroSide=zeroSide := by
  funext n
  cases n <;> rfl

theorem inputSide (vs : List Bool) (v : Bool) (ts : List Bool) :
    pre (inputRight vs v ts) zeroSide=pre (rightInput vs v ts) zeroSide := by
  cases ts with
  | nil =>
    rw [rightInputSide,rightWordsAppend,inputRight,preAppend,preAppend]
    cases v with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      change pre (rightWords vs) (push true zeroSide)=
        pre (rightWords vs) (push true (push false (push false zeroSide)))
      simp only [pushZero]
    | true =>
      simp only [ite_true]
      change pre (rightWords vs) (push true (push true zeroSide))=
        pre (rightWords vs) (push true (push true (push false zeroSide)))
      simp only [pushZero]
  | cons t ts => rfl

private theorem padZero (v : Bool) (ts : List Bool) :
    pre (chooseRoot v ts).padding zeroSide=zeroSide := by
  cases ts <;> cases v <;> (change push false _=zeroSide) <;>
    first | exact pushZero | change push false (push false zeroSide)=_; rw [pushZero,pushZero]

theorem outputSide (v : Bool) (ts wr : List Bool) :
    pre (outputRight v ts wr) zeroSide = pre wr.reverse (push false (pre ts zeroSide)) := by
  cases ts with
  | nil =>
    rw [outputRight,preAppend,padZero]
    change _ = pre wr.reverse (push false zeroSide)
    rw [pushZero]
  | cons t ts =>
    rw [outputRight,preAppend,padZero,preAppend]
    rfl

theorem outputWords (v h : Bool) (t : Bool) (ts wr ell : List Bool) :
    encode h ell (outputRight v (t::ts) wr)=bits (chooseRoot v (t::ts)).padding ++ bits (t::ts).reverse ++
      [0] ++ (bits wr ++ [2,bit h] ++ bits ell) := by
  unfold outputRight encode
  simp [chooseRoot,Root.padding,bits,bit,List.reverse_append,List.append_assoc]

theorem outputAtEmpty (v h : Bool) (wr ell : List Bool) :
    encode h ell (outputRight v [] wr)=bits (chooseRoot v []).padding ++
      (bits wr ++ [2,bit h] ++ bits ell) := by
  have P : (chooseRoot v []).padding.reverse=(chooseRoot v []).padding := by
    cases v <;> rfl
  unfold encode outputRight
  rw [List.reverse_append,P,List.reverse_reverse]
  simp [bits,List.append_assoc]

theorem pathsFromBank (v x h : Bool) (vs ts ell wr lo : List Bool)
    (data : vs≠[]) (last : lastSeen v vs.reverse=false)
    (word : run .start ((virtuals vs.reverse++virtual x)++ell++List.replicate 12 false)=
      (.copy,bits wr++[2,bit h]++bits lo)) :
    sees (encode x ell (inputRight vs v ts)) (encode h lo (outputRight v ts wr)) := by
  cases ts with
  | nil =>
    obtain ⟨s,w,fin,D,F,V⟩ := wholeBody v x vs.reverse ell (by simpa using data) last (congrArg Prod.fst word)
    rw [word] at V
    have I : encode x ell (inputRight vs v []) =
        (if v then [1,1] else [1])++bits (grouped vs.reverse)++[2,bit x]++bits ell := by
      cases v <;> simp [encode,inputRight,grouped,reversePairs,reverseEncoding,bits,bit,List.append_assoc]
    cases v
    · refine ⟨.data0,s,w,fin,?_,F,?_⟩
      · rw [I]; simpa only [Root.state,ite_false,Bool.false_eq_true,List.append_assoc,List.nil_append]
          using shortImplicit.append D
      · rw [outputAtEmpty]
        change _ = bits Root.data0.padding ++ (w++fin)
        rw [V]; rfl
    · refine ⟨.delimiter0,s,w,fin,?_,F,?_⟩
      · rw [I]; simpa only [Root.state,ite_true,List.append_assoc,List.nil_append]
          using longImplicit.append D
      · rw [outputAtEmpty]
        change _ = bits Root.delimiter0.padding ++ (w++fin)
        rw [V]; rfl
  | cons t ts =>
    obtain ⟨s,w,fin,D,F,V⟩ := wholePath v x vs.reverse (t::ts) ell (by simpa using data) last (congrArg Prod.fst word)
    rw [word] at V
    refine ⟨.explicit,s,w,fin,?_,F,?_⟩
    · rw [inputRight,encodedRightInput]
      exact D
    · rw [outputWords]
      change _ = bits Root.explicit.padding ++ w ++ fin
      rw [List.append_assoc (bits Root.explicit.padding) w fin,V]
      simp only [chooseRoot,List.append_assoc]

theorem canonicalPhysicalPaths (x v : Bool) (ell vs ts : List Bool)
    (pr : Prefix101 (pre (inputRight vs v ts) zeroSide))
    (hr : Lang (pre (inputRight vs v ts) zeroSide)) :
    (∃ n J K, 0<n ∧ zrun n (a x (pre ell zeroSide) (pre (inputRight vs v ts) zeroSide))=
      some (d1 J K)) ∨
    (∃ (n : Nat) (h : Bool) (lo ro : List Bool), 0<n ∧
      zrun n (a x (pre ell zeroSide) (pre (inputRight vs v ts) zeroSide))=
        some (a h (pre lo zeroSide) (pre ro zeroSide)) ∧
      sees (encode x ell (inputRight vs v ts)) (encode h lo ro) ∧
      Lang (pre ro zeroSide) ∧ Prefix101 (pre ro zeroSide)) := by
  rw [inputSide] at pr hr
  obtain ⟨vb,ds,T,cs,c,A,B,_,Z,E,M,Frame⟩ := wireLiteral x ell (rightInput vs v ts) pr hr
  rw [rightInputSide] at A
  obtain ⟨eq,S⟩ := alignment A
  obtain ⟨dv,vv⟩ := splitSnoc eq
  subst ds
  subst vb
  subst T
  have nz : 0<2*(vs.length+1)+(if v then 2 else 4)+3+c.clock := by omega
  rw [←inputSide] at Z
  cases c with
  | openRun k t p w =>
    have N : (run State.start (ReverseSweep.bank x vs++ell++List.replicate 12 false)).1=.active t p :=
      congrArg Prod.fst M
    rw [N] at E
    rcases E with H|H <;> contradiction
  | stopRun k l wr => exact Or.inl ⟨_,_,_,nz,Z⟩
  | doneRun k h lo wr =>
    have W : run .start (ReverseSweep.bank x vs++ell++List.replicate 12 false)=
        (.copy,bits wr++[2,bit h]++bits lo) := M
    have e : ReverseSweep.bank x vs = virtuals vs.reverse++virtual x := rfl
    rw [e] at W
    obtain ⟨nonempty,last⟩ := normalizedDatum _ _ _ pr
    refine Or.inr ⟨_,h,lo,outputRight v ts wr,nz,?_,pathsFromBank _ _ _ _ _ _ _ _ nonempty last W,?_⟩
    · rw [outputSide]
      exact Z
    · rw [outputSide]
      exact Frame

#print axioms canonicalPhysicalPaths
end BB6.F368.CanonicalPath
