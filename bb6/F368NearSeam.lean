import F368FirstExit
import F368ShortestRich
import F368TailPhase

namespace BB6.F368.NearSeam
open BB6.F368.TwoSweep
open BB6.F368.ThinGate
open BB6.F368.FusedBoundary
open BB6.F368.LeftProvenance (AdjAt depositOrigin preIndex)
open BB6.F368.FirstExit
open BB6.F368.TailPhase (alternatingAdd)

def shift (L : Side) (n : Nat) : Side := fun j => L (n+j)

theorem feedAdd (m n : Nat) (s : Scan) (L : Side) :
    feed (m+n) s L=feed n (feed m s L) (shift L m) := by
  induction m generalizing s L with
  | zero =>
    have E : shift L 0=L := by funext i; exact congrArg L (Nat.zero_add i)
    rw [E,Nat.zero_add]
    rfl
  | succ m ih =>
    rw [Nat.succ_add]
    change feed (m+n) (readBit s (L 0)) (pop L) =
      feed n (feed m (readBit s (L 0)) (pop L)) (shift L (m+1))
    rw [ih]
    have E : shift (pop L) m = shift L (m+1) := by
      funext j
      change L (m+j+1)=L (m+1+j)
      rw [show m+j+1=m+1+j by omega]
    rw [E]

theorem cutNot10 (s : Scan) (L : Side) (n : Nat)
    (after : feed (n+2) s L=.exit) (before : feed (n+1) s L≠.exit)
    (a : L n=true) (b : L (n+1)=false) : False := by
  rw [feedAdd] at after before
  change readBit (readBit (feed n s L) (L (n+0))) (L (n+1))=.exit at after
  change readBit (feed n s L) (L (n+0))≠.exit at before
  rw [Nat.add_zero,a,b] at after
  rw [Nat.add_zero,a] at before
  exact before (noExit10 _ after)

theorem cutNot0101 (s : Scan) (L : Side) (n : Nat)
    (after : feed (n+4) s L=.exit) (before : feed (n+3) s L≠.exit)
    (a : L n=false) (b : L (n+1)=true) (c : L (n+2)=false) (d : L (n+3)=true) : False := by
  rw [feedAdd] at after before
  change readBit (readBit (readBit (readBit (feed n s L) (L (n+0))) (L (n+1))) (L (n+2))) (L (n+3))=.exit at after
  change readBit (readBit (readBit (feed n s L) (L (n+0))) (L (n+1))) (L (n+2))≠.exit at before
  rw [Nat.add_zero,a,b,c,d] at after
  rw [Nat.add_zero,a,b,c] at before
  exact before (noExit0101 _ after)

private theorem altBit (m : Nat) (L : Side) (i : Nat) (h : i<2*m) :
    alternating m L i = decide (i%2=1) := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        change alternating m L i=decide ((i+1+1)%2=1)
        rw [ih i (by omega)]
        have E : (i+1+1)%2=i%2 := by omega
        rw [E]

/-- A scanner cannot first exit strictly inside an alternating run
after its first two cells. Both parities are covered by tiny DFA
lemmas, regardless of earlier packets or virtual restarts. -/
theorem cannotFirstExitInsideAlt (s : Scan) (Pfx : List Bool) (L : Side)
    (m n : Nat) (lo : Pfx.length+3≤n) (hi : n≤Pfx.length+2*m)
    (done : feed n s (pre Pfx (alternating m L))=.exit)
    (live : feed (n-1) s (pre Pfx (alternating m L))≠.exit) : False := by
  have bit (i : Nat) (hl : Pfx.length≤i) (hh : i<Pfx.length+2*m) :
      pre Pfx (alternating m L) i=decide ((i-Pfx.length)%2=1) := by
    conv in (pre Pfx (alternating m L) i) => rw [show i=Pfx.length+(i-Pfx.length) by omega,preIndex]
    exact altBit m L (i-Pfx.length) (by omega)
  by_cases odd : (n-Pfx.length)%2=1
  · have E : n-2+2=n := by omega
    have F : n-2+1=n-1 := by omega
    exact cutNot10 s _ (n-2) (by rw [E]; exact done) (by rw [F]; exact live)
      (by rw [bit _ (by omega) (by omega)]; exact decide_eq_true (by omega))
      (by rw [bit _ (by omega) (by omega)]; exact decide_eq_false (by omega))
  · have E : n-4+4=n := by omega
    have F : n-4+3=n-1 := by omega
    exact cutNot0101 s _ (n-4) (by rw [E]; exact done) (by rw [F]; exact live)
      (by rw [bit _ (by omega) (by omega)]; exact decide_eq_false (by omega))
      (by rw [bit _ (by omega) (by omega)]; exact decide_eq_true (by omega))
      (by rw [bit _ (by omega) (by omega)]; exact decide_eq_false (by omega))
      (by rw [bit _ (by omega) (by omega)]; exact decide_eq_true (by omega))

private theorem bootCutAtLeast5 {L T : Side} {w : List Bool}
    (boot : L=pre [false,true,false] T) (sz : 2≤w.length)
    (done : feed w.length (.start .qp) L=.exit) :
    5≤w.length := by
  by_cases C : 5≤w.length
  · exact C
  have E : w.length=2 ∨ w.length=3 ∨ w.length=4 := by omega
  rw [boot] at done
  rcases E with h|h|h
  · rw [h] at done
    cases done
  · rw [h] at done
    cases done
  · rw [h] at done
    rw [show 4=([false,true,false] : List Bool).length+1 from rfl,feedPrefix] at done
    cases t : T 0 <;> simp [feed,t,readBit] at done

private theorem depLen (x : Bool) (vs : List Bool) :
    (deposition x vs).length=2*vs.length := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih => simp [deposition,ih]; omega

private theorem last3 {vs : List Bool} {R D L : Side}
    (r1 : R 1=false) (r3 : R 3=false)
    (right : R=pre (rightWords vs) (push false D)) (big : 3≤vs.length) :
    ∃ pfx : List Bool, pfx.length+6=(deposition false vs).length ∧
      pre (deposition false vs) L=pre pfx (alternating 3 L) := by
  cases vs with
  | nil => simp at big
  | cons a vs =>
    have A : a=false := (congrFun right 1).symm.trans r1
    subst a
    cases vs with
    | nil => simp at big
    | cons b vs =>
      have B : b=false := (congrFun right 3).symm.trans r3
      subst b
      cases vs with
      | nil => simp at big
      | cons c vs =>
        refine ⟨deposition c vs,by simp [deposition],?_⟩
        simp only [deposition,preAppend]
        rfl

open BB6.F368.RightLanguage (Lang Good run S Even gapBlock sinkNo pairEven)

private theorem badFiveAtPair (q : S) (h : Even q) (L : Side) (w : List Bool)
    (e : pre [true,true,true,true,true] L=pre w zeroSide) :
    ¬ Good (run q w) := by
  cases w with
  | nil => have H := congrFun e 0; cases H
  | cons b w =>
    have B : b=true := (congrFun e 0).symm
    subst b
    cases w with
    | nil => have H := congrFun e 1; cases H
    | cons b w =>
      have B : b=true := (congrFun e 1).symm
      subst b
      cases w with
      | nil => have H := congrFun e 2; cases H
      | cons b w =>
        have B : b=true := (congrFun e 2).symm
        subst b
        cases w with
        | nil => have H := congrFun e 3; cases H
        | cons b w =>
          have B : b=true := (congrFun e 3).symm
          subst b
          cases w with
          | nil => have H := congrFun e 4; cases H
          | cons b w =>
            have B : b=true := (congrFun e 4).symm
            subst b
            have Z : run q [true,true,true,true,true]=.s1 := gapBlock q h false
            change ¬ Good (run q ([true,true,true,true,true]++w))
            change ¬ Good (List.foldl BB6.F368.RightLanguage.step q ([true,true,true,true,true]++w))
            rw [List.foldl_append,show List.foldl BB6.F368.RightLanguage.step q [true,true,true,true,true]=.s1 from Z]
            exact sinkNo w

private theorem badFiveAfter (u : List Bool) (q : S) (h : Even q) (L : Side) (w : List Bool)
    (e : pre (rightWords u) (pre [true,true,true,true,true] L)=pre w zeroSide) :
    ¬ Good (run q w) := by
  induction u generalizing q w with
  | nil => exact badFiveAtPair q h L w e
  | cons v u ih =>
    cases w with
    | nil => have H := congrFun e 0; cases H
    | cons b w =>
      have B : b=true := (congrFun e 0).symm
      subst b
      cases w with
      | nil =>
        have E : pre (rightWords u) (pre [true,true,true,true,true] L)=zeroSide :=
          congrArg tail2 e
        have F := congrFun E ((rightWords u).length+0)
        rw [preIndex] at F
        cases F
      | cons b w =>
        have B : b=v := (congrFun e 1).symm
        subst b
        exact ih (run q [true,v]) (pairEven q h v) w (congrArg tail2 e)

theorem noExit010001 (s : Scan)
    (h : [false,true,false,false,false,true].foldl readBit s=.exit) :
    [false,true,false,false,false].foldl readBit s=.exit := by
  cases s <;> (try (rename_i m; cases m)) <;> simp_all [readBit,Mode.addQ]

private theorem rawSeamThreeImpossible {vs : List Bool} {R D L LL : Side} {n : Nat}
    (r1 : R 1=false) (r3 : R 3=false) (hr : Lang R)
    (right : R=pre (rightWords vs) (push false D))
    (bank : LL=pre (deposition false vs) L) (size : 5≤n)
    (offset : n+4=(deposition false vs).length)
    (done : feed n (.start .qp) LL=.exit) (live : feed (n-1) (.start .qp) LL≠.exit) :
    False := by
  have large : 5≤vs.length := by rw [depLen] at offset; omega
  match vs with
  | a::b::c::d::e::vs =>
    have A : a=false := (congrFun right 1).symm.trans r1
    have B : b=false := (congrFun right 3).symm.trans r3
    subst a
    subst b
    have packet : deposition false (false::false::c::d::e::vs) =
        deposition e vs ++ [false,!d,false,!c,false,true,false,true,false,true] := by
      simp only [deposition,List.append_assoc]
      rfl
    have E : LL=pre (deposition e vs) (pre [false,!d,false,!c,false,true,false,true,false,true] L) := by
      rw [bank,packet,preAppend]
    have K : n=(deposition e vs).length+6 := by rw [packet] at offset; simp at offset; omega
    let s := (deposition e vs).foldl readBit (.start .qp)
    rw [E,K,feedPrefix] at done
    rw [E,K,show (deposition e vs).length+6-1=(deposition e vs).length+5 by omega,feedPrefix] at live
    change [false,!d,false,!c,false,true].foldl readBit s=.exit at done
    change [false,!d,false,!c,false].foldl readBit s≠.exit at live
    cases c with
    | false =>
      change readBit (readBit (readBit (readBit ([false,!d].foldl readBit s) false) true) false) true=.exit at done
      exact live (noExit0101 _ done)
    | true =>
      cases d with
      | false => exact live (noExit010001 s done)
      | true =>
        obtain ⟨w,W,H⟩ := hr
        have W' : pre (rightWords [false,false])
            (pre [true,true,true,true,true] (push e (pre (rightWords vs) (push false D))))=pre w zeroSide :=
          right.symm.trans W
        exact badFiveAfter [false,false] .s0 (Or.inl rfl) _ w W' H
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp at large

/-- An adjacency has an exact transported old-left origin, or the
sole fresh origin at the bank seam. Fresh pairs at offsets 0,1,2,3
are impossible on the specified first-exit cut. -/
theorem taggedNearOrigin {x : Bool} {vs : List Bool} {R D L LL T U : Side}
    (tag : BB6.F368.FlatLower.Tagged x L R) (pr : Prefix101 R) (hr : Lang R)
    (right : R=pre (rightWords vs) (push false D))
    (bank : LL=pre (deposition x vs) L) (boot : LL=pre [false,true,false] T)
    (cut : FirstCut (.start .qp) LL U) :
    ∃ w pad, 5≤w ∧ pad≤1 ∧
      (∀ j, AdjAt U j → pad≤j ∧
        ((∃ i, j+w=pad+(deposition x vs).length+i ∧ AdjAt L i) ∨
         (4≤j ∧ j+w+1=pad+(deposition x vs).length ∧ x=false ∧ L 0=true))) := by
  obtain ⟨w,W,hw,e,shape,done,live⟩ := cut
  have bound : 5≤w.length := bootCutAtLeast5 boot hw done
  suffices lift : ∀ (pad : Nat), pad≤1 →
      (∀ j, AdjAt U j → pad≤j ∧ AdjAt W (j-pad)) →
      ∃ w pad, 5≤w ∧ pad≤1 ∧
        (∀ j, AdjAt U j → pad≤j ∧
          ((∃ i, j+w=pad+(deposition x vs).length+i ∧ AdjAt L i) ∨
           (4≤j ∧ j+w+1=pad+(deposition x vs).length ∧ x=false ∧ L 0=true))) by
    rcases shape with rfl|rfl
    · exact lift 0 (by decide) (fun j h => ⟨by omega,by simpa using h⟩)
    · apply lift 1 (by decide)
      intro j h
      cases j with
      | zero => exact False.elim (Bool.noConfusion h.1)
      | succ j => exact ⟨by omega,h⟩
  intro pad small move
  refine ⟨w.length,pad,bound,small,?_⟩
  intro j u
  obtain ⟨pj,a,b⟩ := move j u
  let k := j-pad
  have H : AdjAt (pre (deposition x vs) L) (w.length+k) := by
    rw [←bank,e]
    exact ⟨by rwa [preIndex],by
      rw [show w.length+k+1=w.length+(k+1) by omega,preIndex]; exact b⟩
  refine ⟨pj,?_⟩
  rcases depositOrigin x vs L (w.length+k) H with ⟨i,eq,h⟩|⟨eq,rfl,h⟩
  · exact Or.inl ⟨i,by omega,h⟩
  · refine Or.inr ⟨?_,by omega,rfl,h⟩
    by_cases J : 4≤j
    · exact J
    · exfalso
      have r1 : R 1=false := by obtain ⟨D,e⟩ := pr; exact congrFun e 1
      have r3 : R 3=false := by
        rcases tag with ⟨_,_,rfl⟩|sh
        · rfl
        · rcases (exitTag sh).2 with z|⟨bad,_,_⟩
          · exact z
          · cases bad
      have big : 3≤vs.length := by rw [depLen] at eq; omega
      by_cases shallow : 3≤k
      · exact rawSeamThreeImpossible r1 r3 hr right bank bound (by omega) done live
      · obtain ⟨p,len,out⟩ := last3 (L:=L) r1 r3 right big
        have finished : LL=pre p (alternating 3 L) := bank.trans out
        rw [finished] at done live
        exact cannotFirstExitInsideAlt _ p L 3 w.length (by omega) (by omega) done live

open BB6.F368.ShortestRich (LongTag Qualified qualifiedCutNext)
open BB6.F368.RightLanguage (Lang)

/-- Exact old-left transport, including the optional leading zero.
The deposit seam is the only possible birth. -/
def Attribution (x : Bool) (L U : Side) : Prop :=
  ∃ bank w pad : Nat, 5≤w ∧ pad≤1 ∧
    ∀ j, AdjAt U j → pad≤j ∧
      ((∃ i, j+w=pad+bank+i ∧ AdjAt L i) ∨
       (4≤j ∧ j+w+1=pad+bank ∧ x=false ∧ L 0=true))

theorem qualifiedOriginNext (x : Bool) (L R : Side) (tag : LongTag x L R)
    (fl : FiniteSide L) (fr : FiniteSide R) (pr : Prefix101 R) (hr : Lang R) :
    (∃ n J K, 0<n ∧ zrun n (a x L R)=some (d1 J K)) ∨
    (∃ n c, 0<n ∧ zrun n (a x L R)=some c ∧ Qualified c ∧ Attribution x L c.l) := by
  rcases qualifiedCutNext x L R tag fl fr pr hr with s|⟨n,c,p,e,h,vs,D,T,rr,boot,cut⟩
  · exact Or.inl s.1
  · obtain ⟨w,pad,hw,hp,origin⟩ := taggedNearOrigin tag.1 pr hr rr rfl boot cut
    exact Or.inr ⟨n,c,p,e,h,(deposition x vs).length,w,pad,hw,hp,origin⟩

/-- Surfacing an adjacency inside the first four slots from a
previously clean four-slot window strictly crosses into old left.
This connects a dangerous arrival to a positive old-left debit. -/
theorem surfacedNeedsOldDebit {x : Bool} {L U : Side} (h : Attribution x L U)
    (clean : ∀ i, i<4 → ¬ AdjAt L i) {j : Nat} (near : j<4) (a : AdjAt U j) :
    ∃ bank w pad i : Nat, bank<w ∧ 4≤i ∧ AdjAt L i ∧ j+w=pad+bank+i := by
  obtain ⟨bank,w,pad,hw,hp,orig⟩ := h
  rcases (orig j a).2 with ⟨i,e,A⟩|⟨far,_⟩
  · have old : 4≤i := by
      by_cases q : i<4
      · exact False.elim (clean i q A)
      · omega
    exact ⟨bank,w,pad,i,by omega,old,A,e⟩
  · omega

/-- The four-slot birth bound is tight on a prepared tagged input.
Its old left has one occupied cell, so no old adjacency can explain
the new 11 at index four. -/
theorem fourIsSharp :
    ∃ c, zrun 29 (a false (push true zeroSide)
       (pre [true,false,true,false,true,true,true,false,true,false,true,false,true] zeroSide))=some c ∧
       AdjAt c.l 4 := by
  exact ⟨_,rfl,rfl,rfl⟩

/-- An inherited 11 can become near the head and then halt on a
prepared input. No claim is made about blank ancestry. -/
theorem inheritedPrepared68 (L : Side) :
    ∃ J K, zrun 68
      (a false (pre [false,true,false,true,true,true,true] L)
        (pre [true,false,true,false,true,true,false,true] zeroSide))=some (d1 J K) := by
  exact ⟨_,_,rfl⟩

#print axioms fourIsSharp
#print axioms inheritedPrepared68
#print axioms qualifiedOriginNext
#print axioms surfacedNeedsOldDebit
#print axioms taggedNearOrigin
#print axioms cannotFirstExitInsideAlt
end BB6.F368.NearSeam
