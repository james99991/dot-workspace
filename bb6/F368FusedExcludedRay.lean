import F368FusedBoundary
import F368SeparatorResidue

set_option maxHeartbeats 1500000
namespace BB6.F368.FusedExcludedRay
open BB6.F368.TwoSweep
open BB6.F368.ThinGate (pairPre)
open BB6.F368.WideGate (pairDigits pairPreAppend)
open BB6.F368.FusedBoundary
open BB6.F368.RightLanguage (blockData rightWordsAppend Lang Good)
open BB6.F368.TailPhase (aw hDigits pairDigitsLast)
open BB6.F368.HomogeneousSeam (exactRight blockLength iter)
open BB6.F368.SeparatorResidue (run101 hK peelDoubles tallStamp)

def rayWord : Nat → List Bool
  | 0 => [true]
  | n+1 => [true,false,true,true,true,false] ++ rayWord n

def rayR (n : Nat) : Side := pre (rayWord n) zeroSide

private theorem zeroPush : push false zeroSide=zeroSide := by
  funext i; cases i <;> rfl

private theorem rightScanWord (n : Nat) :
    pre (rightWords (blockData (aw n)++[false])) (push false zeroSide)=rayR n := by
  induction n with
  | zero =>
    change push true (push false (push false zeroSide))=push true zeroSide
    simp only [zeroPush]
  | succ n ih =>
    have E : blockData (aw (n+1))=[false,true,false]++blockData (aw n) := List.flatMap_append
    rw [E,List.append_assoc,rightWordsAppend,preAppend,ih]
    rfl

theorem rayLanguage (n : Nat) : Lang (rayR (n+1)) := by
  let run := BB6.F368.RightLanguage.run
  have H (j : Nat) : run .s7 (rayWord j)=.s8 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change run .s7 (rayWord j)=.s8
      exact ih
  exact ⟨rayWord (n+1),rfl,Or.inr (H n)⟩

private theorem rayBoot (n : Nat) (L : Side) :
    zrun (6*n+6) (a false L (rayR n)) =
      some (d0 (pairPre (run101 n++[true]) L) zeroSide) := by
  have H := exactRight false false (blockData (aw n)) L zeroSide
  rw [rightScanWord,blockLength,pairDigitsLast,show (blockData (aw n)).reverse.map (! ·)=hDigits (aw n) from rfl,
    hK,zeroPush] at H
  change zrun (2*(3*n+1)+4) _ = _ at H
  rwa [show 2*(3*n+1)+4=6*n+6 by omega] at H

/-- Every positive even cell of the ray halts with any leading 1 on
the old left. Both the unbounded right run and the left tail are
symbolic. The clock stops at the undefined-transition query. -/
theorem rayEvenD1 (m : Nat) (L : Side) :
    ∃ J K, zrun (56*m+9) (a false (push true L) (rayR (2*m))) = some (d1 J K) := by
  rw [show 56*m+9=(6*(2*m)+6+44*m)+3 by omega,zrunAdd,zrunAdd,
    rayBoot,Option.bind_some,pairPreAppend,peelDoubles,Option.bind_some]
  exact ⟨_,_,left011 _ _⟩

private theorem oddLocal (L R : Side) :
    ∃ J K, zrun 30 (d0 (pairPre [true,false,true,true] (pre [true,true] L)) R) =
      some (d1 J K) := by
  exact ⟨_,_,rfl⟩

theorem rayOddD1 (m : Nat) (L : Side) :
    ∃ J K, zrun (56*m+42) (a false (pre [true,true] L) (rayR (2*m+1))) = some (d1 J K) := by
  have E : run101 (2*m+1)++[true]=run101 (2*m)++[true,false,true,true] := by
    change ([true,false,true]++run101 (2*m))++[true] = _
    rw [←BB6.F368.SeparatorResidue.run101Comm (2*m),List.append_assoc]
    rfl
  rw [show 56*m+42=(6*(2*m+1)+6+44*m)+30 by omega,zrunAdd,zrunAdd,
    rayBoot,Option.bind_some,E,pairPreAppend,peelDoubles,Option.bind_some]
  exact oddLocal _ _

/-- The entire positive right ray, not just its selected halting
members, cannot have head zero at a blank-rooted fused boundary. -/
theorem rayNotBoundary (n : Nat) (L : Side) :
    ¬ BoundaryReach (a false L (rayR (n+1))) := by
  intro h
  rcases (boundaryTags h).2 with e|⟨b,_,_⟩
  · cases e
  · cases b

#print axioms rayLanguage
#print axioms rayEvenD1
#print axioms rayOddD1
#print axioms rayNotBoundary
end BB6.F368.FusedExcludedRay
