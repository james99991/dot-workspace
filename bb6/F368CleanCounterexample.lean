import F368CleanSeamShield

/- The clean seam shield is not itself closed. An exact
prepared chain defeats any argument that merely assumes all
clean-source births are repaired. No blank origin is asserted. -/
namespace BB6.F368.CleanCounterexample
open BB6.F368.TwoSweep
open BB6.F368.ThinGate
open BB6.F368.AuthenticAllowed
open BB6.F368.CleanSeamShield
open BB6.F368.ReverseSweep (alignment)
open BB6.F368.LeftProvenance (Has11)

def parentRight : List Bool :=
  [true,false,true,false,true,false,true,true,true,false,true,false,true,false,true]
def bornLeft : List Bool := [true,false,true,false,true,false,true,true]
def bornRight : List Bool := [true,false,true,false,true,true,true,false,true]
def stopRight : List Bool :=
  [true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true]

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def counts : List Bool := [false,false,false,true,false,false,false]
private def allData : List Bool := counts++[false]

private theorem rawRight :
    pre (rightWords allData) (push false zeroSide)=pre parentRight zeroSide := by
  have E : rightWords allData=parentRight++[false] := rfl
  rw [E,preAppend]
  congr 1
  funext i
  cases i <;> (try rename_i k; cases k) <;> rfl

theorem preparedBirth31 (L : Side) :
    zrun 31 (a false (push true L) (pre parentRight zeroSide))=
    some (a false (pre bornLeft L) (pre bornRight zeroSide)) := by
  have W := BB6.F368.ReverseSweep.literalRightBank false false counts (push true L) zeroSide
  change zrun 20 (a false (push true L) (pre (rightWords allData) (push false zeroSide)))=_
    at W
  rw [rawRight] at W
  rw [show (31:Nat)=20+11 by decide,zrunAdd,W,Option.bind_some]
  have zero : push false zeroSide=zeroSide := by
    funext j
    cases j <;> rfl
  rw [zero]
  have E := left010 (pre [true,false,true,false,false,false,true,false,true,false,true,false,true,true] L) zeroSide
  have F := left10 true (pre [false,false,false,true,false,true,false,true,false,true,true] L) (P zeroSide)
  have G := fOnQ false (pre bornLeft L) (P zeroSide)
  rw [show (11:Nat)=3+5+3 by decide,zrunAdd,zrunAdd]
  change ((zrun 3 (d0 (pre [false,true,false] (pre
    [true,false,true,false,false,false,true,false,true,false,true,false,true,true] L)) zeroSide)).bind (zrun 5)).bind (zrun 3)=_
  rw [E,Option.bind_some]
  change (zrun 5 (d0 (pre [true,false,true] (pre
    [false,false,false,true,false,true,false,true,false,true,true] L)) (P zeroSide))).bind (zrun 3)=_
  simp only [ite_true] at F
  rw [F,Option.bind_some]
  exact G

private def rr (x : List Bool) : Side := pre x zeroSide
private def aa : List Bool := [false,true]
private def afterBoot : List Bool := [false,false,true,false,true,false,true,true,false,true,false,true,false,true,true]
private def afterThin1 : List Bool := [false,false,true,false,true,true,false,true,false,true,false,true,true]
private def afterThin2 : List Bool := [false,false,true,true,false,true,false,true,false,true,true]
private def afterThin3 : List Bool := [false,true,false,true,false,true,false,true,true]

private theorem thin12 (L R : Side) :
    zrun 12 (d0 (pre [false,false,true] L) (P R))=
    some (d0 (push false L) (P (pre aa R))) := by
  change zrun (3+9) _=_
  rw [zrunAdd,fOnP,Option.bind_some,enter]
  rfl

private theorem afterBirth64 (L : Side) :
    zrun 64 (a false (pre bornLeft L) (pre bornRight zeroSide))=
    some (d1 L (pre stopRight zeroSide)) := by
  let ds := [false,false,true,false]
  have W := BB6.F368.ReverseSweep.literalRightBank false false ds (pre bornLeft L) zeroSide
  have R : pre (rightWords (ds++[false])) (push false zeroSide)=pre bornRight zeroSide := by
    have H : rightWords (ds++[false])=bornRight++[false] := rfl
    rw [H,preAppend]
    congr 1
    funext i
    cases i <;> (try rename_i k; cases k) <;> rfl
  rw [R] at W
  have Y : zrun 14 (a false (pre bornLeft L) (pre bornRight zeroSide))=
      some (d0 (pre [false,true,false] (pre afterBoot L)) zeroSide) := by
    have Z : push false zeroSide=zeroSide := by
      funext i
      cases i <;> rfl
    rw [Z] at W
    exact W
  have S1 : zrun 12 (d0 (pre afterBoot L) (P zeroSide))=
      some (d0 (pre afterThin1 L) (P (rr aa))) :=
    thin12 (pre [false,true,false,true,true,false,true,false,true,false,true,true] L) zeroSide
  have S2 : zrun 12 (d0 (pre afterThin1 L) (P (rr aa)))=
      some (d0 (pre afterThin2 L) (P (pre aa (rr aa)))) :=
    thin12 (pre [false,true,true,false,true,false,true,false,true,true] L) (rr aa)
  have S3 : zrun 12 (d0 (pre afterThin2 L) (P (pre aa (rr aa))))=
      some (d0 (pre afterThin3 L) (P (pre aa (pre aa (rr aa))))) :=
    thin12 (pre [true,false,true,false,true,false,true,true] L) (pre aa (rr aa))
  have S4 := left010 (pre [true,false,true,false,true,true] L) (P (pre aa (pre aa (rr aa))))
  have S5 := left10 true (pre [false,true,true] L) (P (P (pre aa (pre aa (rr aa)))))
  have S6 := left011 L (Q (P (P (pre aa (pre aa (rr aa))))))
  simp only [P] at S1 S2 S3
  simp only [ite_true] at S5
  rw [show (64:Nat)=14+3+12+12+12+3+5+3 by decide]
  rw [zrunAdd,zrunAdd,zrunAdd,zrunAdd,zrunAdd,zrunAdd,zrunAdd,Y,Option.bind_some,
    left010,Option.bind_some,S1,Option.bind_some,S2,Option.bind_some,S3,Option.bind_some]
  change ((zrun 3 (d0 (pre [false,true,false] (pre [true,false,true,false,true,true] L))
    (P (pre aa (pre aa (rr aa)))))).bind (zrun 5)).bind (zrun 3)=_
  rw [S4,Option.bind_some]
  change (zrun 5 (d0 (pre [true,false,true] (pre [false,true,true] L))
    (P (P (pre aa (pre aa (rr aa))))))).bind (zrun 3)=_
  rw [S5,Option.bind_some]
  exact S6

theorem preparedStop95 (L : Side) :
    zrun 95 (a false (push true L) (pre parentRight zeroSide))=
    some (d1 L (pre stopRight zeroSide)) := by
  rw [show (95:Nat)=31+64 by decide,zrunAdd,preparedBirth31,Option.bind_some,afterBirth64]

private theorem parentNoSeam (L : Side) :
    ¬ FirstOldSeam (a false (push true L) (pre parentRight zeroSide)) := by
  rintro ⟨_,_,vs,D,R,B⟩
  change pre parentRight zeroSide=_ at R
  have K := (alignment (R.symm.trans rawRight.symm)).1
  subst vs
  contradiction

theorem preparedParentShielded : Shielded (a false (push true zeroSide) (pre parentRight zeroSide)) := by
  refine ⟨⟨false,[true],parentRight,rfl,?_,?_,?_⟩,?_,parentNoSeam _⟩
  · unfold accepted; decide
  · exact ⟨pre [false,true,false,true,true,true,false,true,false,true,false,true] zeroSide,rfl⟩
  · exact ⟨parentRight,rfl,Or.inl rfl⟩
  · rintro ⟨i,X,Y⟩
    cases i <;> contradiction

#print axioms preparedBirth31
#print axioms preparedStop95
#print axioms preparedParentShielded
end BB6.F368.CleanCounterexample
