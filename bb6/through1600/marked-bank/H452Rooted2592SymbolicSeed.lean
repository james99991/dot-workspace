import H452Rooted2592BandsAndHead
import H452SymbolicExposureEven
import H452SymbolicFrameProof

namespace BB6.H452.Symbolic
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def rootedWidth := seedWidth h452Scale2592Protected h452Scale2592ExposedFloor
  h452Scale2592Front h452Scale2592RetiredFloor (4^1145)

def rootedEnv (r : DTwoArithmetic) :=
  seedEnv h452Scale2592ExposedFloor h452Scale2592RetiredFloor
    (fun i => r.tailWidths.reverse[i]?.getD 0)

def seed : SymConfig :=
  donorFrame (4^1296) (1179136*4^1290+4824759) (storedDepths 1293 rootedWidth seedNames)

private def positiveAt (i : Nat) : Bool := decide (1≤rootedWidth i)
private def taggedIndices : List Nat := (List.range 15).map (785+·)++[1147]
private theorem taggedPositive : taggedIndices.all positiveAt=true := by decide +kernel

private theorem seedWidthPositiveOnTag (i : Nat) (H : seedNames i≠[]) : 1≤rootedWidth i := by
  apply of_decide_eq_true
  apply List.all_eq_true.mp taggedPositive i
  by_cases I : 785≤i ∧ i<800
  · have K : 785+(i-785)=i := by omega
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i-785,List.mem_range.mpr (by omega),K⟩))
  · by_cases J : i=1147
    · exact List.mem_append.mpr (Or.inr (by simp [J]))
    · exfalso
      exact H (by simp [seedNames,I,J])

/-- All sixteen widths at the start of the repair have arbitrary
nonnegative even slack over the displayed seed, on an authentic
blank-root witness. Every other width is specified exactly. -/
theorem blankH452HasSymbolicSeed : ∃ n e, 10^784≤n ∧ MacroAt n (interp e seed) := by
  obtain ⟨p,r,_,_,Len,Run,At,N,_,_,Time,Expo,Front,Back,Ret⟩ :=
    blankH452MarkedThrough2592BandsAndHead
  have L := (h452WeakOrdinaryClosedClock 146 p r (by omega) Run).1
  have LR : r.tailWidths.length=1293 := by omega
  have Pq : p.q=4^1145 := by unfold DTwoArithmetic.q; rw [Len]
  have Hr := h452WeakFinalHeadReadout 145 p r (by omega) Run
  rw [Pq,←Nat.pow_add] at Hr
  let e := rootedEnv r
  have Values (i : Nat) (I : i<1293) :
      r.tailWidths.reverse[i]?.getD 0=rootedWidth i+bonus e (seedNames i) := by
    let read := fun j : Nat => r.tailWidths.reverse[j]?.getD 0
    have EX (j : Nat) (J : j<15) : read (785+j)=exposedEvenFloor h452Scale2592ExposedFloor j+
        2*((read (785+j)-exposedEvenFloor h452Scale2592ExposedFloor j)/2) :=
      exposedSeedWidth p r h452Scale2592ExposedFloor Run j (by omega) (Expo j J)
    have MI (j : Nat) (U : 1148≤j) (V : j≤1292) : read j=mintedWidth (4^1145) j := by
      have K := mintedWidth_eq p r Len Run j U V
      rw [Pq] at K
      exact K
    exact bandsMeet _ _ _ _ _ _ EX MI Front Back Ret i I
  have T := matchDonor r e 1293 rootedWidth seedNames LR Values (fun i _ => seedWidthPositiveOnTag i)
  rw [N,Hr] at T
  have Link : interp e seed=r.config := T
  exact ⟨r.time,e,Time,Link.symm ▸ At⟩

#print axioms blankH452HasSymbolicSeed
end BB6.H452.Symbolic
