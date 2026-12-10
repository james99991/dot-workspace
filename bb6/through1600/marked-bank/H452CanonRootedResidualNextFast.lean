import H452CanonRootedResidual
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem rootedExitDeepLength (e : Nat → Nat) :
    (rootedExitDeep e).length=1286 := by
  let V := (h452Normalize33Result (RX e) (WX e)).R
  have E : V.length=1292 :=
    (h452CanonicalResultRightLength (RX e) (WX e)).trans
      (show (RX e).R.length + (WX e).length = 1292 by rw [RXL e, WXL e])
  exact (List.length_drop (i:=6) (l:=V)).trans (congrArg (fun k : Nat => k-6) E)

theorem rootedExitDeepNonempty (e : Nat → Nat) :
    clockSweep 3604480 (rootedExitDeep e)≠[] := by
  intro E
  have C := congrArg List.length E
  have L := (clockSweep_length 3604480 (rootedExitDeep e)).trans (rootedExitDeepLength e)
  have Z : 1286=0 := L.symm.trans C
  contradiction

end BB6.H452.Symbolic.CanonJoin
