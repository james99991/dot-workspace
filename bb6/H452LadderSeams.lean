import H452Backward

namespace BB6.H452.LadderSeams
open BB6.H452.Backward

/-- At these B0 seams, D0 has the wrong write and E1 has the wrong
right neighbor. The remaining A0 parent cannot itself have a parent. -/
def bSeam : Pat := ⟨.B,[(0,false),(-1,true),(-2,false),(1,true)]⟩
def eSeam : Pat := ⟨.E,[(1,true)]⟩

theorem bSeamCertificate : certificateOK (ball 1 bSeam) = true := by decide
theorem eSeamCertificate : certificateOK (ball 0 eSeam) = true := by decide

theorem bSeamNotReachable {s : Cfg} (h : Reach s) : ¬ patternHolds bSeam s :=
  certificateSound _ bSeamCertificate h _ (by simp [ball])

theorem eSeamNotReachable {s : Cfg} (h : Reach s) : ¬ patternHolds eSeam s :=
  certificateSound _ eSeamCertificate h _ (by simp [ball])

#print axioms bSeamNotReachable
#print axioms eSeamNotReachable
end BB6.H452.LadderSeams
