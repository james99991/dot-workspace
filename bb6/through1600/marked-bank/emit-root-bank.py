"""Combine the rooted scale-2298 input with the exact penultimate bank output proof."""
from pathlib import Path
import subprocess,sys
src=Path(sys.argv[1])
proposal=Path(sys.argv[2])
text=subprocess.check_output([sys.executable,str(src/'emit-marked-start.py'),str(proposal/'ordinary2.jsonl')],text=True)
text=text.split('/-- The guarded marked repair now has an authentic blank-tape input.')[0]
assert 'private theorem h452Marked2298Mark' in text
print('import H452MarkedBankOrdinaryLimit\n'+text)
print('''/-- Actual blank-root fourth repair, with a precise first inherited
word. The other foreground widths and exact end time are not asserted. -/
theorem blankH452Marked2300ExactPenult :
    ∃ (m h : Nat) (T : List (TokL × Nat)), h452Late2298O2P2Target.time<m ∧
      MacroAt m ⟨.mEL,(.O,2)::(.W,2*h)::T,
        [(.W,1),(.O,1),(.W,4^1150-1),(.O,1),(.W,9)]⟩ ∧
      (h452StoredPhysicalWidths ((.O,2)::(.W,2*h)::T))[1]?=some (h452MarkedPenultWidth 784) := by
  have H := blankH452Through2298FromE2
  rw [h452Marked2298TapeEq] at H
  obtain ⟨m,h,T,Past,Reached,F,_⟩ :=
    bH452MarkedD2CompleteBankReturn qJ qX qY qZ qS1 qS2 qS3 qS4 qS5 qS6 qH qG qB qU qL qR
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h452Marked2298Mark (by decide +kernel) deep2298Guard bottom2298Guard older2298Guard
      (by decide +kernel) H
  exact ⟨m,h,T,Past,by simpa only [qJ,show (784:Nat)+366=1150 by decide] using Reached,F⟩

/-- The actual donor instantiates the ordinary checker, but its
first inherited width forbids 147 successfully checked ordinary returns.
This is not a claim that all 146 preceding guards pass. -/
theorem blankH452Marked2300ExactOrdinaryCap :
    ∃ p : DTwoArithmetic, h452Late2298O2P2Target.time<p.time ∧
      MacroAt p.time p.config ∧ p.tailWidths.length=1147 ∧
      p.tailWidths[0]?=some (h452MarkedPenultWidth 784) ∧
      dTwoCheckedOrdinaryRunWeak 147 p=none := by
  have H := blankH452Through2298FromE2
  rw [h452Marked2298TapeEq] at H
  obtain ⟨m,h,T,Past,Reached,F,e,u,v,w,V,W,Y,_,_,_,_,_,WL,RL,_,Readout,_,_,_⟩ :=
    bH452MarkedD2CompleteBankReturn qJ qX qY qZ qS1 qS2 qS3 qS4 qS5 qS6 qH qG qB qU qL qR
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h452Marked2298Mark (by decide +kernel) deep2298Guard bottom2298Guard older2298Guard
      (by decide +kernel) H
  obtain ⟨p,Time,AtP,Len,Read,Cap⟩ :=
    h452MarkedReadoutOrdinaryLimit qJ m h T Y W u v w (by decide) WL RL Readout F Reached
  exact ⟨p,Time.symm ▸ Past,AtP,Len,Read,Cap⟩

#print axioms blankH452Marked2300ExactPenult
#print axioms blankH452Marked2300ExactOrdinaryCap
end BB6.H452''')
