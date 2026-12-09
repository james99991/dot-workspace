"""Add readouts tied to the actual rooted exposed bank."""
import subprocess, sys
s=subprocess.check_output([sys.executable,sys.argv[1],sys.argv[2],sys.argv[3],'--with-residual'],text=True)
s=s.replace('import H452MarkedOrdinaryResidual','import H452MarkedOrdinaryResidual\nimport H452ExposedOffsetReadout',1)
s=s.replace('/-- The actual donor after the marked repair', '''def h452Scale2592ExposedFloor (i : Nat) : Nat :=
  h452LateExposedPhysicalFloor qJ rawNew2298 rawOld2298 i - 146*(56*4^(qJ+1+i))

/-- The actual donor after the marked repair''',1)
s=s.replace('theorem blankH452MarkedThrough2592 :','theorem blankH452MarkedThrough2592Exposed :',1)
s=s.replace('10^784≤r.time := by','''10^784≤r.time ∧
      (∀ i, i<15 → h452Scale2592ExposedFloor i ≤ r.tailWidths.reverse[qJ+1+i]?.getD 0) := by''',1)
s=s.replace('LP,PN,WP,Run,B,N,Fail⟩','LP,PN,WP,Run,B,N,Fail,PS⟩',1)
s=s.replace('h452RichDonorOrdinary146 qJ','h452RichDonorOrdinary146WithShape qJ',1)
s=s.replace('exact ⟨p,r,Time.symm ▸ Past,A,L0,Run,B,N0,Fail,Resid,Nat.le_of_mul_le_mul_left G (by decide)⟩','''refine ⟨p,r,Time.symm ▸ Past,A,L0,Run,B,N0,Fail,Resid,Nat.le_of_mul_le_mul_left G (by decide),?_⟩
  intro i I
  exact (h452ExposedFloorAfterOrdinary qJ 146 rawNew2298 rawOld2298 V Tape p r LP PS Expo Lower Run i I).2''',1)
s=s.replace('#print axioms blankH452MarkedThrough2592','#print axioms blankH452MarkedThrough2592Exposed',1)
print(s,end='')
