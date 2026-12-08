/-- A broad donor shape cannot serve as a nonhalting invariant by
itself. The explicit configurations in this certificate start on
a prepared tape, not the actual blank H452 run. -/
private theorem donorRunMacroAppend (k l : Nat) (s : Config) :
    runMacro (k+l) s=(runMacro k s).bind (runMacro l) := by
  induction k generalizing s with
  | zero => simp [runMacro]
  | succ k ih =>
    rw [show k+1+l=k+l+1 by omega]
    cases E : stepMacro s <;> simp only [runMacro,E,Option.bind_none,Option.bind_some,ih]
section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def dTwoShapeStopAt0 : Config := ⟨.mEL,[(.O,2),(.W,24),(.Z,1),(.W,7),(.Z,1),(.W,1),(.Z,1),(.W,1),(.O,1)],[(.W,1),(.O,1),(.W,1023),(.O,1),(.W,9)]⟩

private def dTwoShapeStopAt256 : Config := ⟨.mAR,[(.O,0),(.W,25),(.Z,0),(.W,0),(.Z,0),(.W,1018),(.Z,0),(.W,0),(.Z,0),(.W,25),(.O,0),(.W,6),(.Z,1),(.W,1),(.Z,1),(.W,1),(.O,1)],[]⟩

private theorem dTwoStopJump0 : runMacro 256 dTwoShapeStopAt0=some dTwoShapeStopAt256 := by rfl

private def dTwoShapeStopAt512 : Config := ⟨.mEL,[(.Z,0),(.W,1016),(.Z,0),(.W,0),(.Z,0),(.W,24),(.Z,0),(.W,7),(.O,0),(.W,0),(.Z,1),(.W,1),(.O,1)],[(.W,40)]⟩

private theorem dTwoStopJump256 : runMacro 256 dTwoShapeStopAt256=some dTwoShapeStopAt512 := by rfl

private def dTwoShapeStopAt768 : Config := ⟨.mCL,[(.O,1),(.W,52),(.O,1),(.W,0),(.Z,0),(.W,1011),(.O,1),(.W,0),(.Z,0),(.W,23),(.O,1),(.W,0),(.Z,0),(.W,5),(.O,0),(.W,0),(.Z,1),(.W,1),(.O,1)],[(.O,0)]⟩

private theorem dTwoStopJump512 : runMacro 256 dTwoShapeStopAt512=some dTwoShapeStopAt768 := by rfl

private def dTwoShapeStopAt1024 : Config := ⟨.mAR,[(.O,2),(.W,1008),(.O,1),(.W,0),(.Z,0),(.W,22),(.Z,0),(.W,0),(.Z,0),(.W,5),(.O,0),(.W,0),(.Z,1),(.W,1),(.O,1)],[(.O,0),(.W,68)]⟩

private theorem dTwoStopJump768 : runMacro 256 dTwoShapeStopAt768=some dTwoShapeStopAt1024 := by rfl

private def dTwoShapeStopAt1280 : Config := ⟨.mFL,[(.O,0),(.Z,0),(.O,0),(.W,1004),(.Z,0),(.W,23),(.O,1),(.W,6),(.Z,0),(.W,1),(.O,0),(.W,0),(.O,1)],[(.Z,1),(.W,82)]⟩

private theorem dTwoStopJump1024 : runMacro 256 dTwoShapeStopAt1024=some dTwoShapeStopAt1280 := by rfl

private def dTwoShapeStopAt1536 : Config := ⟨.mAR,[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,1000),(.Z,0),(.W,22),(.Z,0),(.W,6),(.Z,0),(.W,1),(.O,0),(.W,0),(.O,1)],[(.O,0),(.W,95)]⟩

private theorem dTwoStopJump1280 : runMacro 256 dTwoShapeStopAt1280=some dTwoShapeStopAt1536 := by rfl

private def dTwoShapeStopAt1792 : Config := ⟨.mBR,[(.O,1),(.W,998),(.O,1),(.W,21),(.O,1),(.W,0),(.Z,0),(.W,4),(.Z,0),(.W,1),(.O,0),(.W,0),(.O,1)],[(.W,110)]⟩

private theorem dTwoStopJump1536 : runMacro 256 dTwoShapeStopAt1536=some dTwoShapeStopAt1792 := by rfl

private def dTwoShapeStopAt2048 : Config := ⟨.mBR,[(.O,3),(.W,0),(.Z,0),(.W,993),(.O,1),(.W,20),(.Z,0),(.W,0),(.Z,0),(.W,4),(.Z,0),(.W,1),(.O,0),(.W,0),(.O,1)],[(.O,0),(.Z,0),(.W,123)]⟩

private theorem dTwoStopJump1792 : runMacro 256 dTwoShapeStopAt1792=some dTwoShapeStopAt2048 := by rfl

private def dTwoShapeStopAt2304 : Config := ⟨.mAR,[(.O,0),(.W,1),(.Z,0),(.O,0),(.W,0),(.O,1)],[(.O,1),(.W,5),(.O,1),(.W,19),(.O,1),(.W,991),(.O,1),(.W,137)]⟩

private theorem dTwoStopJump2048 : runMacro 256 dTwoShapeStopAt2048=some dTwoShapeStopAt2304 := by rfl

private def dTwoShapeStopAt2560 : Config := ⟨.mAR,[(.O,0),(.W,152),(.O,1),(.W,0),(.Z,0),(.W,986),(.Z,0),(.W,0),(.Z,0),(.W,17),(.O,1),(.W,5),(.O,1),(.W,0),(.Z,0),(.O,0),(.W,0),(.O,1)],[]⟩

private theorem dTwoStopJump2304 : runMacro 256 dTwoShapeStopAt2304=some dTwoShapeStopAt2560 := by rfl

private def dTwoShapeStopAt2816 : Config := ⟨.mEL,[(.Z,0),(.W,984),(.Z,0),(.W,0),(.Z,0),(.W,16),(.Z,0),(.W,5),(.O,1),(.W,0),(.Z,0),(.O,0),(.W,0),(.O,1)],[(.W,168)]⟩

private theorem dTwoStopJump2560 : runMacro 256 dTwoShapeStopAt2560=some dTwoShapeStopAt2816 := by rfl

private def dTwoShapeStopAt3072 : Config := ⟨.mCL,[(.O,1),(.W,180),(.O,1),(.W,0),(.Z,0),(.W,979),(.O,1),(.W,0),(.Z,0),(.W,15),(.O,1),(.W,0),(.Z,0),(.W,3),(.O,1),(.W,0),(.Z,0),(.O,0),(.W,0),(.O,1)],[(.O,0)]⟩

private theorem dTwoStopJump2816 : runMacro 256 dTwoShapeStopAt2816=some dTwoShapeStopAt3072 := by rfl

private def dTwoShapeStopAt3328 : Config := ⟨.mAR,[(.O,2),(.W,976),(.O,1),(.W,0),(.Z,0),(.W,14),(.Z,0),(.W,0),(.Z,0),(.W,3),(.O,1),(.W,0),(.Z,0),(.O,0),(.W,0),(.O,1)],[(.O,0),(.W,196)]⟩

private theorem dTwoStopJump3072 : runMacro 256 dTwoShapeStopAt3072=some dTwoShapeStopAt3328 := by rfl

private def dTwoShapeStopAt3584 : Config := ⟨.mCL,[(.W,15),(.O,1),(.W,4),(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,0),(.O,1)],[(.O,0),(.W,974),(.O,1),(.W,209)]⟩

private theorem dTwoStopJump3328 : runMacro 256 dTwoShapeStopAt3328=some dTwoShapeStopAt3584 := by rfl

private def dTwoShapeStopAt3840 : Config := ⟨.mCL,[(.O,1),(.W,224),(.O,1),(.W,0),(.Z,0),(.W,968),(.Z,0),(.W,14),(.Z,0),(.W,4),(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,0),(.O,1)],[(.O,0)]⟩

private theorem dTwoStopJump3584 : runMacro 256 dTwoShapeStopAt3584=some dTwoShapeStopAt3840 := by rfl

private def dTwoShapeStopAt4096 : Config := ⟨.mFL,[(.O,0),(.W,967),(.Z,0),(.W,13),(.O,1),(.W,0),(.Z,0),(.W,2),(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,0),(.O,1)],[(.Z,0),(.O,0),(.W,237)]⟩

private theorem dTwoStopJump3840 : runMacro 256 dTwoShapeStopAt3840=some dTwoShapeStopAt4096 := by rfl

private def dTwoShapeStopAt4352 : Config := ⟨.mEL,[(.O,1),(.W,0),(.Z,0),(.W,961),(.O,1),(.W,12),(.Z,0),(.W,0),(.Z,0),(.W,2),(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,0),(.O,1)],[(.W,253)]⟩

private theorem dTwoStopJump4096 : runMacro 256 dTwoShapeStopAt4096=some dTwoShapeStopAt4352 := by rfl

private def dTwoShapeStopAt4608 : Config := ⟨.mAR,[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,0)],[(.O,0),(.W,3),(.O,1),(.W,11),(.O,1),(.W,959),(.O,1),(.W,265)]⟩

private theorem dTwoStopJump4352 : runMacro 256 dTwoShapeStopAt4352=some dTwoShapeStopAt4608 := by rfl

private def dTwoShapeStopAt4864 : Config := ⟨.mEL,[(.W,280),(.O,1),(.W,0),(.Z,0),(.W,954),(.Z,0),(.W,0),(.Z,0),(.W,9),(.O,1),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,0)],[(.W,0)]⟩

private theorem dTwoStopJump4608 : runMacro 256 dTwoShapeStopAt4608=some dTwoShapeStopAt4864 := by rfl

private def dTwoShapeStopAt5120 : Config := ⟨.mFL,[(.O,2),(.W,951),(.Z,0),(.W,0),(.Z,0),(.W,8),(.Z,0),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,0)],[(.Z,0),(.W,296)]⟩

private theorem dTwoStopJump4864 : runMacro 256 dTwoShapeStopAt4864=some dTwoShapeStopAt5120 := by rfl

private def dTwoShapeStopAt5376 : Config := ⟨.mAR,[(.O,0),(.Z,0),(.W,0),(.Z,0),(.W,947),(.O,1),(.W,0),(.Z,0),(.W,7),(.O,1),(.W,0),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,0)],[(.W,309)]⟩

private theorem dTwoStopJump5120 : runMacro 256 dTwoShapeStopAt5120=some dTwoShapeStopAt5376 := by rfl

private def dTwoShapeStopAt5632 : Config := ⟨.mAR,[(.O,0),(.W,0),(.O,0),(.W,943),(.O,1),(.W,0),(.Z,0),(.W,6),(.Z,0),(.W,0),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,0)],[(.O,0),(.Z,0),(.W,324)]⟩

private theorem dTwoStopJump5376 : runMacro 256 dTwoShapeStopAt5376=some dTwoShapeStopAt5632 := by rfl

private def dTwoShapeStopAt5888 : Config := ⟨.mBR,[(.O,2),(.W,5),(.O,1),(.W,2),(.Z,0),(.W,0),(.Z,0),(.W,0)],[(.O,0),(.Z,0),(.O,0),(.Z,0),(.W,942),(.O,1),(.W,337)]⟩

private theorem dTwoStopJump5632 : runMacro 256 dTwoShapeStopAt5632=some dTwoShapeStopAt5888 := by rfl

private def dTwoShapeStopAt6144 : Config := ⟨.mAR,[(.O,0),(.Z,0),(.W,0),(.Z,0),(.W,936),(.Z,0),(.W,6),(.Z,0),(.W,2),(.Z,0),(.W,0),(.Z,0),(.W,0)],[(.W,353)]⟩

private theorem dTwoStopJump5888 : runMacro 256 dTwoShapeStopAt5888=some dTwoShapeStopAt6144 := by rfl

private def dTwoShapeStopAt6400 : Config := ⟨.mFL,[(.O,0),(.W,0),(.O,0),(.W,934),(.Z,0),(.W,5),(.O,1),(.W,0),(.Z,0),(.W,0),(.Z,0),(.W,0),(.Z,0),(.W,0)],[(.Z,0),(.W,365)]⟩

private theorem dTwoStopJump6144 : runMacro 256 dTwoShapeStopAt6144=some dTwoShapeStopAt6400 := by rfl

private def dTwoShapeStopAt6656 : Config := ⟨.mBR,[(.O,1),(.W,381),(.Z,0),(.W,0),(.Z,0),(.W,929),(.O,1),(.W,4),(.Z,0),(.W,0),(.Z,0),(.W,0),(.Z,0),(.W,0),(.Z,0),(.W,0)],[]⟩

private theorem dTwoStopJump6400 : runMacro 256 dTwoShapeStopAt6400=some dTwoShapeStopAt6656 := by rfl

private def dTwoShapeStopAt6912 : Config := ⟨.mBR,[(.O,1),(.Z,1),(.W,2),(.Z,0),(.O,0)],[(.O,0),(.Z,0),(.W,0),(.O,1),(.W,3),(.O,1),(.W,927),(.O,1),(.W,393)]⟩

private theorem dTwoStopJump6656 : runMacro 256 dTwoShapeStopAt6656=some dTwoShapeStopAt6912 := by rfl

private def dTwoShapeStopAt7168 : Config := ⟨.mEL,[(.W,12),(.O,1),(.W,0),(.Z,0),(.W,389),(.O,1),(.W,0),(.Z,0),(.W,925),(.O,0),(.W,2),(.Z,1),(.W,1),(.Z,1),(.W,2),(.Z,0),(.O,0)],[(.W,0)]⟩

private theorem dTwoStopJump6912 : runMacro 256 dTwoShapeStopAt6912=some dTwoShapeStopAt7168 := by rfl

private def dTwoShapeStopAt7424 : Config := ⟨.mBR,[(.O,1),(.W,27),(.Z,0),(.W,387),(.O,1),(.W,0),(.Z,0),(.W,924),(.Z,0),(.W,3),(.O,0),(.W,0),(.Z,1),(.W,2),(.Z,0),(.O,0)],[]⟩

private theorem dTwoStopJump7168 : runMacro 256 dTwoShapeStopAt7168=some dTwoShapeStopAt7424 := by rfl

private def dTwoShapeStopAt7680 : Config := ⟨.mBR,[(.O,1),(.W,382),(.Z,0),(.W,925),(.O,1),(.W,0),(.Z,0),(.W,1),(.O,0),(.W,0),(.Z,1),(.W,2),(.Z,0),(.O,0)],[(.O,0),(.Z,1),(.W,42)]⟩

private theorem dTwoStopJump7424 : runMacro 256 dTwoShapeStopAt7424=some dTwoShapeStopAt7680 := by rfl

private def dTwoShapeStopAt7936 : Config := ⟨.mFL,[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,378),(.Z,0),(.W,924),(.Z,0),(.W,0),(.Z,0),(.W,1),(.O,0),(.W,0),(.Z,1),(.W,2),(.Z,0),(.O,0)],[(.Z,0),(.W,55)]⟩

private theorem dTwoStopJump7680 : runMacro 256 dTwoShapeStopAt7680=some dTwoShapeStopAt7936 := by rfl

private def dTwoShapeStopAt8192 : Config := ⟨.mFL,[(.O,2),(.Z,0),(.W,375),(.O,1),(.W,923),(.O,1),(.W,2),(.Z,0),(.W,1),(.O,0),(.W,1),(.Z,0),(.O,0)],[(.Z,0),(.W,70)]⟩

private theorem dTwoStopJump7936 : runMacro 256 dTwoShapeStopAt7936=some dTwoShapeStopAt8192 := by rfl

private def dTwoShapeStopAt8448 : Config := ⟨.mAR,[(.O,0),(.W,1),(.Z,0),(.W,371),(.O,1),(.W,922),(.Z,0),(.W,2),(.Z,0),(.W,1),(.O,0),(.W,1),(.Z,0),(.O,0)],[(.O,1),(.W,83)]⟩

private theorem dTwoStopJump8192 : runMacro 256 dTwoShapeStopAt8192=some dTwoShapeStopAt8448 := by rfl

private def dTwoShapeStopAt8704 : Config := ⟨.mAR,[(.O,0),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,0),(.Z,0),(.W,1),(.O,0),(.W,1),(.Z,0),(.O,0)],[(.W,921),(.O,1),(.W,369),(.O,1),(.W,97)]⟩

private theorem dTwoStopJump8448 : runMacro 256 dTwoShapeStopAt8448=some dTwoShapeStopAt8704 := by rfl

private def dTwoShapeStopAt8960 : Config := ⟨.mFL,[(.O,2),(.Z,0),(.W,364),(.Z,0),(.W,0),(.Z,0),(.W,919),(.O,1),(.W,0),(.Z,0),(.W,0),(.Z,0),(.W,1),(.O,0),(.W,1),(.Z,0),(.O,0)],[(.Z,0),(.W,114)]⟩

private theorem dTwoStopJump8704 : runMacro 256 dTwoShapeStopAt8704=some dTwoShapeStopAt8960 := by rfl

private def dTwoShapeStopAt9216 : Config := ⟨.mAR,[(.O,0),(.W,1),(.Z,0),(.W,360),(.Z,0),(.W,0),(.Z,0),(.W,918),(.Z,0),(.W,0),(.Z,0),(.W,0),(.Z,0),(.W,1),(.O,0),(.W,1),(.Z,0),(.O,0)],[(.O,1),(.W,127)]⟩

private theorem dTwoStopJump8960 : runMacro 256 dTwoShapeStopAt8960=some dTwoShapeStopAt9216 := by rfl

private def dTwoShapeStopAt9472 : Config := ⟨.mFL,[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,357),(.O,1),(.W,0),(.Z,0),(.W,917),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.O,0),(.W,1),(.Z,0),(.O,0)],[(.Z,0),(.W,139)]⟩

private theorem dTwoStopJump9216 : runMacro 256 dTwoShapeStopAt9216=some dTwoShapeStopAt9472 := by rfl

private def dTwoShapeStopAt9728 : Config := ⟨.mBR,[(.O,1),(.W,155),(.Z,0),(.W,355),(.O,1),(.W,0),(.Z,0),(.W,916),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.O,0),(.W,1),(.Z,0),(.O,0)],[]⟩

private theorem dTwoStopJump9472 : runMacro 256 dTwoShapeStopAt9472=some dTwoShapeStopAt9728 := by rfl

private def dTwoShapeStopAt9984 : Config := ⟨.mBR,[(.O,1),(.W,350),(.Z,0),(.W,917),(.O,1),(.W,2),(.Z,0),(.O,0),(.W,1),(.Z,0),(.O,0)],[(.O,0),(.Z,1),(.W,170)]⟩

private theorem dTwoStopJump9728 : runMacro 256 dTwoShapeStopAt9728=some dTwoShapeStopAt9984 := by rfl

private def dTwoShapeStopAt10240 : Config := ⟨.mFL,[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,346),(.Z,0),(.W,916),(.Z,0),(.W,2),(.Z,0),(.O,0),(.W,1),(.Z,0),(.O,0)],[(.Z,0),(.W,183)]⟩

private theorem dTwoStopJump9984 : runMacro 256 dTwoShapeStopAt9984=some dTwoShapeStopAt10240 := by rfl

private def dTwoShapeStopAt10496 : Config := ⟨.mCL,[(.O,1),(.W,344),(.O,1),(.W,915),(.O,1),(.W,0),(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,1),(.Z,0),(.O,0)],[(.O,2),(.W,197)]⟩

private theorem dTwoStopJump10240 : runMacro 256 dTwoShapeStopAt10240=some dTwoShapeStopAt10496 := by rfl

private def dTwoShapeStopAt10752 : Config := ⟨.mAR,[(.O,0),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,339),(.O,1),(.W,914),(.Z,0),(.W,0),(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,1),(.Z,0),(.O,0)],[(.W,211)]⟩

private theorem dTwoStopJump10496 : runMacro 256 dTwoShapeStopAt10496=some dTwoShapeStopAt10752 := by rfl

private def dTwoShapeStopAt11008 : Config := ⟨.mBR,[(.O,3),(.W,1),(.Z,0),(.W,1),(.Z,0),(.O,0)],[(.O,0),(.Z,0),(.W,913),(.O,1),(.W,337),(.O,1),(.W,225)]⟩

private theorem dTwoStopJump10752 : runMacro 256 dTwoShapeStopAt10752=some dTwoShapeStopAt11008 := by rfl

private def dTwoShapeStopAt11264 : Config := ⟨.mAR,[(.O,2),(.Z,0),(.W,332),(.Z,0),(.W,0),(.Z,0),(.W,911),(.O,1),(.W,1),(.Z,0),(.W,1),(.Z,0),(.O,0)],[(.O,0),(.W,242)]⟩

private theorem dTwoStopJump11008 : runMacro 256 dTwoShapeStopAt11008=some dTwoShapeStopAt11264 := by rfl

private def dTwoShapeStopAt11520 : Config := ⟨.mAR,[(.O,0),(.Z,0),(.W,328),(.Z,0),(.W,0),(.Z,0),(.W,910),(.Z,0),(.W,1),(.Z,0),(.W,1),(.Z,0),(.O,0)],[(.W,1),(.O,1),(.W,255)]⟩

private theorem dTwoStopJump11264 : runMacro 256 dTwoShapeStopAt11264=some dTwoShapeStopAt11520 := by rfl

private def dTwoShapeStopAt11776 : Config := ⟨.mBR,[(.O,0),(.W,325),(.O,1),(.W,0),(.Z,0),(.W,909),(.O,1),(.W,0),(.Z,1),(.W,1),(.Z,0),(.O,0)],[(.O,0),(.Z,0),(.O,0),(.Z,0),(.W,270)]⟩

private theorem dTwoStopJump11520 : runMacro 256 dTwoShapeStopAt11520=some dTwoShapeStopAt11776 := by rfl

private def dTwoShapeStopAt12032 : Config := ⟨.mFL,[(.O,0),(.W,1),(.Z,0),(.W,321),(.O,1),(.W,0),(.Z,0),(.W,908),(.Z,0),(.W,0),(.Z,1),(.W,1),(.Z,0),(.O,0)],[(.Z,0),(.O,0),(.W,283)]⟩

private theorem dTwoStopJump11776 : runMacro 256 dTwoShapeStopAt11776=some dTwoShapeStopAt12032 := by rfl

private def dTwoShapeStopAt12288 : Config := ⟨.mEL,[(.W,288),(.O,0),(.W,320),(.Z,1),(.W,909),(.Z,1),(.W,1),(.O,1),(.W,0),(.Z,1),(.O,0)],[(.W,0),(.O,1),(.W,5)]⟩

private theorem dTwoStopJump12032 : runMacro 256 dTwoShapeStopAt12032=some dTwoShapeStopAt12288 := by rfl

private def dTwoShapeStopAt12544 : Config := ⟨.mBR,[(.O,1),(.W,0),(.O,1),(.W,283),(.O,1),(.W,320),(.Z,0),(.W,909),(.O,0),(.W,0),(.O,1),(.W,0),(.Z,1),(.O,0)],[(.W,20)]⟩

private theorem dTwoStopJump12288 : runMacro 256 dTwoShapeStopAt12288=some dTwoShapeStopAt12544 := by rfl

private def dTwoShapeStopAt12800 : Config := ⟨.mFL,[(.O,0),(.W,1),(.Z,0),(.W,907),(.O,0),(.W,0),(.O,1),(.W,0),(.Z,1),(.O,0)],[(.Z,0),(.O,0),(.W,319),(.O,1),(.W,281),(.O,1),(.W,33)]⟩

private theorem dTwoStopJump12544 : runMacro 256 dTwoShapeStopAt12544=some dTwoShapeStopAt12800 := by rfl

private def dTwoShapeStopAt13056 : Config := ⟨.mCL,[(.O,1),(.W,49),(.Z,0),(.W,0),(.Z,0),(.W,276),(.Z,0),(.W,0),(.Z,0),(.W,317),(.O,1),(.W,0),(.Z,0),(.W,907),(.O,0),(.W,0),(.O,1),(.W,0),(.Z,1),(.O,0)],[(.O,0)]⟩

private theorem dTwoStopJump12800 : runMacro 256 dTwoShapeStopAt12800=some dTwoShapeStopAt13056 := by rfl

private def dTwoShapeStopAt13312 : Config := ⟨.mBR,[(.O,1),(.W,0),(.O,1),(.W,272),(.Z,0),(.W,0),(.Z,0),(.W,316),(.Z,0),(.W,0),(.Z,0),(.W,907),(.O,0),(.W,0),(.O,1),(.W,0),(.Z,1),(.O,0)],[(.W,64)]⟩

private theorem dTwoStopJump13056 : runMacro 256 dTwoShapeStopAt13056=some dTwoShapeStopAt13312 := by rfl

private def dTwoShapeStopAt13568 : Config := ⟨.mBR,[(.O,1),(.W,77),(.Z,0),(.W,0),(.Z,0),(.W,269),(.O,1),(.W,0),(.Z,0),(.W,315),(.O,1),(.W,908),(.Z,0),(.W,0),(.Z,0),(.W,0),(.Z,1),(.O,0)],[]⟩

private theorem dTwoStopJump13312 : runMacro 256 dTwoShapeStopAt13312=some dTwoShapeStopAt13568 := by rfl

private def dTwoShapeStopAt13824 : Config := ⟨.mBR,[(.O,3),(.W,265),(.O,1),(.W,0),(.Z,0),(.W,314),(.Z,0),(.W,908),(.Z,0),(.W,0),(.Z,0),(.W,0),(.Z,1),(.O,0)],[(.O,0),(.Z,1),(.W,92)]⟩

private theorem dTwoStopJump13568 : runMacro 256 dTwoShapeStopAt13568=some dTwoShapeStopAt13824 := by rfl

private def dTwoShapeStopAt14080 : Config := ⟨.mFL,[(.O,0),(.W,0),(.O,0),(.W,313),(.O,1),(.W,0),(.Z,0),(.W,906),(.Z,0),(.W,0),(.Z,0),(.W,0),(.Z,1),(.O,0)],[(.Z,1),(.W,264),(.O,1),(.W,105)]⟩

private theorem dTwoStopJump13824 : runMacro 256 dTwoShapeStopAt13824=some dTwoShapeStopAt14080 := by rfl

private def dTwoShapeStopAt14336 : Config := ⟨.mBR,[(.O,1),(.W,121),(.Z,0),(.W,0),(.Z,0),(.W,258),(.Z,0),(.W,314),(.Z,0),(.W,0),(.Z,0),(.W,906),(.Z,0),(.W,0),(.Z,0),(.W,0),(.Z,1),(.O,0)],[]⟩

private theorem dTwoStopJump14080 : runMacro 256 dTwoShapeStopAt14080=some dTwoShapeStopAt14336 := by rfl

private def dTwoShapeStopAt14524 : Config := ⟨.mFL,[],[(.Z,0),(.O,0),(.Z,0),(.W,2),(.O,1),(.W,907),(.O,1),(.W,313),(.O,1),(.W,257),(.O,1),(.W,129)]⟩

private theorem dTwoStopJump14336 : runMacro 188 dTwoShapeStopAt14336=some dTwoShapeStopAt14524 := by rfl

theorem dTwoPreparedShapeStops : runMacro 14525 dTwoShapeStopAt0=none := by
  change runMacro (256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(256+(188+1))))))))))))))))))))))))))))))))))))))))))))))))))))))))) dTwoShapeStopAt0=none
  rw [donorRunMacroAppend 256,dTwoStopJump0,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump256,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump512,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump768,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump1024,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump1280,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump1536,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump1792,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump2048,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump2304,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump2560,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump2816,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump3072,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump3328,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump3584,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump3840,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump4096,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump4352,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump4608,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump4864,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump5120,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump5376,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump5632,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump5888,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump6144,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump6400,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump6656,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump6912,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump7168,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump7424,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump7680,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump7936,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump8192,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump8448,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump8704,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump8960,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump9216,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump9472,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump9728,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump9984,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump10240,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump10496,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump10752,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump11008,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump11264,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump11520,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump11776,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump12032,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump12288,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump12544,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump12800,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump13056,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump13312,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump13568,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump13824,Option.bind_some]
  rw [donorRunMacroAppend 256,dTwoStopJump14080,Option.bind_some]
  rw [donorRunMacroAppend 188,dTwoStopJump14336,Option.bind_some]
  rfl

#print axioms dTwoPreparedShapeStops

end
