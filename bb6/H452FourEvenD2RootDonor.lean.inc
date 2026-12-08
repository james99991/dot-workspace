/- A finite certificate from the actual macro root after A0 to
the first recorded canonical D2 packet. It supplies ancestry only
to 3357 macro steps, not to the subsequent long calendar. -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def dTwoRootAt0 : Config := ⟨.mBR,[(.O,0)],[]⟩

private def dTwoRootAt256 : Config := ⟨.mBR,[(.O,1),(.W,0),(.O,1),(.W,3),(.Z,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,0),(.Z,0),(.O,0)],[(.W,0)]⟩

private theorem dTwoRootJump0 : runMacro 256 dTwoRootAt0=some dTwoRootAt256 := by rfl

private def dTwoRootAt512 : Config := ⟨.mAR,[(.O,0),(.Z,0),(.O,0),(.W,7),(.Z,1),(.W,3),(.Z,1),(.W,1),(.Z,1),(.W,1),(.O,1)],[(.O,0),(.Z,0),(.W,2)]⟩

private theorem dTwoRootJump256 : runMacro 256 dTwoRootAt256=some dTwoRootAt512 := by rfl

private def dTwoRootAt768 : Config := ⟨.mEL,[(.O,1),(.W,0),(.Z,0),(.W,4),(.Z,0),(.W,0),(.Z,0),(.W,1),(.O,0),(.W,0),(.Z,1),(.W,1),(.O,1)],[(.W,17)]⟩

private theorem dTwoRootJump512 : runMacro 256 dTwoRootAt512=some dTwoRootAt768 := by rfl

private def dTwoRootAt1024 : Config := ⟨.mCL,[(.O,1),(.W,31),(.Z,0),(.W,2),(.Z,0),(.W,0),(.Z,0),(.W,0),(.Z,0),(.W,1),(.O,0),(.W,0),(.O,1)],[(.O,0)]⟩

private theorem dTwoRootJump768 : runMacro 256 dTwoRootAt768=some dTwoRootAt1024 := by rfl

private def dTwoRootAt1280 : Config := ⟨.mFL,[(.O,0),(.W,0),(.O,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,0)],[(.Z,0),(.W,43)]⟩

private theorem dTwoRootJump1024 : runMacro 256 dTwoRootAt1024=some dTwoRootAt1280 := by rfl

private def dTwoRootAt1536 : Config := ⟨.mEL,[(.W,0)],[(.W,0),(.O,1),(.W,59)]⟩

private theorem dTwoRootJump1280 : runMacro 256 dTwoRootAt1280=some dTwoRootAt1536 := by rfl

private def dTwoRootAt1792 : Config := ⟨.mAR,[(.O,0),(.W,0),(.O,0),(.W,59),(.O,1),(.W,0),(.Z,0),(.O,0)],[(.O,0),(.W,9)]⟩

private theorem dTwoRootJump1536 : runMacro 256 dTwoRootAt1536=some dTwoRootAt1792 := by rfl

private def dTwoRootAt2048 : Config := ⟨.mFL,[(.O,2),(.Z,0),(.W,15),(.O,0),(.W,56),(.Z,1),(.W,1),(.O,1)],[(.Z,0),(.W,6)]⟩

private theorem dTwoRootJump1792 : runMacro 256 dTwoRootAt1792=some dTwoRootAt2048 := by rfl

private def dTwoRootAt2304 : Config := ⟨.mBR,[(.O,2),(.W,11),(.O,1),(.W,56),(.Z,0),(.W,0)],[(.O,0),(.Z,0),(.O,0),(.Z,0),(.W,20)]⟩

private theorem dTwoRootJump2048 : runMacro 256 dTwoRootAt2048=some dTwoRootAt2304 := by rfl

private def dTwoRootAt2560 : Config := ⟨.mEL,[(.W,0)],[(.W,0),(.O,1),(.W,55),(.O,1),(.W,9),(.O,1),(.W,33)]⟩

private theorem dTwoRootJump2304 : runMacro 256 dTwoRootAt2304=some dTwoRootAt2560 := by rfl

private def dTwoRootAt2816 : Config := ⟨.mAR,[(.O,0),(.W,48),(.O,1),(.W,0),(.Z,0),(.W,4),(.Z,0),(.W,0),(.Z,0),(.W,53),(.O,1),(.W,0),(.Z,0),(.O,0)],[]⟩

private theorem dTwoRootJump2560 : runMacro 256 dTwoRootAt2560=some dTwoRootAt2816 := by rfl

private def dTwoRootAt3072 : Config := ⟨.mEL,[(.Z,0),(.W,2),(.Z,0),(.W,0),(.Z,0),(.W,52),(.Z,0),(.W,0),(.Z,0),(.O,0)],[(.W,64)]⟩

private theorem dTwoRootJump2816 : runMacro 256 dTwoRootAt2816=some dTwoRootAt3072 := by rfl

private def dTwoRootAt3328 : Config := ⟨.mEL,[(.W,8),(.O,1),(.W,0),(.Z,0),(.W,62),(.Z,0),(.W,1),(.O,0),(.W,52),(.Z,1),(.W,1),(.O,1)],[(.W,0)]⟩

private theorem dTwoRootJump3072 : runMacro 256 dTwoRootAt3072=some dTwoRootAt3328 := by rfl

def dTwoRootDonor : Config := ⟨.mEL,[(.O,2),(.W,52),(.Z,1),(.W,1),(.O,1)],[(.W,1),(.O,1),(.W,63),(.O,1),(.W,9)]⟩

private theorem dTwoRootJump3328 : runMacro 29 dTwoRootAt3328=some dTwoRootDonor := by rfl

private theorem donorMacroAtOfRun {n : Nat} {s : Config} (k : Nat)
    (h : MacroAt n s) {t : Config} (H : runMacro k s=some t) : MacroAt (n+k) t := by
  induction k generalizing n s with
  | zero =>
    have E : s=t := by simpa [runMacro] using H
    subst t
    simpa using h
  | succ k ih =>
    cases E : stepMacro s with
    | none => simp [runMacro,E] at H
    | some u =>
      have I := ih (MacroAt.next h E) (by simpa [runMacro,E] using H)
      rw [show n+(k+1)=n+1+k by omega]
      exact I

theorem dTwoRootDonorMacroAt : MacroAt 3357 dTwoRootDonor := by
  have h256 : MacroAt 256 dTwoRootAt256 := donorMacroAtOfRun 256 MacroAt.root dTwoRootJump0
  have h512 : MacroAt 512 dTwoRootAt512 := donorMacroAtOfRun 256 h256 dTwoRootJump256
  have h768 : MacroAt 768 dTwoRootAt768 := donorMacroAtOfRun 256 h512 dTwoRootJump512
  have h1024 : MacroAt 1024 dTwoRootAt1024 := donorMacroAtOfRun 256 h768 dTwoRootJump768
  have h1280 : MacroAt 1280 dTwoRootAt1280 := donorMacroAtOfRun 256 h1024 dTwoRootJump1024
  have h1536 : MacroAt 1536 dTwoRootAt1536 := donorMacroAtOfRun 256 h1280 dTwoRootJump1280
  have h1792 : MacroAt 1792 dTwoRootAt1792 := donorMacroAtOfRun 256 h1536 dTwoRootJump1536
  have h2048 : MacroAt 2048 dTwoRootAt2048 := donorMacroAtOfRun 256 h1792 dTwoRootJump1792
  have h2304 : MacroAt 2304 dTwoRootAt2304 := donorMacroAtOfRun 256 h2048 dTwoRootJump2048
  have h2560 : MacroAt 2560 dTwoRootAt2560 := donorMacroAtOfRun 256 h2304 dTwoRootJump2304
  have h2816 : MacroAt 2816 dTwoRootAt2816 := donorMacroAtOfRun 256 h2560 dTwoRootJump2560
  have h3072 : MacroAt 3072 dTwoRootAt3072 := donorMacroAtOfRun 256 h2816 dTwoRootJump2816
  have h3328 : MacroAt 3328 dTwoRootAt3328 := donorMacroAtOfRun 256 h3072 dTwoRootJump3072
  have h3357 : MacroAt 3357 dTwoRootDonor := donorMacroAtOfRun 29 h3328 dTwoRootJump3328
  exact h3357

#print axioms dTwoRootDonorMacroAt
end
