import CanonicalRenewal
namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452RootedLeadSeven {n : Nat} (S : List Nat)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,7149320)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,418867623)::(.O,1)::(.W,9370833349)::(corePack S)⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,418867623)::(.O,1)::(.W,0)::(.Z,0)::(.W,7149320)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,9370833349)::(corePack S)⟩ := by
  have H1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,7149320)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.W,418867623)::(.O,1)::(.W,9370833349)::(corePack S)⟩ :=
    .next H rfl
  have H2 : MacroAt (n+1+1) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,7149320)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.W,418867623)::(.O,1)::(.W,9370833349)::(corePack S)⟩ :=
    .next H1 rfl
  have H3 : MacroAt (n+1+1+1) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,7149320)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.W,418867623)::(.O,1)::(.W,9370833349)::(corePack S)⟩ :=
    .next H2 rfl
  have H4 : MacroAt (n+1+1+1+1) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,7149320)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,418867623)::(.O,1)::(.W,9370833349)::(corePack S)⟩ :=
    .next H3 rfl
  have H5 : MacroAt (n+1+1+1+1+1) ⟨.mAR,(.O,0)::(.W,418867624)::(.O,1)::(.W,0)::(.Z,0)::(.W,7149320)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,1)::(.W,9370833349)::(corePack S)⟩ :=
    .next H4 rfl
  have H6 : MacroAt (n+1+1+1+1+1+1) ⟨.mFL,(.O,0)::(.W,418867624)::(.O,1)::(.W,0)::(.Z,0)::(.W,7149320)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,9370833349)::(corePack S)⟩ :=
    .next H5 rfl
  have H7 : MacroAt (n+1+1+1+1+1+1+1) ⟨.mBR,(.O,2)::(.W,418867623)::(.O,1)::(.W,0)::(.Z,0)::(.W,7149320)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,9370833349)::(corePack S)⟩ :=
    .next H6 rfl
  simpa only [Nat.add_assoc,Nat.reduceAdd] using H7

#print axioms h452RootedLeadSeven
end BB6.H452
