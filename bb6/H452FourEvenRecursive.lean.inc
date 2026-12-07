/-- Every checked boundary preserves the specified literal token suffix. -/
def CoreShield (T : List (TokL × Nat)) (n k : Nat) : Prop :=
  ∀ i≤k, ∀ s, MacroAt (n+i) s → ∃ P, P≠[] ∧ s.L=P++T

private theorem coreShieldRoot {T : List (TokL × Nat)} {n : Nat} {s : Config}
    (h : MacroAt n s) (hs : ∃ P, P≠[] ∧ s.L=P++T) : CoreShield T n 0 := by
  intro i hi u hu
  obtain rfl : i=0 := by omega
  exact (macroAtUnique h hu) ▸ hs

private theorem coreShieldExtend {T : List (TokL × Nat)} {n k : Nat} {s : Config}
    (h : MacroAt (n+(k+1)) s) (hs : ∃ P, P≠[] ∧ s.L=P++T) (hp : CoreShield T n k) :
    CoreShield T n (k+1) := by
  intro i hi u hu
  by_cases hk : i≤k
  · exact hp i hk u hu
  · obtain rfl : i=k+1 := by omega
    exact (macroAtUnique h hu) ▸ hs

theorem coreShieldWeaken (V : List (TokL × Nat)) {T : List (TokL × Nat)} {n k : Nat}
    (h : CoreShield (V++T) n k) : CoreShield T n k := by
  intro i hi s hs
  obtain ⟨P,hne,hP⟩ := h i hi s hs
  exact ⟨P++V,by simp [hne],by simpa [List.append_assoc] using hP⟩

theorem coreShieldJoin {T : List (TokL × Nat)} {n k j : Nat}
    (a : CoreShield T n k) (b : CoreShield T (n+k) j) : CoreShield T n (k+j) := by
  intro i hi s hs
  by_cases hi' : i≤k
  · exact a i hi' s hs
  · have hh : n+i=n+k+(i-k) := by omega
    exact b (i-k) (by omega) s (hh ▸ hs)

macro "core_step" : tactic =>
  `(tactic| first
    | rfl
    | (simp [stepMacro,pushOL,pushWL,pushZ1L,pushZL,pushOR,pushZ1R,pushWR,
        push01PairsR,tailOL,tailWL,tailZL,tailOR,tailZR,tailWR,
        Nat.add_mod,Nat.mul_mod,Nat.add_assoc] <;> omega))

/-- The compressed core cannot contain an unobserved E/O3 checkpoint. -/
def CoreNoEThree (n k : Nat) : Prop :=
  ∀ i≤k, ∀ s, MacroAt (n+i) s → s.mode=.mEL → ¬∃ L, s.L=(.O,2)::L

private theorem coreNoEThreeRoot {n : Nat} {s : Config} (h : MacroAt n s)
    (hs : s.mode=.mEL → ¬∃ L, s.L=(.O,2)::L) : CoreNoEThree n 0 := by
  intro i hi u hu
  obtain rfl : i=0 := by omega
  exact (macroAtUnique h hu) ▸ hs

private theorem coreNoEThreeExtend {n k : Nat} {s : Config}
    (h : MacroAt (n+(k+1)) s) (hs : s.mode=.mEL → ¬∃ L, s.L=(.O,2)::L)
    (hp : CoreNoEThree n k) : CoreNoEThree n (k+1) := by
  intro i hi u hu
  by_cases hk : i≤k
  · exact hp i hk u hu
  · obtain rfl : i=k+1 := by omega
    exact (macroAtUnique h hu) ▸ hs

theorem coreNoEThreeJoin {n k j : Nat}
    (a : CoreNoEThree n k) (b : CoreNoEThree (n+k) j) : CoreNoEThree n (k+j) := by
  intro i hi s hs
  by_cases hk : i≤k
  · exact a i hk s hs
  · have hh : n+i=n+k+(i-k) := by omega
    exact b (i-k) (by omega) s (hh ▸ hs)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem coreLast {n : Nat} (a b : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::[]⟩) :
    MacroAt (n+53) ⟨.mBR,(.O,1)::(.W,a+1)::T,(.W,2*b+6)::[]⟩ ∧ CoreShield T n 53 ∧ CoreNoEThree n 53 := by
  have p0 := coreShieldRoot h ⟨[(.O,2),(.W,a+2)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,a+2)::T,(.O,0)::(.W,2*b+1)::[]⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,0),(.W,0),(.O,0),(.W,a+2)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,a+2)::T,(.Z,0)::(.W,2*b+1)::[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.O,0),(.W,0),(.O,0),(.W,a+2)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by intro hm; cases hm) e1
  have h3 : MacroAt (n+3) ⟨.mBR,(.O,3)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.W,2*b+1)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,3),(.W,a+2)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by intro hm; cases hm) e2
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,a+2)::T,(.W,2*b+1)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,0),(.W,0),(.O,1),(.W,a+2)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,a+2)::T,[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,0),(.W,2*b+2),(.O,1),(.W,a+2)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mBR,(.O,1)::(.W,2*b+2)::(.O,1)::(.W,a+2)::T,[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,1),(.W,2*b+2),(.O,1),(.W,a+2)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mCL,(.O,1)::(.W,2*b+2)::(.O,1)::(.W,a+2)::T,(.O,0)::[]⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,1),(.W,2*b+2),(.O,1),(.W,a+2)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mEL,(.W,2*b+2)::(.O,1)::(.W,a+2)::T,(.W,0)::[]⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.W,2*b+2),(.O,1),(.W,a+2)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by rintro _ ⟨_,he⟩; cases he) e7
  have h9 : MacroAt (n+9) ⟨.mEL,(.O,1)::(.W,a+2)::T,(.W,2*b+3)::[]⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,1),(.W,a+2)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by rintro _ ⟨_,he⟩; cases he) e8
  have h10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.Z,0)::(.W,a+2)::T,(.W,2*b+3)::[]⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,0),(.Z,0),(.W,a+2)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,2*b+3)::(.Z,0)::(.W,a+2)::T,[]⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,0),(.W,2*b+3),(.Z,0),(.W,a+2)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mBR,(.O,1)::(.W,2*b+3)::(.Z,0)::(.W,a+2)::T,[]⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,1),(.W,2*b+3),(.Z,0),(.W,a+2)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mCL,(.O,1)::(.W,2*b+3)::(.Z,0)::(.W,a+2)::T,(.O,0)::[]⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.O,1),(.W,2*b+3),(.Z,0),(.W,a+2)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by intro hm; cases hm) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.W,2*b+3)::(.Z,0)::(.W,a+2)::T,(.W,0)::[]⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.W,2*b+3),(.Z,0),(.W,a+2)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mEL,(.Z,0)::(.W,a+2)::T,(.W,2*b+4)::[]⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.Z,0),(.W,a+2)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by rintro _ ⟨_,he⟩; cases he) e14
  have h16 : MacroAt (n+16) ⟨.mCL,(.W,a+2)::T,(.O,0)::(.W,2*b+4)::[]⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.W,a+2)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mAR,(.O,2)::(.W,a+1)::T,(.O,0)::(.W,2*b+4)::[]⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,2),(.W,a+1)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mFL,(.O,2)::(.W,a+1)::T,(.Z,0)::(.W,2*b+4)::[]⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,2),(.W,a+1)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mBR,(.O,2)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+4)::[]⟩ := .next h18 (by core_step)
  have p19 := coreShieldExtend (k := 18) h19 ⟨[(.O,2),(.W,a)],by simp,rfl⟩ p18
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b+4)::[]⟩ := .next h19 (by core_step)
  have p20 := coreShieldExtend (k := 19) h20 ⟨[(.O,0),(.W,0),(.O,0),(.W,a)],by simp,rfl⟩ p19
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  have h21 : MacroAt (n+21) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,a)::T,(.Z,1)::(.W,2*b+4)::[]⟩ := .next h20 (by core_step)
  have p21 := coreShieldExtend (k := 20) h21 ⟨[(.O,0),(.W,0),(.O,0),(.W,a)],by simp,rfl⟩ p20
  have e21 := coreNoEThreeExtend (k := 20) h21 (by intro hm; cases hm) e20
  have h22 : MacroAt (n+22) ⟨.mBR,(.O,3)::(.W,a)::T,(.O,0)::(.Z,1)::(.W,2*b+4)::[]⟩ := .next h21 (by core_step)
  have p22 := coreShieldExtend (k := 21) h22 ⟨[(.O,3),(.W,a)],by simp,rfl⟩ p21
  have e22 := coreNoEThreeExtend (k := 21) h22 (by intro hm; cases hm) e21
  have h23 : MacroAt (n+23) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,a)::T,(.W,2*b+4)::[]⟩ := .next h22 (by core_step)
  have p23 := coreShieldExtend (k := 22) h23 ⟨[(.O,1),(.W,0),(.O,1),(.W,a)],by simp,rfl⟩ p22
  have e23 := coreNoEThreeExtend (k := 22) h23 (by intro hm; cases hm) e22
  have h24 : MacroAt (n+24) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,a)::T,(.O,2)::(.W,2*b+3)::[]⟩ := .next h23 (by core_step)
  have p24 := coreShieldExtend (k := 23) h24 ⟨[(.O,1),(.W,0),(.O,1),(.W,a)],by simp,rfl⟩ p23
  have e24 := coreNoEThreeExtend (k := 23) h24 (by intro hm; cases hm) e23
  have h25 : MacroAt (n+25) ⟨.mEL,(.W,0)::(.O,1)::(.W,a)::T,(.W,0)::(.O,1)::(.W,2*b+3)::[]⟩ := .next h24 (by core_step)
  have p25 := coreShieldExtend (k := 24) h25 ⟨[(.W,0),(.O,1),(.W,a)],by simp,rfl⟩ p24
  have e25 := coreNoEThreeExtend (k := 24) h25 (by rintro _ ⟨_,he⟩; cases he) e24
  have h26 : MacroAt (n+26) ⟨.mEL,(.O,1)::(.W,a)::T,(.W,1)::(.O,1)::(.W,2*b+3)::[]⟩ := .next h25 (by core_step)
  have p26 := coreShieldExtend (k := 25) h26 ⟨[(.O,1),(.W,a)],by simp,rfl⟩ p25
  have e26 := coreNoEThreeExtend (k := 25) h26 (by rintro _ ⟨_,he⟩; cases he) e25
  have h27 : MacroAt (n+27) ⟨.mAR,(.O,0)::(.Z,0)::(.W,a)::T,(.W,1)::(.O,1)::(.W,2*b+3)::[]⟩ := .next h26 (by core_step)
  have p27 := coreShieldExtend (k := 26) h27 ⟨[(.O,0),(.Z,0),(.W,a)],by simp,rfl⟩ p26
  have e27 := coreNoEThreeExtend (k := 26) h27 (by intro hm; cases hm) e26
  have h28 : MacroAt (n+28) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,a)::T,(.O,1)::(.W,2*b+3)::[]⟩ := .next h27 (by core_step)
  have p28 := coreShieldExtend (k := 27) h28 ⟨[(.O,0),(.W,1),(.Z,0),(.W,a)],by simp,rfl⟩ p27
  have e28 := coreNoEThreeExtend (k := 27) h28 (by intro hm; cases hm) e27
  have h29 : MacroAt (n+29) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,a)::T,(.Z,0)::(.O,0)::(.W,2*b+3)::[]⟩ := .next h28 (by core_step)
  have p29 := coreShieldExtend (k := 28) h29 ⟨[(.O,0),(.W,1),(.Z,0),(.W,a)],by simp,rfl⟩ p28
  have e29 := coreNoEThreeExtend (k := 28) h29 (by intro hm; cases hm) e28
  have h30 : MacroAt (n+30) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+3)::[]⟩ := .next h29 (by core_step)
  have p30 := coreShieldExtend (k := 29) h30 ⟨[(.O,2),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p29
  have e30 := coreNoEThreeExtend (k := 29) h30 (by intro hm; cases hm) e29
  have h31 : MacroAt (n+31) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.W,2*b+3)::[]⟩ := .next h30 (by core_step)
  have p31 := coreShieldExtend (k := 30) h31 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p30
  have e31 := coreNoEThreeExtend (k := 30) h31 (by intro hm; cases hm) e30
  have h32 : MacroAt (n+32) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.Z,0)::(.W,2*b+3)::[]⟩ := .next h31 (by core_step)
  have p32 := coreShieldExtend (k := 31) h32 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p31
  have e32 := coreNoEThreeExtend (k := 31) h32 (by intro hm; cases hm) e31
  have h33 : MacroAt (n+33) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b+3)::[]⟩ := .next h32 (by core_step)
  have p33 := coreShieldExtend (k := 32) h33 ⟨[(.O,3),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p32
  have e33 := coreNoEThreeExtend (k := 32) h33 (by intro hm; cases hm) e32
  have h34 : MacroAt (n+34) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.W,2*b+3)::[]⟩ := .next h33 (by core_step)
  have p34 := coreShieldExtend (k := 33) h34 ⟨[(.O,0),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p33
  have e34 := coreNoEThreeExtend (k := 33) h34 (by intro hm; cases hm) e33
  have h35 : MacroAt (n+35) ⟨.mAR,(.O,0)::(.W,2*b+4)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,[]⟩ := .next h34 (by core_step)
  have p35 := coreShieldExtend (k := 34) h35 ⟨[(.O,0),(.W,2*b+4),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p34
  have e35 := coreNoEThreeExtend (k := 34) h35 (by intro hm; cases hm) e34
  have h36 : MacroAt (n+36) ⟨.mBR,(.O,1)::(.W,2*b+4)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,[]⟩ := .next h35 (by core_step)
  have p36 := coreShieldExtend (k := 35) h36 ⟨[(.O,1),(.W,2*b+4),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p35
  have e36 := coreNoEThreeExtend (k := 35) h36 (by intro hm; cases hm) e35
  have h37 : MacroAt (n+37) ⟨.mCL,(.O,1)::(.W,2*b+4)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::[]⟩ := .next h36 (by core_step)
  have p37 := coreShieldExtend (k := 36) h37 ⟨[(.O,1),(.W,2*b+4),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p36
  have e37 := coreNoEThreeExtend (k := 36) h37 (by intro hm; cases hm) e36
  have h38 : MacroAt (n+38) ⟨.mEL,(.W,2*b+4)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.W,0)::[]⟩ := .next h37 (by core_step)
  have p38 := coreShieldExtend (k := 37) h38 ⟨[(.W,2*b+4),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p37
  have e38 := coreNoEThreeExtend (k := 37) h38 (by rintro _ ⟨_,he⟩; cases he) e37
  have h39 : MacroAt (n+39) ⟨.mEL,(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.W,2*b+5)::[]⟩ := .next h38 (by core_step)
  have p39 := coreShieldExtend (k := 38) h39 ⟨[(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p38
  have e39 := coreNoEThreeExtend (k := 38) h39 (by rintro _ ⟨_,he⟩; cases he) e38
  have h40 : MacroAt (n+40) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.W,2*b+5)::[]⟩ := .next h39 (by core_step)
  have p40 := coreShieldExtend (k := 39) h40 ⟨[(.O,0),(.Z,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p39
  have e40 := coreNoEThreeExtend (k := 39) h40 (by intro hm; cases hm) e39
  have h41 : MacroAt (n+41) ⟨.mAR,(.O,0)::(.W,2*b+5)::(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,[]⟩ := .next h40 (by core_step)
  have p41 := coreShieldExtend (k := 40) h41 ⟨[(.O,0),(.W,2*b+5),(.Z,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p40
  have e41 := coreNoEThreeExtend (k := 40) h41 (by intro hm; cases hm) e40
  have h42 : MacroAt (n+42) ⟨.mBR,(.O,1)::(.W,2*b+5)::(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,[]⟩ := .next h41 (by core_step)
  have p42 := coreShieldExtend (k := 41) h42 ⟨[(.O,1),(.W,2*b+5),(.Z,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p41
  have e42 := coreNoEThreeExtend (k := 41) h42 (by intro hm; cases hm) e41
  have h43 : MacroAt (n+43) ⟨.mCL,(.O,1)::(.W,2*b+5)::(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::[]⟩ := .next h42 (by core_step)
  have p43 := coreShieldExtend (k := 42) h43 ⟨[(.O,1),(.W,2*b+5),(.Z,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p42
  have e43 := coreNoEThreeExtend (k := 42) h43 (by intro hm; cases hm) e42
  have h44 : MacroAt (n+44) ⟨.mEL,(.W,2*b+5)::(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.W,0)::[]⟩ := .next h43 (by core_step)
  have p44 := coreShieldExtend (k := 43) h44 ⟨[(.W,2*b+5),(.Z,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p43
  have e44 := coreNoEThreeExtend (k := 43) h44 (by rintro _ ⟨_,he⟩; cases he) e43
  have h45 : MacroAt (n+45) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.W,2*b+6)::[]⟩ := .next h44 (by core_step)
  have p45 := coreShieldExtend (k := 44) h45 ⟨[(.Z,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p44
  have e45 := coreNoEThreeExtend (k := 44) h45 (by rintro _ ⟨_,he⟩; cases he) e44
  have h46 : MacroAt (n+46) ⟨.mCL,(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.W,2*b+6)::[]⟩ := .next h45 (by core_step)
  have p46 := coreShieldExtend (k := 45) h46 ⟨[(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p45
  have e46 := coreNoEThreeExtend (k := 45) h46 (by intro hm; cases hm) e45
  have h47 : MacroAt (n+47) ⟨.mAR,(.O,2)::(.Z,0)::(.W,a)::T,(.O,0)::(.W,2*b+6)::[]⟩ := .next h46 (by core_step)
  have p47 := coreShieldExtend (k := 46) h47 ⟨[(.O,2),(.Z,0),(.W,a)],by simp,rfl⟩ p46
  have e47 := coreNoEThreeExtend (k := 46) h47 (by intro hm; cases hm) e46
  have h48 : MacroAt (n+48) ⟨.mFL,(.O,2)::(.Z,0)::(.W,a)::T,(.Z,0)::(.W,2*b+6)::[]⟩ := .next h47 (by core_step)
  have p48 := coreShieldExtend (k := 47) h48 ⟨[(.O,2),(.Z,0),(.W,a)],by simp,rfl⟩ p47
  have e48 := coreNoEThreeExtend (k := 47) h48 (by intro hm; cases hm) e47
  have h49 : MacroAt (n+49) ⟨.mBR,(.O,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+6)::[]⟩ := .next h48 (by core_step)
  have p49 := coreShieldExtend (k := 48) h49 ⟨[(.O,0),(.W,a)],by simp,rfl⟩ p48
  have e49 := coreNoEThreeExtend (k := 48) h49 (by intro hm; cases hm) e48
  have h50 : MacroAt (n+50) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b+6)::[]⟩ := .next h49 (by core_step)
  have p50 := coreShieldExtend (k := 49) h50 ⟨[(.O,0),(.Z,0),(.O,0),(.W,a)],by simp,rfl⟩ p49
  have e50 := coreNoEThreeExtend (k := 49) h50 (by intro hm; cases hm) e49
  have h51 : MacroAt (n+51) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,a)::T,(.Z,1)::(.W,2*b+6)::[]⟩ := .next h50 (by core_step)
  have p51 := coreShieldExtend (k := 50) h51 ⟨[(.O,0),(.Z,0),(.O,0),(.W,a)],by simp,rfl⟩ p50
  have e51 := coreNoEThreeExtend (k := 50) h51 (by intro hm; cases hm) e50
  have h52 : MacroAt (n+52) ⟨.mBR,(.O,1)::(.W,a)::T,(.O,0)::(.Z,1)::(.W,2*b+6)::[]⟩ := .next h51 (by core_step)
  have p52 := coreShieldExtend (k := 51) h52 ⟨[(.O,1),(.W,a)],by simp,rfl⟩ p51
  have e52 := coreNoEThreeExtend (k := 51) h52 (by intro hm; cases hm) e51
  have h53 : MacroAt (n+53) ⟨.mBR,(.O,1)::(.W,a+1)::T,(.W,2*b+6)::[]⟩ := .next h52 (by core_step)
  have p53 := coreShieldExtend (k := 52) h53 ⟨[(.O,1),(.W,a+1)],by simp,rfl⟩ p52
  have e53 := coreNoEThreeExtend (k := 52) h53 (by intro hm; cases hm) e52
  exact ⟨h53,p53,e53⟩

#print axioms coreLast

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem coreEnter {n : Nat} (a b : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+5)::(.O,1)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+5)::(.O,1)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.O,0)::R⟩ ∧ CoreShield T n 7 ∧ CoreNoEThree n 7 := by
  have p0 := coreShieldRoot h ⟨[(.O,2),(.W,a+2)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,a+2)::T,(.O,0)::(.W,2*b+5)::(.O,1)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,0),(.W,0),(.O,0),(.W,a+2)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,a+2)::T,(.Z,0)::(.W,2*b+5)::(.O,1)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.O,0),(.W,0),(.O,0),(.W,a+2)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by intro hm; cases hm) e1
  have h3 : MacroAt (n+3) ⟨.mBR,(.O,3)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.W,2*b+5)::(.O,1)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,3),(.W,a+2)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by intro hm; cases hm) e2
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,a+2)::T,(.W,2*b+5)::(.O,1)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,0),(.W,0),(.O,1),(.W,a+2)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*b+6)::(.O,1)::(.W,a+2)::T,(.O,1)::R⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,0),(.W,2*b+6),(.O,1),(.W,a+2)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*b+6)::(.O,1)::(.W,a+2)::T,(.Z,0)::(.O,0)::R⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,0),(.W,2*b+6),(.O,1),(.W,a+2)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+5)::(.O,1)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.O,0)::R⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,2),(.W,2*b+5),(.O,1),(.W,a+2)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  exact ⟨h7,p7,e7⟩

#print axioms coreEnter

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem coreTurn {n : Nat} (b c d : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b)::(.O,1)::(.W,d)::T,(.W,c+1)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b)::(.Z,0)::(.W,d)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,c)::R⟩ ∧ CoreShield ((.W,d)::T) n 7 ∧ CoreNoEThree n 7 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,2*b),(.O,1)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b)::(.O,1)::(.W,d)::T,(.O,2)::(.W,c)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*b),(.O,1)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*b)::(.O,1)::(.W,d)::T,(.W,0)::(.O,1)::(.W,c)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*b),(.O,1)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,d)::T,(.W,2*b+1)::(.O,1)::(.W,c)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,1)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,d)::T,(.W,2*b+1)::(.O,1)::(.W,c)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,0),(.Z,0)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*b+1)::(.Z,0)::(.W,d)::T,(.O,1)::(.W,c)::R⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,0),(.W,2*b+1),(.Z,0)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*b+1)::(.Z,0)::(.W,d)::T,(.Z,0)::(.O,0)::(.W,c)::R⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,0),(.W,2*b+1),(.Z,0)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b)::(.Z,0)::(.W,d)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,c)::R⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,2),(.W,2*b),(.Z,0)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  exact ⟨h7,p7,e7⟩

#print axioms coreTurn

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem coreMiddle {n : Nat} (a b c : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b+3)::(.Z,0)::(.W,a+2)::T,(.W,c+1)::R⟩) :
    MacroAt (n+25) ⟨.mBR,(.O,2)::(.W,2*b+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,c)::R⟩ ∧ CoreShield T n 25 ∧ CoreNoEThree n 25 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,2*b+3),(.Z,0),(.W,a+2)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b+3)::(.Z,0)::(.W,a+2)::T,(.O,2)::(.W,c)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*b+3),(.Z,0),(.W,a+2)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*b+3)::(.Z,0)::(.W,a+2)::T,(.W,0)::(.O,1)::(.W,c)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*b+3),(.Z,0),(.W,a+2)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,a+2)::T,(.W,2*b+4)::(.O,1)::(.W,c)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.Z,0),(.W,a+2)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,a+2)::T,(.O,0)::(.W,2*b+4)::(.O,1)::(.W,c)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.W,a+2)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,a+1)::T,(.O,0)::(.W,2*b+4)::(.O,1)::(.W,c)::R⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,2),(.W,a+1)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,a+1)::T,(.Z,0)::(.W,2*b+4)::(.O,1)::(.W,c)::R⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,2),(.W,a+1)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+4)::(.O,1)::(.W,c)::R⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,2),(.W,a)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b+4)::(.O,1)::(.W,c)::R⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,0),(.O,0),(.W,a)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,a)::T,(.Z,1)::(.W,2*b+4)::(.O,1)::(.W,c)::R⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.W,0),(.O,0),(.W,a)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,a)::T,(.O,0)::(.Z,1)::(.W,2*b+4)::(.O,1)::(.W,c)::R⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,3),(.W,a)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,a)::T,(.W,2*b+4)::(.O,1)::(.W,c)::R⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,1),(.W,0),(.O,1),(.W,a)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,a)::T,(.O,2)::(.W,2*b+3)::(.O,1)::(.W,c)::R⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,1),(.W,0),(.O,1),(.W,a)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,a)::T,(.W,0)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c)::R⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.W,0),(.O,1),(.W,a)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by rintro _ ⟨_,he⟩; cases he) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,a)::T,(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c)::R⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.O,1),(.W,a)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,a)::T,(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c)::R⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.O,0),(.Z,0),(.W,a)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by intro hm; cases hm) e14
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,a)::T,(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c)::R⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.O,0),(.W,1),(.Z,0),(.W,a)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,a)::T,(.Z,0)::(.O,0)::(.W,2*b+3)::(.O,1)::(.W,c)::R⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,0),(.W,1),(.Z,0),(.W,a)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+3)::(.O,1)::(.W,c)::R⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,2),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.W,2*b+3)::(.O,1)::(.W,c)::R⟩ := .next h18 (by core_step)
  have p19 := coreShieldExtend (k := 18) h19 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p18
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,c)::R⟩ := .next h19 (by core_step)
  have p20 := coreShieldExtend (k := 19) h20 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p19
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  have h21 : MacroAt (n+21) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,c)::R⟩ := .next h20 (by core_step)
  have p21 := coreShieldExtend (k := 20) h21 ⟨[(.O,3),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p20
  have e21 := coreNoEThreeExtend (k := 20) h21 (by intro hm; cases hm) e20
  have h22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.W,2*b+3)::(.O,1)::(.W,c)::R⟩ := .next h21 (by core_step)
  have p22 := coreShieldExtend (k := 21) h22 ⟨[(.O,0),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p21
  have e22 := coreNoEThreeExtend (k := 21) h22 (by intro hm; cases hm) e21
  have h23 : MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,2*b+4)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,1)::(.W,c)::R⟩ := .next h22 (by core_step)
  have p23 := coreShieldExtend (k := 22) h23 ⟨[(.O,0),(.W,2*b+4),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p22
  have e23 := coreNoEThreeExtend (k := 22) h23 (by intro hm; cases hm) e22
  have h24 : MacroAt (n+24) ⟨.mFL,(.O,0)::(.W,2*b+4)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.Z,0)::(.O,0)::(.W,c)::R⟩ := .next h23 (by core_step)
  have p24 := coreShieldExtend (k := 23) h24 ⟨[(.O,0),(.W,2*b+4),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p23
  have e24 := coreNoEThreeExtend (k := 23) h24 (by intro hm; cases hm) e23
  have h25 : MacroAt (n+25) ⟨.mBR,(.O,2)::(.W,2*b+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,c)::R⟩ := .next h24 (by core_step)
  have p25 := coreShieldExtend (k := 24) h25 ⟨[(.O,2),(.W,2*b+3),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p24
  have e25 := coreNoEThreeExtend (k := 24) h25 (by intro hm; cases hm) e24
  exact ⟨h25,p25,e25⟩

#print axioms coreMiddle

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem coreLeave {n : Nat} (a b c : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.W,c+1)::R⟩) :
    MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,a+1)::T,(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ ∧ CoreShield T n 11 ∧ CoreNoEThree n 11 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,2*b+1),(.Z,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,2)::(.W,c)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*b+1),(.Z,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*b+1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.W,0)::(.O,1)::(.W,c)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*b+1),(.Z,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.Z,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.Z,0)::(.W,a)::T,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,2),(.Z,0),(.W,a)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.Z,0)::(.W,a)::T,(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,2),(.Z,0),(.W,a)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,0),(.W,a)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.Z,0),(.O,0),(.W,a)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,a)::T,(.Z,1)::(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.Z,0),(.O,0),(.W,a)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,1)::(.W,a)::T,(.O,0)::(.Z,1)::(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,1),(.W,a)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,a+1)::T,(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,1),(.W,a+1)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  exact ⟨h11,p11,e11⟩

#print axioms coreLeave

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem recoveryEnter {n : Nat} (a : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mEL,(.O,2)::T,(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::R⟩) :
    MacroAt (n+11) ⟨.mBR,(.O,2)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::T,(.O,0)::(.Z,0)::(.O,0)::R⟩ ∧ CoreShield T n 11 ∧ ClockQuiet T n 11 := by
  have p0 := coreShieldRoot h ⟨[(.O,2)],by simp,rfl⟩
  have q0 : ClockQuiet T n 0 := clockQuietRoot h (by clock_hidden)
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::T,(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,0),(.Z,0),(.O,0)],by simp,rfl⟩ p0
  have q1 := clockQuietExtend (k := 0) h1 (by clock_hidden) q0
  have h2 : MacroAt (n+2) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::T,(.O,1)::(.W,2*a+3)::(.O,1)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.O,0),(.W,1),(.Z,0),(.O,0)],by simp,rfl⟩ p1
  have q2 := clockQuietExtend (k := 1) h2 (by clock_hidden) q1
  have h3 : MacroAt (n+3) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::T,(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,0),(.W,1),(.Z,0),(.O,0)],by simp,rfl⟩ p2
  have q3 := clockQuietExtend (k := 2) h3 (by clock_hidden) q2
  have h4 : MacroAt (n+4) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.O,0)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,2),(.W,0),(.Z,0),(.O,0)],by simp,rfl⟩ p3
  have q4 := clockQuietExtend (k := 3) h4 (by clock_hidden) q3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::T,(.O,0)::(.W,2*a+3)::(.O,1)::R⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.O,0)],by simp,rfl⟩ p4
  have q5 := clockQuietExtend (k := 4) h5 (by clock_hidden) q4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::T,(.Z,0)::(.W,2*a+3)::(.O,1)::R⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.O,0)],by simp,rfl⟩ p5
  have q6 := clockQuietExtend (k := 5) h6 (by clock_hidden) q5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.O,0)::T,(.O,0)::(.Z,0)::(.W,2*a+3)::(.O,1)::R⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,3),(.W,0),(.Z,0),(.O,0)],by simp,rfl⟩ p6
  have q7 := clockQuietExtend (k := 6) h7 (by clock_hidden) q6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::T,(.W,2*a+3)::(.O,1)::R⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,0),(.O,1),(.W,0),(.Z,0),(.O,0)],by simp,rfl⟩ p7
  have q8 := clockQuietExtend (k := 7) h8 (by clock_hidden) q7
  have h9 : MacroAt (n+9) ⟨.mAR,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::T,(.O,1)::R⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.W,2*a+4),(.O,1),(.W,0),(.Z,0),(.O,0)],by simp,rfl⟩ p8
  have q9 := clockQuietExtend (k := 8) h9 (by clock_hidden) q8
  have h10 : MacroAt (n+10) ⟨.mFL,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::T,(.Z,0)::(.O,0)::R⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,0),(.W,2*a+4),(.O,1),(.W,0),(.Z,0),(.O,0)],by simp,rfl⟩ p9
  have q10 := clockQuietExtend (k := 9) h10 (by clock_hidden) q9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,2)::(.W,2*a+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::T,(.O,0)::(.Z,0)::(.O,0)::R⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,2),(.W,2*a+3),(.O,1),(.W,0),(.Z,0),(.O,0)],by simp,rfl⟩ p10
  have q11 := clockQuietExtend (k := 10) h11 (by clock_hidden) q10
  exact ⟨h11,p11,q11⟩

#print axioms recoveryEnter

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem recoveryLeave {n : Nat} (a b k : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+1)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,k)::T,(.W,b+1)::R⟩) :
    MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,k+1)::T,(.O,0)::(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,b)::R⟩ ∧ CoreShield T n 8 ∧ ClockQuiet ((.W,k)::T) n 8 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,2*a+1),(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,k)],by simp,rfl⟩
  have q0 : ClockQuiet ((.W,k)::T) n 0 := clockQuietRoot h (by clock_hidden)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+1)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,k)::T,(.O,2)::(.W,b)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*a+1),(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,k)],by simp,rfl⟩ p0
  have q1 := clockQuietExtend (k := 0) h1 (by clock_hidden) q0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+1)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,k)::T,(.W,0)::(.O,1)::(.W,b)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*a+1),(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,k)],by simp,rfl⟩ p1
  have q2 := clockQuietExtend (k := 1) h2 (by clock_hidden) q1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,k)::T,(.W,2*a+2)::(.O,1)::(.W,b)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,k)],by simp,rfl⟩ p2
  have q3 := clockQuietExtend (k := 2) h3 (by clock_hidden) q2
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,0)::(.Z,0)::(.O,0)::(.W,k)::T,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,b)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.W,0),(.Z,0),(.O,0),(.W,k)],by simp,rfl⟩ p3
  have q4 := clockQuietExtend (k := 3) h4 (by clock_hidden) q3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.Z,0)::(.O,0)::(.W,k)::T,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,b)::R⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,2),(.Z,0),(.O,0),(.W,k)],by simp,rfl⟩ p4
  have q5 := clockQuietExtend (k := 4) h5 (by clock_hidden) q4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.Z,0)::(.O,0)::(.W,k)::T,(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,b)::R⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,2),(.Z,0),(.O,0),(.W,k)],by simp,rfl⟩ p5
  have q6 := clockQuietExtend (k := 5) h6 (by clock_hidden) q5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,1)::(.W,k)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,b)::R⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,1),(.W,k)],by simp,rfl⟩ p6
  have q7 := clockQuietExtend (k := 6) h7 (by clock_hidden) q6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,k+1)::T,(.O,0)::(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,b)::R⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,k+1)],by simp,rfl⟩ p7
  have q8 := clockQuietExtend (k := 7) h8 (by clock_hidden) q7
  exact ⟨h8,p8,q8⟩

#print axioms recoveryLeave

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem shortLast {n : Nat} (a b : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::[]⟩) :
    MacroAt (n+23) ⟨.mBR,(.O,1)::(.W,a+1)::T,(.W,2*b+4)::[]⟩ ∧ CoreShield T n 23 ∧ CoreNoEThree n 23 := by
  have p0 := coreShieldRoot h ⟨[(.O,2),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.W,2*b+1)::[]⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.Z,0)::(.W,2*b+1)::[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by intro hm; cases hm) e1
  have h3 : MacroAt (n+3) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b+1)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,3),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by intro hm; cases hm) e2
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.W,2*b+1)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,0),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,0),(.W,2*b+2),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mBR,(.O,1)::(.W,2*b+2)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,1),(.W,2*b+2),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mCL,(.O,1)::(.W,2*b+2)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::[]⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,1),(.W,2*b+2),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mEL,(.W,2*b+2)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.W,0)::[]⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.W,2*b+2),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by rintro _ ⟨_,he⟩; cases he) e7
  have h9 : MacroAt (n+9) ⟨.mEL,(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.W,2*b+3)::[]⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by rintro _ ⟨_,he⟩; cases he) e8
  have h10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.W,2*b+3)::[]⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,0),(.Z,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,2*b+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,[]⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,0),(.W,2*b+3),(.Z,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mBR,(.O,1)::(.W,2*b+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,[]⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,1),(.W,2*b+3),(.Z,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mCL,(.O,1)::(.W,2*b+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::[]⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.O,1),(.W,2*b+3),(.Z,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by intro hm; cases hm) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.W,2*b+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.W,0)::[]⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.W,2*b+3),(.Z,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.W,2*b+4)::[]⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.Z,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by rintro _ ⟨_,he⟩; cases he) e14
  have h16 : MacroAt (n+16) ⟨.mCL,(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.W,2*b+4)::[]⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mAR,(.O,2)::(.Z,0)::(.W,a)::T,(.O,0)::(.W,2*b+4)::[]⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,2),(.Z,0),(.W,a)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mFL,(.O,2)::(.Z,0)::(.W,a)::T,(.Z,0)::(.W,2*b+4)::[]⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,2),(.Z,0),(.W,a)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mBR,(.O,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+4)::[]⟩ := .next h18 (by core_step)
  have p19 := coreShieldExtend (k := 18) h19 ⟨[(.O,0),(.W,a)],by simp,rfl⟩ p18
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b+4)::[]⟩ := .next h19 (by core_step)
  have p20 := coreShieldExtend (k := 19) h20 ⟨[(.O,0),(.Z,0),(.O,0),(.W,a)],by simp,rfl⟩ p19
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  have h21 : MacroAt (n+21) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,a)::T,(.Z,1)::(.W,2*b+4)::[]⟩ := .next h20 (by core_step)
  have p21 := coreShieldExtend (k := 20) h21 ⟨[(.O,0),(.Z,0),(.O,0),(.W,a)],by simp,rfl⟩ p20
  have e21 := coreNoEThreeExtend (k := 20) h21 (by intro hm; cases hm) e20
  have h22 : MacroAt (n+22) ⟨.mBR,(.O,1)::(.W,a)::T,(.O,0)::(.Z,1)::(.W,2*b+4)::[]⟩ := .next h21 (by core_step)
  have p22 := coreShieldExtend (k := 21) h22 ⟨[(.O,1),(.W,a)],by simp,rfl⟩ p21
  have e22 := coreNoEThreeExtend (k := 21) h22 (by intro hm; cases hm) e21
  have h23 : MacroAt (n+23) ⟨.mBR,(.O,1)::(.W,a+1)::T,(.W,2*b+4)::[]⟩ := .next h22 (by core_step)
  have p23 := coreShieldExtend (k := 22) h23 ⟨[(.O,1),(.W,a+1)],by simp,rfl⟩ p22
  have e23 := coreNoEThreeExtend (k := 22) h23 (by intro hm; cases hm) e22
  exact ⟨h23,p23,e23⟩

#print axioms shortLast

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem shortEnter {n : Nat} (a b : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+3)::(.O,1)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::R⟩ ∧ CoreShield T n 7 ∧ CoreNoEThree n 7 := by
  have p0 := coreShieldRoot h ⟨[(.O,2),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.W,2*b+3)::(.O,1)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,a)::T,(.Z,0)::(.W,2*b+3)::(.O,1)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by intro hm; cases hm) e1
  have h3 : MacroAt (n+3) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b+3)::(.O,1)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,3),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by intro hm; cases hm) e2
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.W,2*b+3)::(.O,1)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,0),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*b+4)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,1)::R⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,0),(.W,2*b+4),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*b+4)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.Z,0)::(.O,0)::R⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,0),(.W,2*b+4),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+3)::(.O,1)::(.W,0)::(.Z,0)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::R⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,2),(.W,2*b+3),(.O,1),(.W,0),(.Z,0),(.W,a)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  exact ⟨h7,p7,e7⟩

#print axioms shortEnter

/-- A compressed certificate for a right-stack clock. The recursive case
uses four calls on the shorter right tail, separated by five fixed stencils.
The indexed Nat fields are zero-based token counts. -/
inductive CorePlan : Nat → List (TokR × Nat) → Nat → List (TokR × Nat) → Nat → Prop
  | last (b : Nat) : CorePlan (2*b+1) [] (2*b+6) [] 53
  | more (b : Nat) {c c1 c2 c3 c4 n1 n2 n3 n4 : Nat} {R R1 R2 R3 R4 : List (TokR × Nat)}
      (p1 : CorePlan c R (c1+1) R1 n1) (p2 : CorePlan c1 R1 (c2+1) R2 n2)
      (p3 : CorePlan c2 R2 (c3+1) R3 n3) (p4 : CorePlan c3 R3 (c4+1) R4 n4) :
      CorePlan (2*b+5) ((.O,1)::(.W,c)::R) (2*b+2) ((.O,1)::(.W,c4)::R4)
        (7+n1+7+n2+25+n3+7+n4+11)

theorem CorePlan.evenOut {a b k : Nat} {R S : List (TokR × Nat)} (p : CorePlan a R b S k) :
    b%2=0 := by cases p <;> omega

set_option maxHeartbeats 3000000 in
/-- Check the compressed plan against the exact macro rule, preserving
any chosen suffix of the left tape throughout all recursive calls. -/
theorem CorePlan.runWithNoEThree {b d j : Nat} {R S : List (TokR × Nat)} (p : CorePlan b R d S j)
    (a n : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,b)::R⟩) :
    MacroAt (n+j) ⟨.mBR,(.O,1)::(.W,a+1)::T,(.W,d)::S⟩ ∧ CoreShield T n j ∧ CoreNoEThree n j := by
  induction p generalizing a n T with
  | last b => exact coreLast a b T h
  | @more b c c1 c2 c3 c4 n1 n2 n3 n4 R R1 R2 R3 R4 p1 p2 p3 p4 ih1 ih2 ih3 ih4 =>
    obtain ⟨h0,g0,e0⟩ := coreEnter a b T ((.W,c)::R) h
    obtain ⟨h1,g1,e1⟩ := ih1 (2*b+3) _ ((.O,1)::(.W,a+2)::T) h0
    obtain ⟨h2,g2,e2⟩ := coreTurn (b+2) c1 (a+2) T R1 h1
    obtain ⟨h3,g3,e3⟩ := ih2 (2*b+2) _ ((.Z,0)::(.W,a+2)::T) h2
    obtain ⟨h4,g4,e4⟩ := coreMiddle a b c2 T R2 h3
    obtain ⟨h5,g5,e5⟩ := ih3 (2*b+1) _ ((.O,1)::(.W,0)::(.Z,0)::(.W,a)::T) h4
    obtain ⟨h6,g6,e6⟩ := coreTurn (b+1) c3 0 ((.Z,0)::(.W,a)::T) R3 h5
    obtain ⟨h7,g7,e7⟩ := ih4 (2*b) _ ((.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T) h6
    obtain ⟨h8,g8,e8⟩ := coreLeave a b c4 T R4 h7
    have gg1 := coreShieldJoin g0 (coreShieldWeaken [(.O,1),(.W,a+2)] g1)
    have gg2 := coreShieldJoin gg1 (by simpa [Nat.add_assoc] using coreShieldWeaken [(.W,a+2)] g2)
    have gg3 := coreShieldJoin gg2 (by simpa [Nat.add_assoc] using coreShieldWeaken [(.Z,0),(.W,a+2)] g3)
    have gg4 := coreShieldJoin gg3 (by simpa [Nat.add_assoc] using g4)
    have gg5 := coreShieldJoin gg4 (by simpa [Nat.add_assoc] using coreShieldWeaken [(.O,1),(.W,0),(.Z,0),(.W,a)] g5)
    have gg6 := coreShieldJoin gg5 (by simpa [Nat.add_assoc] using coreShieldWeaken [(.W,0),(.Z,0),(.W,a)] g6)
    have gg7 := coreShieldJoin gg6 (by simpa [Nat.add_assoc] using coreShieldWeaken [(.Z,0),(.W,0),(.Z,0),(.W,a)] g7)
    have gg8 := coreShieldJoin gg7 (by simpa [Nat.add_assoc] using g8)
    have ee1 := coreNoEThreeJoin e0 e1
    have ee2 := coreNoEThreeJoin ee1 (by simpa [Nat.add_assoc] using e2)
    have ee3 := coreNoEThreeJoin ee2 (by simpa [Nat.add_assoc] using e3)
    have ee4 := coreNoEThreeJoin ee3 (by simpa [Nat.add_assoc] using e4)
    have ee5 := coreNoEThreeJoin ee4 (by simpa [Nat.add_assoc] using e5)
    have ee6 := coreNoEThreeJoin ee5 (by simpa [Nat.add_assoc] using e6)
    have ee7 := coreNoEThreeJoin ee6 (by simpa [Nat.add_assoc] using e7)
    have ee8 := coreNoEThreeJoin ee7 (by simpa [Nat.add_assoc] using e8)
    exact ⟨by simpa [Nat.add_assoc] using h8, by simpa [Nat.add_assoc] using gg8,
      by simpa [Nat.add_assoc] using ee8⟩

#print axioms CorePlan.runWithNoEThree

theorem CorePlan.run {b d j : Nat} {R S : List (TokR × Nat)} (p : CorePlan b R d S j)
    (a n : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,b)::R⟩) :
    MacroAt (n+j) ⟨.mBR,(.O,1)::(.W,a+1)::T,(.W,d)::S⟩ ∧ CoreShield T n j := by
  obtain ⟨hh,hp,_⟩ := p.runWithNoEThree a n T h
  exact ⟨hh,hp⟩
/-- A list of zero-based right W counts, packed with O2 separators. -/
def corePack : List Nat → List (TokR × Nat)
  | [] => []
  | b::R => (.O,1)::(.W,b)::corePack R

/-- A weighted right sweep: each interior word pays its local width,
and the terminal word gains it. Each deeper position uses four times
the previous width. Counts here are stored, not actual multiplicities. -/
def clockSweep (k : Nat) : List Nat → List Nat
  | [] => []
  | [b] => [b+k]
  | b::c::R => (b-k)::clockSweep (4*k) (c::R)

def ClockBudget (k : Nat) : List Nat → Prop
  | [] => False
  | [b] => b%2=1
  | b::c::R => b%2=1 ∧ k+1≤b ∧ ClockBudget (4*k) (c::R)

@[simp] theorem clockSweep_length (k : Nat) (xs : List Nat) :
    (clockSweep k xs).length=xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons b R ih =>
    cases R with
    | nil => rfl
    | cons c R => simp [clockSweep,ih]

theorem clockSweep_add (a b : Nat) (xs : List Nat) :
    clockSweep b (clockSweep a xs)=clockSweep (a+b) xs := by
  induction xs generalizing a b with
  | nil => rfl
  | cons c R ih =>
    cases R with
    | nil => simp [clockSweep,Nat.add_assoc]
    | cons d R =>
      have hn : clockSweep (4*a) (d::R) ≠ [] := by
        intro h
        have hL := clockSweep_length (4*a) (d::R)
        rw [h] at hL
        cases hL
      cases hR : clockSweep (4*a) (d::R) with
      | nil => exact (hn hR).elim
      | cons e S =>
        have ht := ih (4*a) (4*b)
        rw [hR] at ht
        change clockSweep b ((c-a)::clockSweep (4*a) (d::R))=_
        rw [hR]
        change (c-a-b)::clockSweep (4*b) (e::S)=(c-(a+b))::clockSweep (4*(a+b)) (d::R)
        rw [Nat.sub_sub,ht,Nat.mul_add]

theorem clockBudgetMono {a b : Nat} (h : a≤b) (xs : List Nat)
    (hb : ClockBudget b xs) : ClockBudget a xs := by
  induction xs generalizing a b with
  | nil => exact hb
  | cons c R ih =>
    cases R with
    | nil => exact hb
    | cons d R =>
      obtain ⟨hp,hc,hr⟩ := hb
      exact ⟨hp,by omega,ih (by omega) hr⟩

theorem clockBudgetSweep (a b : Nat) (xs : List Nat)
    (he : a%2=0) (hh : ClockBudget (a+b) xs) : ClockBudget b (clockSweep a xs) := by
  induction xs generalizing a b with
  | nil => exact hh
  | cons c R ih =>
    cases R with
    | nil =>
      change c%2=1 at hh
      change (c+a)%2=1
      omega
    | cons d R =>
      have hR : ClockBudget (4*a+4*b) (d::R) := by
        have h : ClockBudget (4*(a+b)) (d::R) := hh.2.2
        simpa [Nat.mul_add] using h
      have h2 := ih (4*a) (4*b) (by omega) hR
      cases hs : clockSweep (4*a) (d::R) with
      | nil =>
        have he' := clockSweep_length (4*a) (d::R)
        rw [hs] at he'
        cases he'
      | cons u S =>
        rw [hs] at h2
        change ClockBudget b ((c-a)::clockSweep (4*a) (d::R))
        rw [hs]
        obtain ⟨hp,hc,_⟩ := hh
        exact ⟨by omega,by omega,h2⟩

def coreCount : Nat → Nat
  | 0 => 53
  | k+1 => 4*coreCount k+57

theorem coreCount_formula (k : Nat) : coreCount k+19=72*4^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [coreCount,Nat.pow_succ]
    omega

private theorem corePlanOfBudgetAux : ∀ n b R, R.length=n → ClockBudget 4 (b::R) →
    ∃ d S, clockSweep 4 (b::R)=d::S ∧ CorePlan b (corePack R) (d+1) (corePack S) (coreCount n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b R hn h
    cases R with
    | nil =>
      change b%2=1 at h
      obtain ⟨x,hx⟩ : ∃ x, b=2*x+1 := ⟨b/2,by omega⟩
      subst b
      have hn0 : n=0 := hn.symm
      subst n
      refine ⟨2*x+5,[],rfl,?_⟩
      exact .last x
    | cons c R =>
      obtain ⟨hb,hge,hR⟩ := h
      have hlt : R.length<n := by simp at hn; omega
      obtain ⟨x,hx⟩ : ∃ x, b=2*x+5 := ⟨(b-5)/2,by omega⟩
      subst b
      have hb1 := clockBudgetMono (by decide : 4≤16) (c::R) hR
      obtain ⟨c1,R1,hs1,p1⟩ := ih R.length hlt c R rfl hb1
      have lr1 : R1.length=R.length := by
        have hh := clockSweep_length 4 (c::R)
        rw [hs1] at hh
        simpa using hh
      have hb2 := clockBudgetSweep 4 12 (c::R) (by decide) hR
      rw [hs1] at hb2
      obtain ⟨c2,R2,hs2,p2⟩ := ih R.length hlt c1 R1 lr1
        (clockBudgetMono (by decide : 4≤12) (c1::R1) hb2)
      have lr2 : R2.length=R.length := by
        have hh := clockSweep_length 4 (c1::R1)
        rw [hs2] at hh
        simpa [lr1] using hh
      have hb3 := clockBudgetSweep 4 8 (c1::R1) (by decide) hb2
      rw [hs2] at hb3
      obtain ⟨c3,R3,hs3,p3⟩ := ih R.length hlt c2 R2 lr2
        (clockBudgetMono (by decide : 4≤8) (c2::R2) hb3)
      have lr3 : R3.length=R.length := by
        have hh := clockSweep_length 4 (c2::R2)
        rw [hs3] at hh
        simpa [lr2] using hh
      have hb4 := clockBudgetSweep 4 4 (c2::R2) (by decide) hb3
      rw [hs3] at hb4
      obtain ⟨c4,R4,hs4,p4⟩ := ih R.length hlt c3 R3 lr3 hb4
      have hsum : clockSweep 16 (c::R)=c4::R4 := by
        calc
          _ = clockSweep 4 (clockSweep 4 (clockSweep 4 (clockSweep 4 (c::R)))) := by
            rw [clockSweep_add,clockSweep_add,clockSweep_add]
          _ = _ := by rw [hs1,hs2,hs3,hs4]
      refine ⟨2*x+1,c4::R4,?_ ,?_⟩
      · change ((2*x+5)-4)::clockSweep 16 (c::R)=(2*x+1)::c4::R4
        rw [hsum]
        congr 1 <;> omega
      · have hh : n=R.length+1 := hn.symm
        have hcount : 7+coreCount R.length+7+coreCount R.length+25+coreCount R.length
              +7+coreCount R.length+11=coreCount n := by
            rw [hh,coreCount]
            omega
        exact hcount ▸ CorePlan.more x p1 p2 p3 p4

/-- A checkable arithmetic box guarantees an exact compressed core plan. -/
theorem corePlanOfBudget (b : Nat) (R : List Nat) (h : ClockBudget 4 (b::R)) :
    ∃ d S, clockSweep 4 (b::R)=d::S ∧ CorePlan b (corePack R) (d+1) (corePack S) (coreCount R.length) :=
  corePlanOfBudgetAux R.length b R rfl h

#print axioms corePlanOfBudget
private theorem coreShieldQuiet (V : List (TokL × Nat)) {Q : List (TokL × Nat)} {n k : Nat}
    (hv : 3≤V.length) (h : CoreShield (V++Q) n k) : ClockQuiet Q n k := by
  intro i hi s hs
  obtain ⟨P,hp,hL⟩ := h i hi s hs
  have hp' : 0<P.length := by cases P <;> simp_all
  right
  constructor <;> intro ht
  all_goals
    have hl := congrArg List.length (hL.symm.trans ht)
    simp at hl
    omega

private theorem coreQuietJoin {Q : List (TokL × Nat)} {n k j : Nat}
    (a : ClockQuiet Q n k) (b : ClockQuiet Q (n+k) j) : ClockQuiet Q n (k+j) := by
  intro i hi s hs
  by_cases hk : i≤k
  · exact a i hk s hs
  · have hh : n+i=n+k+(i-k) := by omega
    exact b (i-k) (by omega) s (hh ▸ hs)

def fullClockCount (n : Nat) : Nat := 11+coreCount n+7+coreCount n+8

theorem fullClockCount_formula (n : Nat) : fullClockCount n+12=144*4^n := by
  unfold fullClockCount
  have h := coreCount_formula n
  omega

set_option maxHeartbeats 3000000 in
/-- Uniform recovery for any finite number of at least two extra right
word blocks, with even word multiplicities and the explicit geometric
budget. The protected E words are absent at every intervening boundary. -/
theorem arbitraryEvenClockConsumesX {n : Nat} (a b k : Nat)
    (R : List Nat) (T : List (TokL × Nat))
    (hR : ClockBudget 8 (b::R))
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,k)::T,
      (.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,b)::corePack R⟩) :
    ∃ d S, clockSweep 8 (b::R)=d::S ∧
      MacroAt (n+fullClockCount R.length) ⟨.mAR,(.O,0)::(.W,k+1)::T,
        (.O,0)::(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,d)::corePack S⟩ ∧
      ClockQuiet ((.W,k)::T) n (fullClockCount R.length) := by
  obtain ⟨d1,S1,hs1,p1⟩ := corePlanOfBudget b R (clockBudgetMono (by decide : 4≤8) _ hR)
  have hl1 : S1.length=R.length := by
    have he := clockSweep_length 4 (b::R)
    rw [hs1] at he
    simpa using he
  have hbd2 := clockBudgetSweep 4 4 (b::R) (by decide) hR
  rw [hs1] at hbd2
  obtain ⟨d2,S2,hs2,p2⟩ := corePlanOfBudget d1 S1 hbd2
  have hs : clockSweep 8 (b::R)=d2::S2 := by
    calc
      _ = clockSweep 4 (clockSweep 4 (b::R)) := by rw [clockSweep_add]
      _ = _ := by rw [hs1,hs2]
  obtain ⟨h0,_,q0⟩ := recoveryEnter a ((.W,k)::T) ((.W,b)::corePack R) h
  obtain ⟨h1,g1⟩ := p1.run (2*a+1) _ ((.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,k)::T) h0
  obtain ⟨h2,g2,_⟩ := coreTurn (a+1) d1 0 ((.Z,0)::(.O,0)::(.W,k)::T) (corePack S1) h1
  obtain ⟨h3,g3⟩ := p2.run (2*a) _ ((.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,k)::T) h2
  obtain ⟨h4,_,q4⟩ := recoveryLeave a d2 k T (corePack S2) h3
  have q1 := coreShieldQuiet [(.O,1),(.W,0),(.Z,0),(.O,0)] (by decide) g1
  have q2 := coreShieldQuiet [(.W,0),(.Z,0),(.O,0)] (by decide) g2
  have q3 := coreShieldQuiet [(.Z,0),(.W,0),(.Z,0),(.O,0)] (by decide) g3
  have qq1 := coreQuietJoin q0 q1
  have qq2 := coreQuietJoin qq1 (by simpa [Nat.add_assoc] using q2)
  have qq3 := coreQuietJoin qq2 (by simpa [Nat.add_assoc,hl1] using q3)
  have qq4 := coreQuietJoin qq3 (by simpa [Nat.add_assoc,hl1] using q4)
  exact ⟨d2,S2,hs,by simpa [fullClockCount,Nat.add_assoc,hl1] using h4,
    by simpa [fullClockCount,Nat.add_assoc,hl1] using qq4⟩

#print axioms arbitraryEvenClockConsumesX
/-- A compressed core for the shorter W1/Z1 input. It spends half the
usual right budget, and its recursive case calls two ordinary cores. -/
inductive ShortCorePlan : Nat → List (TokR × Nat) → Nat → List (TokR × Nat) → Nat → Prop
  | last (b : Nat) : ShortCorePlan (2*b+1) [] (2*b+4) [] 23
  | more (b : Nat) {c c1 c2 n1 n2 : Nat} {R R1 R2 : List (TokR × Nat)}
      (p1 : CorePlan c R (c1+1) R1 n1) (p2 : CorePlan c1 R1 (c2+1) R2 n2) :
      ShortCorePlan (2*b+3) ((.O,1)::(.W,c)::R) (2*b+2) ((.O,1)::(.W,c2)::R2)
        (7+n1+7+n2+11)

theorem ShortCorePlan.run {b d j : Nat} {R S : List (TokR × Nat)}
    (p : ShortCorePlan b R d S j) (a n : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,a)::T,
      (.O,0)::(.Z,0)::(.O,0)::(.W,b)::R⟩) :
    MacroAt (n+j) ⟨.mBR,(.O,1)::(.W,a+1)::T,(.W,d)::S⟩ ∧ CoreShield T n j ∧ CoreNoEThree n j := by
  cases p with
  | last b => exact shortLast a b T h
  | @more b c c1 c2 n1 n2 R R1 R2 p1 p2 =>
    obtain ⟨h0,g0,e0⟩ := shortEnter a b T ((.W,c)::R) h
    obtain ⟨h1,g1,e1⟩ := p1.runWithNoEThree (2*b+1) _ ((.O,1)::(.W,0)::(.Z,0)::(.W,a)::T) h0
    obtain ⟨h2,g2,e2⟩ := coreTurn (b+1) c1 0 ((.Z,0)::(.W,a)::T) R1 h1
    obtain ⟨h3,g3,e3⟩ := p2.runWithNoEThree (2*b) _ ((.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T) h2
    obtain ⟨h4,g4,e4⟩ := coreLeave a b c2 T R2 h3
    have gg1 := coreShieldJoin g0 (coreShieldWeaken [(.O,1),(.W,0),(.Z,0),(.W,a)] g1)
    have gg2 := coreShieldJoin gg1 (by simpa [Nat.add_assoc] using coreShieldWeaken [(.W,0),(.Z,0),(.W,a)] g2)
    have gg3 := coreShieldJoin gg2 (by simpa [Nat.add_assoc] using coreShieldWeaken [(.Z,0),(.W,0),(.Z,0),(.W,a)] g3)
    have gg4 := coreShieldJoin gg3 (by simpa [Nat.add_assoc] using g4)
    have ee1 := coreNoEThreeJoin e0 e1
    have ee2 := coreNoEThreeJoin ee1 (by simpa [Nat.add_assoc] using e2)
    have ee3 := coreNoEThreeJoin ee2 (by simpa [Nat.add_assoc] using e3)
    have ee4 := coreNoEThreeJoin ee3 (by simpa [Nat.add_assoc] using e4)
    exact ⟨by simpa [Nat.add_assoc] using h4,by simpa [Nat.add_assoc] using gg4,
      by simpa [Nat.add_assoc] using ee4⟩

#print axioms ShortCorePlan.run

def shortCount : Nat → Nat
  | 0 => 23
  | n+1 => 7+coreCount n+7+coreCount n+11

theorem shortCount_formula (n : Nat) : shortCount n+13=36*4^n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [shortCount,Nat.pow_succ]
    have h := coreCount_formula n
    omega

theorem shortCorePlanOfBudget (b : Nat) (R : List Nat) (h : ClockBudget 2 (b::R)) :
    ∃ d S, clockSweep 2 (b::R)=d::S ∧ ShortCorePlan b (corePack R) (d+1) (corePack S) (shortCount R.length) := by
  cases R with
  | nil =>
    change b%2=1 at h
    obtain ⟨x,hx⟩ : ∃ x, b=2*x+1 := ⟨b/2,by omega⟩
    subst b
    exact ⟨2*x+3,[],rfl,.last x⟩
  | cons c R =>
    obtain ⟨hb,hge,hR⟩ := h
    obtain ⟨x,hx⟩ : ∃ x, b=2*x+3 := ⟨(b-3)/2,by omega⟩
    subst b
    obtain ⟨c1,R1,hs1,p1⟩ := corePlanOfBudget c R (clockBudgetMono (by decide : 4≤8) _ hR)
    have hr1 : R1.length=R.length := by
      have hh := clockSweep_length 4 (c::R)
      rw [hs1] at hh
      simpa using hh
    have hb2 := clockBudgetSweep 4 4 (c::R) (by decide) hR
    rw [hs1] at hb2
    obtain ⟨c2,R2,hs2,p2⟩ := corePlanOfBudget c1 R1 hb2
    have hs : clockSweep 8 (c::R)=c2::R2 := by
      calc
        _ = clockSweep 4 (clockSweep 4 (c::R)) := by rw [clockSweep_add]
        _ = _ := by rw [hs1,hs2]
    refine ⟨2*x+1,c2::R2,?_,?_⟩
    · change ((2*x+3)-2)::clockSweep 8 (c::R)=_
      rw [hs]
      congr 1 <;> omega
    · rw [hr1] at p2
      exact .more x p1 p2

#print axioms shortCorePlanOfBudget
