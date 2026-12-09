import H452NextGapJoin
import H452NextUpperSweep
import H452NextElevenVector
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

/-- An exact machine configuration at the entrance of the long gap.
The clock budget for R is deliberately not part of this claim. -/
theorem bH452GapEntryAfterUpper {Pay : List Nat → Prop} {Carry : (List (TokL × Nat)) → Nat → Prop} (n j x : Nat) (At : H452ElevenGoal n j x Pay Carry) :
    let Q : Nat := 4^(j+360)
    let N := 1024*Q
    let J := h452FirstALongJ
    let C := 224*N-1577056
    let D := 448*Q+2*x-14522+1
    let E := 1024*N-h452UpperEDebt
    let z := (61*N-383604-J)/3
    let K := D-5-2*(N-8700)-2*z
    let M := E-4*C-16*J-168
    ∃ (t h i F v17 : Nat) (W R : List Nat) (L : List (TokL × Nat)), n≤t ∧
      W.length=343 ∧ R.length=348 ∧ Pay (((i::W).reverse.map (fun v => 2*v+3))++[2*h+5]) ∧
      (K%2=0 ∧ M%2=0 ∧ F%2=0 ∧ 102*N-168≤M) ∧
      3*K+521*N/4=3*(1216*Q+2*x-1)+2*J+775833 ∧
      R=(((i::W).reverse.map (fun v => 2*v+3))++
        [2*h+5,K-5,M-41,F+16*C+64*J+831]) ∧ H452GapLeftShape L ∧ Carry L (2*v17+768739690) ∧
      MacroAt (t+(64512*N-576*J-454189980)+3795)
        ⟨.mBR,L,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*v17+768739690)::corePack R⟩ := by
  intro Q N J C D E z K M
  obtain ⟨t,h,i,F,W,U,Tm,WL,Wire,K0,M0,F0,Kbal,Credits,Ret⟩ := bH452AfterElevenFromUpper n j x At
  rcases List.eq_nil_or_concat W with WW | ⟨V,v,WW⟩
  · simp [WW] at WL
  rw [List.concat_eq_append] at WW
  rcases List.eq_nil_or_concat V with VV | ⟨W0,u,VV⟩
  · simp [WW,VV] at WL
  rw [List.concat_eq_append] at VV
  have E0 : W=W0++[u,v] := by simp [WW,VV,List.append_assoc]
  have L0 : W0.length=343 := by simp [E0] at WL; omega
  rw [E0] at Ret Wire
  have Wpay : Pay (((i::W0).reverse.map (fun v => 2*v+3))++[2*h+5]) := by simpa [List.append_assoc] using Wire
  let R0 : List (TokR × Nat) :=
    [(.O,1),(.W,K-5),(.O,1),(.W,M-41),(.O,1),(.W,F+16*C+64*J+831)]
  change (let (a,c,R) := h452NormalizeElevenWrite i (h+2) (W0++[u,v]) R0
    H452GapLeftShape ((.O,0)::(.W,2*a+2)::U) ∧ H452GapRightHead (2*c+2) ∧ Carry ((.O,0)::(.W,2*a+2)::U) (2*c+2) ∧
    MacroAt _ ⟨.mBR,(.O,0)::(.W,2*a+2)::U,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*c+2)::R⟩) at Ret
  rw [h452NormalizeElevenWriteVector] at Ret
  simp only at Ret
  obtain ⟨Left,⟨v17,H17⟩,Payload,In⟩ := Ret
  let R := ((i::W0).reverse.map (fun v => 2*v+3))++[2*h+5,K-5,M-41,F+16*C+64*J+831]
  have Lr : R.length=348 := by simp [R,L0]
  have Eq : corePack (((i::W0).reverse.map (fun v => 2*v+3))++[2*(h+2)+1])++R0=corePack R := by
    dsimp only [R,R0]
    rw [show 2*(h+2)+1=2*h+5 by omega]
    let P := (i::W0).reverse.map (fun v => 2*v+3)
    let T0 := [K-5,M-41,F+16*C+64*J+831]
    change corePack (P++[2*h+5])++corePack T0=corePack (P++(2*h+5)::T0)
    rw [←h452GapCorePackAppend,List.append_assoc]
    rfl
  have Eq0 : 2*(u+1)+2=2*v17+768739690 := H17
  rw [Eq,Eq0] at In
  rw [Eq0] at Payload
  exact ⟨t,h,i,F,v17,W0,R,_,Tm,L0,Lr,Wpay,Credits,Kbal,rfl,Left,Payload,In⟩

theorem bH452RunFromGapEntry {n v17 : Nat} (R : List Nat) (L : List (TokL × Nat))
    (N : R≠[]) (B : ClockBudget 3074958752 R) (S : H452GapLeftShape L)
    (At : MacroAt n ⟨.mBR,L,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*v17+768739690)::corePack R⟩) :
    ∃ (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 : Nat) (T : List (TokL × Nat)),
      MacroAt (n+(13837314384*4^R.length+57))
        ⟨.mBR,(.O,2)::(.W,2*v14+2)::(.Z,0)::(.W,2*v15+1)::(.O,0)::(.W,2*v16)::T,
         (.O,0)::(.Z,0)::(.O,0)::(.W,2*v13+1)::corePack
           ([2*v12+1,2*v11+1,2*v10+1,2*v9+1,2*v8+1,2*v7+1,2*v6+1,2*v5+1,2*v4+1,2*v3+1,
            2*v2+1,2*v1+1,2*v0+1,2*v17+1]++clockSweep 3074958752 R)⟩ := by
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,T,rfl⟩ := S
  refine ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,T,?_⟩
  exact bH452NormalizeElevenEndThroughTallShort v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 T R N B At

#print axioms bH452GapEntryAfterUpper
#print axioms bH452RunFromGapEntry
end BB6.H452
