import MixedStripMark
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- At the verified normalization boundary, the word that drives the
next marked descent is fixed independently of the rest of the tape. -/
theorem h452LaterStripGoalWithMarkedWord {j n : Nat} (H : H452LaterStripGoal j n) :
    ∃ (t p : Nat) (U R : List Nat), n≤t ∧ U.length=j+366 ∧
      2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6 ∧
      let W := (U.take 366).map (fun v => v-1)
      let (a',b',R0,dt) := h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]
      R=R0 ∧ (∃ (I : 360<R.length), R[360]'I=170784408*4^347-25) ∧
      MacroAt (t+4+dt) ⟨.mBR,h452NormalizeStripLeft a' b' []
        ((.Z,1)::h452PostBandTurnStack (U.drop 366) [(.W,1),(.O,1)]),oddRelayFeed R⟩ := by
  obtain ⟨t,p,U,Time,LU,Mark,Scale,Found⟩ := H
  let W := (U.take 366).map (fun v => v-1)
  have LW : W.length=366 := by simp [W]; omega
  have I : 3<U.length := by omega
  have EW : (h452StripControl1::W)[4]'(by simp only [List.length_cons]; omega)=152501068*4^347-15 := by
    simp only [List.getElem_cons_succ,W,List.getElem_map,List.getElem_take]
    rw [List.getElem?_eq_getElem I,Option.getD_some] at Mark
    rw [Mark]
  obtain ⟨R,RE,J,At⟩ := h452StripRail360 h452StripControl0 h452StripControl1 p W LW EW
  refine ⟨t,p,U,R,Time,LU,Scale,?_⟩
  cases E : h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9] with
  | mk aa T =>
    rcases T with ⟨bb,S,dt⟩
    change (let (a',b',R0,dt) := h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]
      MacroAt (t+4+dt) ⟨.mBR,h452NormalizeStripLeft a' b' []
        ((.Z,1)::h452PostBandTurnStack (U.drop 366) [(.W,1),(.O,1)]),oddRelayFeed R0⟩) at Found
    simp only [E] at Found RE
    change R=S at RE
    simp only [show (U.take 366).map (fun v => v-1)=W from rfl,E]
    exact ⟨RE,⟨J,At⟩,by simpa only [RE] using Found⟩

#print axioms h452LaterStripGoalWithMarkedWord
end BB6.H452
