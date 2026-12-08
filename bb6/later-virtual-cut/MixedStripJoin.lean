import MixedStripPlan
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452TurnStackCons (U : List Nat) (T : List (TokL × Nat))
    (P : ∀ a∈U, 1≤a) :
    (.Z,1)::h452PostBandTurnStack U T =
      (U.map (fun v => v-1)).foldr (fun q U => (.Z,1)::(.W,2*q+5)::U) ((.Z,1)::T) := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    have G := P a (by simp)
    have E : 2*a+3=2*(a-1)+5 := by omega
    have Q : ∀ a∈U, 1≤a := fun a ha=>P a (by simp [ha])
    simp only [h452PostBandTurnStack,List.foldr_cons,List.map_cons,E]
    exact congrArg (fun L => (.Z,1)::(.W,2*(a-1)+5)::L) (ih Q)

theorem bH452NormalizeRepairedPreDonorThrough366 {n : Nat}
    (j p z : Nat) (U R : List Nat) (L : 366≤U.length) (LR : R.length=351)
    (B : dTwoFloorDepositBudget 536870912 R)
    (Shape : U.take 350=(R.reverse.drop 1).map (fun v => (v-3)/2))
    (H0 : 4^13≤U[350]'(by omega)+1)
    (H1 : ∀ i (I : i<U.length), 351≤i → i≤363 → 4^12≤U[i]+1)
    (H2 : ∀ i (I : i<U.length), 364≤i → i<366 → 1≤U[i])
    (Scale : 2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6)
    (Zed : z=h452StripControl1+1)
    (H : MacroAt n ⟨.mEL,(.O,1)::(.W,228751602*4^353-3)::(.O,0)::(.W,2*z+2)::(.Z,1)::
        h452PostBandTurnStack U [(.W,1),(.O,1)],
        [(.W,1),(.O,1),(.W,2*p+1),(.O,1),(.W,9)]⟩) :
    let W := (U.take 366).map (fun v => v-1)
    let (a',b',R,t) := h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]
    MacroAt (n+4+t) ⟨.mBR,h452NormalizeStripLeft a' b' []
      ((.Z,1)::h452PostBandTurnStack (U.drop 366) [(.W,1),(.O,1)]),oddRelayFeed R⟩ := by
  obtain ⟨LW,Pos,Pay⟩ := h452StripPlanPowers U R L LR B Shape H0 H1 H2
  have P : ∀ a∈U.take 366, 1≤a := by
    intro a ha
    obtain ⟨i,I,Ia⟩ := List.mem_iff_getElem.mp ha
    have IL : i<366 := by simp only [List.length_take,Nat.min_eq_left L] at I; exact I
    have IU : i<U.length := by omega
    exact Ia ▸ (by simpa only [List.getElem_take] using Pos i IU IL)
  let W := (U.take 366).map (fun v => v-1)
  let T := h452PostBandTurnStack (U.drop 366) [(.W,1),(.O,1)]
  have Form : (.Z,1)::h452PostBandTurnStack U [(.W,1),(.O,1)] =
      W.foldr (fun q U => (.Z,1)::(.W,2*q+5)::U) ((.Z,1)::T) := by
    have E : h452PostBandTurnStack U [(.W,1),(.O,1)]=h452PostBandTurnStack (U.take 366) T := by
      have C := congrArg (fun V => h452PostBandTurnStack V [(.W,1),(.O,1)]) (List.take_append_drop 366 U)
      simpa only [h452PostBandTurnStack,List.foldr_append,T] using C.symm
    rw [E]
    exact h452TurnStackCons _ _ P
  have Z0 : 2*z+2=2*h452StripControl1+4 := by rw [Zed]; omega
  rw [Z0,Form] at H
  exact bH452PreDonorThrough366 j h452StripControl1 p W [] ((.Z,1)::T) LW Scale Pay
    (by simpa only [List.append_nil] using H)

#print axioms bH452NormalizeRepairedPreDonorThrough366
end BB6.H452
