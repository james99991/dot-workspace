import H452LateCanonicalEntryLiteral
import ShallowD2Core
import H452LateCanonicalNarrow
namespace BB6.H452
set_option maxHeartbeats 1500000

/-- After the prepared fifth-repair donor, two singleton tall cores
and a two-width short core reach the old canonical frame. -/
theorem h452LateCanonicalEntry58 {n : Nat} (a b c p : Nat) (L : List (TokL × Nat))
    (H0 : MacroAt n
      ⟨.mEL,(.O,2)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L,
        [(.W,1),(.O,1),(.W,2*p+5),(.O,1),(.W,9)]⟩) :
    MacroAt (n+292)
      ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::L,
        oddRelayFeed [2*p+1,25]⟩ := by
  let T0 : List (TokL × Nat) :=
    (.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L
  let T1 : List (TokL × Nat) :=
    (.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::L
  let T2 : List (TokL × Nat) := (.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::L
  have H1 := h452LateCanonicalEntryLit0 a b c p L H0
  have H2 := bBuriedFloorTallCore (2*p+3) 9 [] T0 (by change 9%2=1; decide) H1
  have H3 := h452LateCanonicalEntryLit1 a b c p L H2
  have H4 := bBuriedFloorTallCore (2*p+2) 13 [] T1 (by change 13%2=1; decide) H3
  have H5 := h452LateCanonicalEntryLit2 a b c p L H4
  have Q : ClockBudget 2 [2*p+3,17] := by
    change (2*p+3)%2=1 ∧ 3≤2*p+3 ∧ 17%2=1
    omega
  have H6 := bBuriedFloorShortCore (2*a+3) (2*p+3) [17] T2 Q H5
  have H7 := h452LateCanonicalEntryLit3 a b c p L H6
  simpa only [List.length_nil,List.length_cons,coreCount,shortCount,Nat.reduceAdd,Nat.reduceMul,
    Nat.add_assoc,oddRelayFeed,corePack] using H7

#print axioms h452LateCanonicalEntry58
end BB6.H452
