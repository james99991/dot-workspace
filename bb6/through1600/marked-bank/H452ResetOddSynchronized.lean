import H452ResetShared17Odd
import H452ResetOddRelayFold

namespace BB6.H452
set_option maxHeartbeats 1500000

def resetNarrowPrivate (L : List (TokL × Nat)) :=
  (.O,1)::(.W,2)::(.Z,0)::L

def resetWidePrivate (u : Nat) (L : List (TokL × Nat)) :=
  (.O,1)::(.W,0)::(.Z,0)::(.W,2*u+1)::(.O,1)::(.W,0)::(.Z,0)::L

def resetOddSynchronized (p : Nat) (W : List Nat) (L : List (TokL × Nat)) : Config :=
  let Z := resetOddRelayWrite p L W
  ⟨.mAR,(.O,0)::(.W,2*Z.1+2)::Z.2,[]⟩

/-- Two distinct reset arms share the same transfer under the same
right word and bank. Their differing left suffixes remain opaque. -/
theorem h452ResetBranchesUseSameOddCarrier {n m : Nat} (p u b : Nat)
    (L M : List (TokL × Nat)) (W : List Nat)
    (N : MacroAt n
      ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::L,
        (.Z,0)::(.W,2*p+2)::(.O,1)::(.W,2*b+1)::resetOddRelayFeed W⟩)
    (B : MacroAt m
      ⟨.mFL,(.O,2)::(.W,2*u+2)::(.O,1)::(.W,0)::(.Z,0)::M,
        (.Z,0)::(.W,2*p+2)::(.O,1)::(.W,2*b+1)::resetOddRelayFeed W⟩) :
    MacroAt (n+17+7*(b::W).length) (resetOddSynchronized p (b::W) (resetNarrowPrivate L)) ∧
    MacroAt (m+17+7*(b::W).length) (resetOddSynchronized p (b::W) (resetWidePrivate u M)) := by
  have P := h452ResetNarrowShared17Odd p L ((.W,2*b+1)::resetOddRelayFeed W) N
  have Q := h452ResetWideShared17Odd p u M ((.W,2*b+1)::resetOddRelayFeed W) B
  exact ⟨h452ResetOddRelayFold p (resetNarrowPrivate L) (b::W) P,
    h452ResetOddRelayFold p (resetWidePrivate u M) (b::W) Q⟩

#print axioms h452ResetBranchesUseSameOddCarrier
end BB6.H452
