import H452EarlyPostW10Literal
import ShallowD2Core
namespace BB6.H452
set_option maxHeartbeats 1500000

/-- Deeper stored widths after the 19-call short-core transfer. -/
def earlyPostW10Old (p : Nat) (R : List Nat) : List Nat :=
  match R with
  | [] => [2*p+9]
  | h::T => (2*p-7)::clockSweep 32 (h::T)

private theorem earlyPostW10ShortSweep (a p : Nat) (R : List Nat)
    (H : R≠[] → 4≤p ∧ ClockBudget 32 R) :
    ClockBudget 2 ((2*a+3)::(2*p+1)::R) ∧
      clockSweep 2 ((2*a+3)::(2*p+1)::R) = (2*a+1)::earlyPostW10Old p R := by
  cases R with
  | nil =>
    constructor
    · change (2*a+3)%2=1 ∧ 3≤2*a+3 ∧ (2*p+1)%2=1
      omega
    · rfl
  | cons h R =>
    obtain ⟨P,B⟩ := H (by simp)
    constructor
    · exact ⟨by omega,by omega,by omega,by omega,B⟩
    · change (2*a+3-2)::(2*p+1-8)::clockSweep 32 (h::R) = _
      rw [show 2*a+3-2=2*a+1 by omega,show 2*p+1-8=2*p-7 by omega]
      rfl

theorem h452EarlyPostW10Paid19 {n : Nat} (a b p : Nat)
    (L : List (TokL × Nat)) (R : List Nat)
    (B : R≠[] → 4≤p ∧ ClockBudget 32 R)
    (H0 : MacroAt n
      ⟨.mBR,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,2*b+2)::L,(.W,2*p+2)::corePack R⟩) :
    MacroAt (n+144*4^R.length+5)
      ⟨.mBR,(.O,1)::(.W,2*b+1)::L,(.W,2*a+2)::corePack (earlyPostW10Old p R)⟩ := by
  have H1 := h452EarlyPostW10BeforeShort a b p L (corePack R) H0
  obtain ⟨B',E⟩ := earlyPostW10ShortSweep a p R B
  have H2 := bBuriedFloorShortCore (2*b) (2*a+3) ((2*p+1)::R) L B' H1
  rw [E] at H2
  have C := shortCount_formula (R.length+1)
  simp only [Nat.pow_succ] at C
  have D : n+18+shortCount ((2*p+1)::R).length=n+144*4^R.length+5 := by
    simp only [List.length_cons]
    omega
  rw [D] at H2
  exact H2

def earlyElevenLeft (W : List Nat) (L : List (TokL × Nat)) : List (TokL × Nat) :=
  W.foldr (fun b T => (.Z,0)::(.W,0)::(.Z,0)::(.W,2*b)::T) L

def earlyElevenFinish (a p : Nat) (R : List (TokR × Nat)) :
    List Nat → Nat × Nat × List (TokR × Nat)
  | [] => (a,p,R)
  | b::W => earlyElevenFinish b a ((.O,1)::(.W,2*p+1)::R) W

/-- No deep budget is read by this finite fold: the initial live
head fits the shape, and each new deposit supplies the next live head. -/
theorem h452EarlyPostW10ElevenFold {n : Nat} (a p : Nat) (W : List Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (H : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+1)::earlyElevenLeft W L,(.W,2*p+2)::R⟩) :
    let T := earlyElevenFinish a p R W
    MacroAt (n+11*W.length) ⟨.mBR,(.O,1)::(.W,2*T.1+1)::L,(.W,2*T.2.1+2)::T.2.2⟩ := by
  induction W generalizing n a p R with
  | nil => simpa [earlyElevenFinish,earlyElevenLeft] using H
  | cons b W ih =>
    have H1 := h452EarlyPostW10Eleven a b p (earlyElevenLeft W L) R H
    have H2 := ih b a ((.O,1)::(.W,2*p+1)::R) H1
    simpa only [earlyElevenFinish,List.length_cons,Nat.mul_succ,Nat.add_assoc,
      show 11+11*W.length=11*W.length+11 by omega] using H2

#print axioms h452EarlyPostW10Paid19
#print axioms h452EarlyPostW10ElevenFold
end BB6.H452
