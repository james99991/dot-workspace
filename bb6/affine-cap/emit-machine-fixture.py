"""Generate the actual F-four right tape and quantitative two-rail fixture."""
import json,sys
d=json.load(open(sys.argv[1]))
xs=list(map(int,d['storedWidths']))
u=6*4**817
fuel=int(d['leftHalf'])
assert len(xs)==821 and [int(r[2]) for r in d['limits']]==[u,16*u]
r0,r1=xs[817]-556*u,xs[819]-556*16*u
assert 0<r0<=u and 0<r1<=16*u and fuel>=556
print("""import H452AffineClockBudget
namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
""")
defs=dict(fixtureHead0=xs[0],fixtureHead1=xs[1],fixtureRate=u,
          fixtureRem0=r0,fixtureRem1=r1,fixtureMid=xs[818],fixtureLast=xs[820],fixtureFuel=fuel)
for f,v in defs.items():
    print(f"def {f} : Nat := {v}")
print("def fixturePrefixTail : List Nat := ["+",".join(map(str,xs[2:817]))+"]")
print("""def fixturePrefix := fixtureHead0 :: fixtureHead1 :: fixturePrefixTail
def fixtureEnd (z : Nat) : List Nat :=
    [fixtureRate*z+fixtureRem0, fixtureMid,
     16*fixtureRate*(1112-z)+fixtureRem1, fixtureLast]
def fixturePeriods (z : Nat) := min z (1112-z)

private theorem fixtureRateExact : 4^fixturePrefix.length * 6 = fixtureRate := by decide +kernel
private theorem fixturePeakPrefix : ClockBudget (6*556) (fixturePrefix++[1]) := by
  apply checkClockBudgetAgedSound
  decide +kernel

/-- On this prepared family the exact F-four payment cap is a tent.
The member z=556 is the original unperturbed counted-model fixture. -/
theorem h452RealF4Cap (z : Nat) :
    ClockBudget (6*fixturePeriods z) (fixturePrefix++fixtureEnd z) ∧
    ∀ m, ClockBudget (6*m) (fixturePrefix++fixtureEnd z) → m≤fixturePeriods z := by
  have B := fFourOpposedSuffix fixtureRate 556 z fixtureRem0 fixtureMid fixtureRem1 fixtureLast
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change ClockBudget (fixtureRate*fixturePeriods z) (fixtureEnd z) ∧
    (∀ m, ClockBudget (fixtureRate*m) (fixtureEnd z) → m≤fixturePeriods z) at B
  have J : fixturePeriods z ≤ 556 := by unfold fixturePeriods; omega
  constructor
  · apply (fFourClockBudgetAppend fixturePrefix (fixtureEnd z) _ (by simp [fixtureEnd])).mpr
    refine ⟨clockBudgetMono (Nat.mul_le_mul_left _ J) _ fixturePeakPrefix,?_⟩
    rw [←Nat.mul_assoc,fixtureRateExact]
    exact B.1
  · intro m H
    have H' := ((fFourClockBudgetAppend fixturePrefix (fixtureEnd z) _ (by simp [fixtureEnd])).mp H).2
    rw [←Nat.mul_assoc,fixtureRateExact] at H'
    exact B.2 m H'

/-- Conditional actual H452 machine jump. No ancestry of the prepared
parameterized tapes is claimed. -/
theorem h452RealF4Jump (n z : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*fixtureFuel)::T,
       (.Z,0)::(.O,0)::(.W,fixtureHead0)::corePack (fixtureHead1::(fixturePrefixTail++fixtureEnd z))⟩) :
    ∃ d e S, clockSweep (6*fixturePeriods z) (fixturePrefix++fixtureEnd z) = d::e::S ∧
      MacroAt (n+fixturePeriods z * fFourCount (fixturePrefixTail++fixtureEnd z).length)
        ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*(fixtureFuel-fixturePeriods z))::T,
          (.Z,0)::(.O,0)::(.W,d)::corePack (e::S)⟩ ∧
      CoreNoEThree n (fixturePeriods z * fFourCount (fixturePrefixTail++fixtureEnd z).length) := by
  let j := fixturePeriods z
  have J : j≤556 := by unfold j fixturePeriods; omega
  have F : 556≤fixtureFuel := by decide +kernel
  have Eq : 2*fixtureFuel = 2*(fixtureFuel-j)+2*j := by omega
  rw [Eq] at h
  obtain ⟨d,e,S,D,H,K⟩ :=
    fFourRepeat j (fixtureFuel-j) fixtureHead0 fixtureHead1 (fixturePrefixTail++fixtureEnd z) T
      (h452RealF4Cap z).1 h
  exact ⟨d,e,S,D,H,K⟩

""")
print("theorem h452RealF4Nominal : fixtureEnd 556 = ["+",".join(map(str,xs[817:]))+"] := by decide +kernel")
print("""/-- On the phase-changing rail, the next tall B price is payable
exactly on the positive side of the tied F-four cap. The target slot
is the first variable rail (right stored index 817). -/
theorem h452RealF4RailBoundary (z : Nat) :
    4*4^817+1 ≤ fixtureRate*z+fixtureRem0-fixtureRate*fixturePeriods z ↔ 556 < z := by
  let price := 4*4^817+1
  have P₀ : fixtureRem0 < price := by decide +kernel
  have P₁ : price ≤ fixtureRate := by decide +kernel
  change price ≤ fixtureRate*z+fixtureRem0-fixtureRate*fixturePeriods z ↔ 556 < z
  constructor
  · intro H
    by_cases C : z≤556
    · have E : fixturePeriods z=z := by unfold fixturePeriods; omega
      rw [E,Nat.add_sub_cancel_left] at H
      omega
    · omega
  · intro Z
    have X : fixturePeriods z+1≤z := by unfold fixturePeriods; omega
    have Q := Nat.mul_le_mul_left fixtureRate X
    rw [Nat.mul_add,Nat.mul_one] at Q
    omega
/-- The arithmetic rail really occurs in the post-loop right tape. -/
theorem h452RealF4OutputRail (z : Nat) :
    ((clockSweep (6*fixturePeriods z) (fixturePrefix++fixtureEnd z)).drop
      fixturePrefix.length).head? =
      some (fixtureRate*z+fixtureRem0-fixtureRate*fixturePeriods z) := by
  rw [fFourSweepDrop fixturePrefix (fixtureEnd z) _ (by simp [fixtureEnd]),
    ←Nat.mul_assoc,fixtureRateExact]
  rfl

/-- The connector is one literal step; it prepends separators and
preserves the counted right rails entering the tall B configuration. -/
theorem h452F4ExitToTallB {t p d e : Nat} (S : List Nat) (T : List (TokL × Nat))
    (h : MacroAt t ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p)::T,
       (.Z,0)::(.O,0)::(.W,d)::corePack (e::S)⟩) :
    MacroAt (t+1) ⟨.mBR,(.O,2)::(.W,2)::(.Z,0)::(.W,2*p)::T,
       (.O,0)::(.Z,0)::(.O,0)::(.W,d)::corePack (e::S)⟩ :=
  .next h (by core_step)

private theorem fixturePeakPrefixNextB : ClockBudget (6*556+4) (fixturePrefix++[1]) := by
  apply checkClockBudgetAgedSound
  decide +kernel

/-- Abstract the prefix and all residue constants so the kernel
does not unfold the 817-wide tape in arithmetic proof terms. -/
private theorem abstractNextBGuard (pre : List Nat) (u v r0 mid r1 last z : Nat)
    (PU : 4^pre.length*6=u) (PV : 4^pre.length*4=v)
    (peak : ClockBudget (6*556+4) (pre++[1]))
    (E1 : 16*v+1≤r1) (M : 4*(u*556+v)+1≤mid)
    (P₁ : v+1≤u) (P₀ : r0<v+1)
    (leftBudget : ClockBudget (6*min z (1112-z))
      (pre++[u*z+r0,mid,16*u*(1112-z)+r1,last])) :
    ClockBudget 4 (clockSweep (6*min z (1112-z))
      (pre++[u*z+r0,mid,16*u*(1112-z)+r1,last])) ↔ 556 < z := by
  let tail := [u*z+r0,mid,16*u*(1112-z)+r1,last]
  let j := min z (1112-z)
  have K : 4^pre.length*(6*j+4) = u*j+v := by
    rw [Nat.mul_add,←Nat.mul_assoc,PU,PV]
  have F : ClockBudget (6*j) (pre++tail) := leftBudget
  rw [h452ClockBudgetSweepIffAdd _ _ _ (by omega) F]
  rw [fFourClockBudgetAppend pre tail _ (by simp [tail]),K]
  constructor
  · intro H
    have H0 : u*j+v+1 ≤ u*z+r0 := H.2.2.1
    by_cases C : z≤556
    · have J : j=z := by unfold j; omega
      rw [J] at H0
      omega
    · omega
  · intro C
    have JL : j≤556 := by unfold j; omega
    have JR : j≤1112-z := Nat.min_le_right _ _
    have JS : j+1≤z := by unfold j; omega
    refine ⟨clockBudgetMono (by omega : 6*j+4≤6*556+4) _ peak,?_⟩
    -- Reuse the already checked parity for exactly this tape.
    have P := (fFourClockBudgetAppend pre tail _ (by simp [tail])).mp F
    rw [←Nat.mul_assoc,PU] at P
    have H0 : u*j+v+1 ≤ u*z+r0 := by
      have D := Nat.mul_le_mul_left u JS
      rw [Nat.mul_add,Nat.mul_one] at D
      omega
    have Hm : 4*(u*j+v)+1 ≤ mid := by
      have D := Nat.mul_le_mul_left u JL
      omega
    have H1 : 4*(4*(u*j+v))+1 ≤ 16*u*(1112-z)+r1 := by
      have D := Nat.mul_le_mul_left (16*u) JR
      have N : 4*(4*(u*j+v))=16*u*j+16*v := by
        rw [show 4*(4*(u*j+v))=16*(u*j+v) by rw [←Nat.mul_assoc],
          Nat.mul_add,←Nat.mul_assoc]
      rw [N]
      omega
    exact ⟨P.2.1,H0,P.2.2.2.1,Hm,P.2.2.2.2.2.1,H1,P.2.2.2.2.2.2.2⟩

private def fixtureBRate := 4*4^817
private theorem fixtureBRateExact : 4^fixturePrefix.length*4=fixtureBRate := by decide +kernel
private theorem fixtureBRem1 : 16*fixtureBRate+1≤fixtureRem1 := by decide +kernel
private theorem fixtureBMid : 4*(fixtureRate*556+fixtureBRate)+1≤fixtureMid := by decide +kernel
private theorem fixtureBRateBelowF : fixtureBRate+1≤fixtureRate := by decide +kernel
private theorem fixtureBRem0 : fixtureRem0<fixtureBRate+1 := by decide +kernel

theorem h452RealF4NextBGuard (z : Nat) :
    ClockBudget 4 (clockSweep (6*fixturePeriods z) (fixturePrefix++fixtureEnd z)) ↔ 556 < z :=
  abstractNextBGuard fixturePrefix fixtureRate fixtureBRate fixtureRem0 fixtureMid fixtureRem1 fixtureLast z
    fixtureRateExact fixtureBRateExact fixturePeakPrefixNextB fixtureBRem1 fixtureBMid
    fixtureBRateBelowF fixtureBRem0 (h452RealF4Cap z).1

/-- A one-rail repair is sufficient; its exact boundary follows from
the same summed debit, with the original parity explicitly preserved. -/
private theorem abstractNextBRepair (pre : List Nat) (u v r0 mid r1 last z add : Nat)
    (PU : 4^pre.length*6=u) (PV : 4^pre.length*4=v)
    (peak : ClockBudget (6*556+4) (pre++[1]))
    (E1 : 16*v+1≤r1) (M : 4*(u*556+v)+1≤mid)
    (P₁ : v+1≤u) (E : add%2=0)
    (first : ClockBudget (6*min z (1112-z))
      (pre++[u*z+r0,mid,16*u*(1112-z)+r1,last])) :
    ClockBudget 4 (clockSweep (6*min z (1112-z))
      (pre++[u*z+r0+add,mid,16*u*(1112-z)+r1,last])) ↔
      (if z≤556 then v+1-r0 else 0)≤add := by
  let j := min z (1112-z)
  let orig := [u*z+r0,mid,16*u*(1112-z)+r1,last]
  let adj := [u*z+r0+add,mid,16*u*(1112-z)+r1,last]
  have F := (fFourClockBudgetAppend pre orig (6*j) (by simp [orig])).mp first
  rw [←Nat.mul_assoc,PU] at F
  have P : (u*z+r0+add)%2=1 := by
    have H : (u*z+r0)%2=1 := F.2.1
    rw [Nat.add_mod,E,H]
  have G : ClockBudget (6*j) (pre++adj) := by
    apply (fFourClockBudgetAppend pre adj (6*j) (by simp [adj])).mpr
    rw [←Nat.mul_assoc,PU]
    have H : u*j+1 ≤ u*z+r0 := F.2.2.1
    exact ⟨F.1,P,by omega,F.2.2.2⟩
  have K : 4^pre.length*(6*j+4) = u*j+v := by
    rw [Nat.mul_add,←Nat.mul_assoc,PU,PV]
  rw [h452ClockBudgetSweepIffAdd _ _ _ (by omega) G,
    fFourClockBudgetAppend pre adj _ (by simp [adj]),K]
  have J : j≤556 := by unfold j; omega
  have JR : j≤1112-z := Nat.min_le_right _ _
  have K0 : u*j+v+1≤u*z+r0+add ↔ (if z≤556 then v+1-r0 else 0)≤add := by
    by_cases C : z≤556
    · have X : j=z := by unfold j; omega
      rw [X,ite_eq_left C]
      omega
    · have X : j+1≤z := by unfold j; omega
      have N := Nat.mul_le_mul_left u X
      rw [Nat.mul_add,Nat.mul_one] at N
      rw [ite_eq_right C]
      omega
  constructor
  · intro H
    exact K0.mp H.2.2.1
  · intro H
    refine ⟨clockBudgetMono (by omega : 6*j+4≤6*556+4) _ peak,?_⟩
    have Hm : 4*(u*j+v)+1 ≤ mid := by
      have D := Nat.mul_le_mul_left u J
      omega
    have H1 : 4*(4*(u*j+v))+1 ≤ 16*u*(1112-z)+r1 := by
      have D := Nat.mul_le_mul_left (16*u) JR
      have N : 4*(4*(u*j+v))=16*u*j+16*v := by
        rw [show 4*(4*(u*j+v))=16*(u*j+v) by rw [←Nat.mul_assoc],
          Nat.mul_add,←Nat.mul_assoc]
      rw [N]
      omega
    exact ⟨P,K0.mpr H,F.2.2.2.1,Hm,F.2.2.2.2.2.1,H1,F.2.2.2.2.2.2.2⟩

def fixtureRefilledEnd (z add : Nat) : List Nat :=
    [fixtureRate*z+fixtureRem0+add, fixtureMid,
     16*fixtureRate*(1112-z)+fixtureRem1, fixtureLast]

theorem h452RealF4MinimalRefill (z add : Nat) (E : add%2=0) :
    ClockBudget 4 (clockSweep (6*fixturePeriods z) (fixturePrefix++fixtureRefilledEnd z add)) ↔
      (if z≤556 then fixtureBRate+1-fixtureRem0 else 0)≤add :=
  abstractNextBRepair fixturePrefix fixtureRate fixtureBRate fixtureRem0 fixtureMid fixtureRem1 fixtureLast z add
    fixtureRateExact fixtureBRateExact fixturePeakPrefixNextB fixtureBRem1 fixtureBMid
    fixtureBRateBelowF E (h452RealF4Cap z).1

theorem h452RealF4Refill3864 : fixtureBRate+1-fixtureRem0 = 3864 := by decide +kernel

theorem h452RealF4NominalRefill (add : Nat) (E : add%2=0) :
    ClockBudget 4 (clockSweep (6*fixturePeriods 556) (fixturePrefix++fixtureRefilledEnd 556 add))
      ↔ 3864≤add := by
  rw [h452RealF4MinimalRefill 556 add E,ite_eq_left (by decide : (556:Nat)≤556),
    h452RealF4Refill3864]

#print axioms h452RealF4Refill3864
#print axioms h452RealF4NominalRefill
#print axioms h452RealF4MinimalRefill
/-- On the positive side the existing tall-core machine theorem
continues the prepared run after its F-four jump and literal connector. -/
theorem h452RealF4PositiveCore (n z : Nat) (T : List (TokL × Nat)) (Z : 556<z)
    (h : MacroAt n ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*fixtureFuel)::T,
       (.Z,0)::(.O,0)::(.W,fixtureHead0)::corePack (fixtureHead1::(fixturePrefixTail++fixtureEnd z))⟩) :
    ∃ d e S d' S',
      clockSweep (6*fixturePeriods z) (fixturePrefix++fixtureEnd z) = d::e::S ∧
      clockSweep 4 (d::e::S)=d'::S' ∧
      MacroAt
        (n + fixturePeriods z * fFourCount (fixturePrefixTail++fixtureEnd z).length
          + 1 + coreCount (e::S).length)
        ⟨.mBR,(.O,1)::(.W,1)::(.Z,0)::(.W,2*(fixtureFuel-fixturePeriods z))::T,
          (.W,d'+1)::corePack S'⟩ := by
  obtain ⟨d,e,S,D,H,_⟩ := h452RealF4Jump n z T h
  have B := (h452RealF4NextBGuard z).mpr Z
  rw [D] at B
  obtain ⟨d',S',D',P⟩ := corePlanOfBudget d (e::S) B
  have E := h452F4ExitToTallB S T H
  have H' := P.runWithNoEThree 0 _ ((.Z,0)::(.W,2*(fixtureFuel-fixturePeriods z))::T) E
  exact ⟨d,e,S,d',S',D,D',H'.1⟩

/-- The other tight rail still caps the nominal F-four loop at 556.
Adding to the first rail cannot change that cap, and even refills
preserve parity. -/
private theorem abstractNominalRefillFMax (pre : List Nat) (u r0 mid r1 last add : Nat)
    (PU : 4^pre.length*6=u) (R : r1≤16*u) (E : add%2=0)
    (first : ClockBudget (6*556) (pre++[u*556+r0,mid,16*u*556+r1,last])) :
    ClockBudget (6*556) (pre++[u*556+r0+add,mid,16*u*556+r1,last]) ∧
    ∀ j, ClockBudget (6*j) (pre++[u*556+r0+add,mid,16*u*556+r1,last]) → j≤556 := by
  let before := [u*556+r0,mid,16*u*556+r1,last]
  let after := [u*556+r0+add,mid,16*u*556+r1,last]
  have F := (fFourClockBudgetAppend pre before (6*556) (by simp [before])).mp first
  rw [←Nat.mul_assoc,PU] at F
  constructor
  · apply (fFourClockBudgetAppend pre after (6*556) (by simp [after])).mpr
    rw [←Nat.mul_assoc,PU]
    have A : (u*556+r0+add)%2=1 := by rw [Nat.add_mod,E,F.2.1]
    have G : u*556+1 ≤ u*556+r0 := F.2.2.1
    exact ⟨F.1,A,by omega,F.2.2.2⟩
  · intro j H
    have H' := ((fFourClockBudgetAppend pre after (6*j) (by simp [after])).mp H).2
    rw [←Nat.mul_assoc,PU] at H'
    have P : 4*(4*(u*j))+1≤16*u*556+r1 := H'.2.2.2.2.2.1
    have N : 4*(4*(u*j))=16*u*j := by
      rw [←Nat.mul_assoc 4 u j,←Nat.mul_assoc 4 (4*u) j,←Nat.mul_assoc 4 4 u]
    rw [N] at P
    by_cases J : j≤556
    · exact J
    · have X := Nat.mul_le_mul_left (16*u) (show 556+1≤j by omega)
      rw [Nat.mul_add,Nat.mul_one] at X
      omega

private theorem fixtureRem1CapsF : fixtureRem1≤16*fixtureRate := by decide +kernel

theorem h452RealF4NominalRefillFMax (add : Nat) (E : add%2=0) :
    ClockBudget (6*556) (fixturePrefix++fixtureRefilledEnd 556 add) ∧
    ∀ j, ClockBudget (6*j) (fixturePrefix++fixtureRefilledEnd 556 add) → j≤556 :=
  abstractNominalRefillFMax fixturePrefix fixtureRate fixtureRem0 fixtureMid fixtureRem1 fixtureLast add
    fixtureRateExact fixtureRem1CapsF E (h452RealF4Cap 556).1

theorem h452RealF4JustRefilledOutput :
    ((clockSweep (6*556+4) (fixturePrefix++fixtureRefilledEnd 556 3864)).drop
      fixturePrefix.length).head? = some 1 := by
  rw [fFourSweepDrop fixturePrefix (fixtureRefilledEnd 556 3864) _ (by simp [fixtureRefilledEnd])]
  decide +kernel

theorem h452RealF4RefilledCore (n : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*fixtureFuel)::T,
       (.Z,0)::(.O,0)::(.W,fixtureHead0)::corePack (fixtureHead1::(fixturePrefixTail++fixtureRefilledEnd 556 3864))⟩) :
    ∃ d e S d' S',
      clockSweep (6*556) (fixturePrefix++fixtureRefilledEnd 556 3864)=d::e::S ∧
      clockSweep 4 (d::e::S)=d'::S' ∧
      MacroAt
        (n + 556 * fFourCount (fixturePrefixTail++fixtureRefilledEnd 556 3864).length
          + 1 + coreCount (e::S).length)
        ⟨.mBR,(.O,1)::(.W,1)::(.Z,0)::(.W,2*(fixtureFuel-556))::T,
          (.W,d'+1)::corePack S'⟩ := by
  have F : 556≤fixtureFuel := by decide +kernel
  have Eq : 2*fixtureFuel = 2*(fixtureFuel-556)+2*556 := by omega
  rw [Eq] at h
  obtain ⟨d,e,S,D,H,_⟩ :=
    fFourRepeat 556 (fixtureFuel-556) fixtureHead0 fixtureHead1 (fixturePrefixTail++fixtureRefilledEnd 556 3864) T
      (h452RealF4NominalRefillFMax 3864 (by decide)).1 h
  have B := (h452RealF4NominalRefill 3864 (by decide)).mpr (by decide)
  change clockSweep (6*556) (fixturePrefix++fixtureRefilledEnd 556 3864)=d::e::S at D
  change ClockBudget 4 (clockSweep (6*556) (fixturePrefix++fixtureRefilledEnd 556 3864)) at B
  rw [D] at B
  obtain ⟨d',S',D',P⟩ := corePlanOfBudget d (e::S) B
  have E := h452F4ExitToTallB S T H
  have H' := P.runWithNoEThree 0 _ ((.Z,0)::(.W,2*(fixtureFuel-556))::T) E
  exact ⟨d,e,S,d',S',D,D',H'.1⟩

/-- Numerical target for a truncated tall-core proof. On the nominal
rail, at local charge four there is room for 966 fewer visits than
a full depth-817 tree demands. The zero-based would-be failure
address in base four has 812 leading 3s followed by 00322. This
is a capacity/address identity, not a proof of the truncated path. -/
theorem h452RealF4NominalRailVisits :
    (fixtureRem0-1)/4 = 4^817-966 ∧
    (fixtureRem0-1)/4 = (4^812-1)*4^5 + 58 := by decide +kernel

#print axioms h452RealF4NominalRailVisits
#print axioms h452RealF4NominalRefillFMax
#print axioms h452RealF4JustRefilledOutput
#print axioms h452RealF4RefilledCore
#print axioms h452RealF4PositiveCore
#print axioms h452RealF4NextBGuard
#print axioms h452RealF4RailBoundary
#print axioms h452RealF4OutputRail
#print axioms h452F4ExitToTallB
""")
print("""theorem h452RealF4TentSamples :
    fixturePeriods 554=554 ∧ fixturePeriods 556=556 ∧ fixturePeriods 558=554 := by decide +kernel
#print axioms h452RealF4Nominal
#print axioms h452RealF4TentSamples
#print axioms h452RealF4Cap
#print axioms h452RealF4Jump
end BB6.H452
""")
