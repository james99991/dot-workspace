"""Expose all inherited width bands on one rooted scale-2592 witness."""
import subprocess,sys
s=subprocess.check_output([sys.executable,*sys.argv[1:]],text=True)
s=s.replace('import H452ExposedOffsetReadout','import H452ExactBankAfterOrdinary')
s=s.replace('def h452Scale2592ExposedFloor','''def h452Scale2592Front (i : Nat) : Nat :=
  h452LateBankPhysical qJ qX qY rawOld2298 i - 146*(56*4^(qJ+16+i))
def h452Scale2592Protected (d : Nat) : Nat :=
  protected2298.reverse[d]?.getD 0 - (17*4^d+146*(56*4^(d-1)))
def h452Scale2592ExposedFloor''',1)
s=s.replace('blankH452MarkedThrough2592Exposed','blankH452MarkedThrough2592Bands')
s=s.replace('(∀ i, i<15 → h452Scale2592ExposedFloor i ≤ r.tailWidths.reverse[qJ+1+i]?.getD 0) := by','''(∀ i, i<15 → h452Scale2592ExposedFloor i ≤ r.tailWidths.reverse[qJ+1+i]?.getD 0) ∧
      (∀ i, i<347 → r.tailWidths.reverse[qJ+16+i]?.getD 0=h452Scale2592Front i) ∧
      (∀ d, 1≤d → d≤qJ+1 → r.tailWidths.reverse[d-1]?.getD 0=h452Scale2592Protected d) := by''',1)
s=s.replace('G (by decide),?_⟩\n  intro i I\n  exact (h452ExposedFloorAfterOrdinary qJ 146 rawNew2298 rawOld2298 V Tape p r LP PS Expo Lower Run i I).2','''G (by decide),?_,?_,?_⟩
  · intro i I
    exact (h452ExposedFloorAfterOrdinary qJ 146 rawNew2298 rawOld2298 V Tape p r LP PS Expo Lower Run i I).2
  · intro i I
    exact (h452FrontExactAfterOrdinary qJ 146 qX qY rawOld2298 Tape p r LP PS F Run i I).2
  · intro d D E
    exact (h452ProtectedExactAfterOrdinary qJ 146 protected2298 Tape p r LP PS Prot Run d D E).2''',1)
assert 'h452ProtectedExactAfterOrdinary qJ' in s
print(s,end='')
