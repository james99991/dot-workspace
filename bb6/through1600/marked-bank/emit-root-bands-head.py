"""Expose all inherited width bands on one rooted scale-2592 witness."""
import subprocess,sys
with_head='--with-head' in sys.argv
s=subprocess.check_output([sys.executable,*[a for a in sys.argv[1:] if a!='--with-head']],text=True)
s=s.replace('import H452ExposedOffsetReadout','import H452RetiredHeadFloor')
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
if with_head:
    s=s.replace('blankH452MarkedThrough2592Bands','blankH452MarkedThrough2592BandsAndHead')
    s=s.replace('def h452Scale2592ExposedFloor','''def h452Scale2592RetiredFloor : Nat :=
  3000000*4^1144+3-dTwoHeadCharge (4^1145)-145*(56*4^1147)

def h452Scale2592ExposedFloor''',1)
    s=s.replace('r.tailWidths.reverse[d-1]?.getD 0=h452Scale2592Protected d) := by','''r.tailWidths.reverse[d-1]?.getD 0=h452Scale2592Protected d) ∧
      (∃ z, z%2=0 ∧ r.tailWidths.reverse[1147]?.getD 0=h452Scale2592RetiredFloor+z) := by''',1)
    s=s.replace('G (by decide),?_,?_,?_⟩','G (by decide),?_,?_,?_,?_⟩',1)
    a=s.index('#print axioms blankH452MarkedThrough2592BandsAndHead')
    s=s[:a]+'''  · have HP : p.head=2*h+1 := by
      have E := congrArg List.head? PS
      have HH := h452LateDonorPhysicalTape Y W u v w h T Readout
      change h452StoredPhysicalWidths ((.O,2)::(.W,2*h)::T) = _ at HH
      change h452StoredPhysicalWidths ((.O,2)::(.W,2*h)::T) = _ at PS
      rw [HH] at PS
      have E2 := congrArg List.head? PS
      simpa only [h452LateDonorPhysicalWidths,List.cons_append,List.head?_cons,Option.some.injEq] using E2.symm
    have H0 : 3000000*4^1144+1 ≤ p.head := by
      rw [HP]
      change 3000000*4^1144≤2*h+1 at Head
      have E0 : (3000000*(4:Nat)^1144)%2=0 := by
        have K (a : Nat) : (3000000*a)%2=0 := by omega
        exact K _
      omega
    have PQ : p.q=4^1145 := by unfold DTwoArithmetic.q; rw [L0]
    have Floor : h452Scale2592RetiredFloor≤p.head+2-dTwoHeadCharge p.q-145*(56*4^p.tailWidths.length) := by
      rw [PQ,L0]
      unfold h452Scale2592RetiredFloor
      exact Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.add_le_add_right H0 2) _) _
    have Even : h452Scale2592RetiredFloor%2=0 := by decide +kernel
    have O := h452RetiredHeadLowerEven 144 p r (by exact Run) h452Scale2592RetiredFloor Floor Even
    simpa only [L0] using O

'''+s[a:]
assert 'h452ProtectedExactAfterOrdinary qJ' in s
print(s,end='')
