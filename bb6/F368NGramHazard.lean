import F368RightLanguage

namespace BB6.F368.NGramHazard
open BB6.F368.TwoSweep
open BB6.F368.ThinGate (P Q)

def gateR (T : Side) := pre [true,false,true,false,true,true,false] T
def gateL (L : Side) := pre [true,false,true,false,true,true] L
def putativeSource (L : Side) := pre [true,false,true,false,false,false] (gateL L)

theorem rightThenGroup (L R : Side) :
    zrun 16 (a false L (gateR R))=some (d0 L (Q (P (push false R)))) := rfl

/-- A recurring spurious n-gram witness is an entire stop cylinder,
not a phenomenon of its selected far-right word or finite tape size. -/
theorem cylinder24 (L R : Side) :
    zrun 24 (a false (gateL L) (gateR R)) =
       some (d1 L (P (Q (Q (P (push false R)))))) := by
  change zrun (16+8) _=_
  rw [zrunAdd,rightThenGroup,Option.bind_some]
  rfl

/-- The input that supplied the misleading local windows enters the
same halt cylinder with a longer right tail, also with exact clock. -/
theorem preceding24 (L R : Side) :
    zrun 24 (a false (putativeSource L) (gateR R)) =
       some (a false (gateL L) (P (Q (Q (P (push false R)))))) := by
  change zrun (16+8) _=_
  rw [zrunAdd,rightThenGroup,Option.bind_some]
  rfl

theorem twoCylinder48 (L R : Side) :
    ∃ c, zrun 48 (a false (putativeSource L) (gateR R))=some c ∧
       c.q=.d ∧ c.bit=true := by
  let T := pre [true,true,true,false,true,false] R
  change ∃ c, zrun (24+24) _=some c ∧ _
  rw [zrunAdd,preceding24,Option.bind_some]
  change ∃ c, zrun 24 (a false (gateL L) (gateR T))=some c ∧ _
  rw [cylinder24]
  exact ⟨_,rfl,rfl,rfl⟩

#print axioms cylinder24
#print axioms preceding24
#print axioms twoCylinder48
end BB6.F368.NGramHazard
