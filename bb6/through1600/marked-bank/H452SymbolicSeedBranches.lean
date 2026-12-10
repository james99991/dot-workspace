import H452SymbolicMintedWidth
import H452SymbolicCore
namespace BB6.H452.Symbolic
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
def exposedEvenFloor (exposed : Nat → Nat) (k : Nat) : Nat :=
  let v := exposed k
  v+v%2

def seedWidth (back exposed front : Nat → Nat) (ret q i : Nat) : Nat :=
  if i<785 then back (i+1)
  else if i<800 then exposedEvenFloor exposed (i-785)
  else if i<1147 then front (i-800)
  else if i=1147 then ret
  else mintedWidth q i

def seedNames (i : Nat) : List Nat :=
  if 785≤i ∧ i<800 then [i-785] else if i=1147 then [15] else []

def seedEnv (exposed : Nat → Nat) (ret : Nat) (read : Nat → Nat) (j : Nat) : Nat :=
  if j<15 then (read (785+j)-exposedEvenFloor exposed j)/2
  else (read (1147)-ret)/2

theorem atProtected
    (back exposed front read : Nat → Nat) (ret q i : Nat)
    (I : i<785) (V : read i=back (i+1)) :
    read i=seedWidth back exposed front ret q i+bonus (seedEnv exposed ret read) (seedNames i) := by
  have B : ¬(785≤i ∧ i<800) := by omega
  have C : i≠1147 := by omega
  unfold seedWidth seedNames
  rw [ite_eq_left I,ite_eq_right B,ite_eq_right C,bonus_nil,Nat.add_zero,V]

theorem atFront
    (back exposed front read : Nat → Nat) (ret q i : Nat)
    (Lo : 800≤i) (Hi : i<1147) (V : read i=front (i-800)) :
    read i=seedWidth back exposed front ret q i+bonus (seedEnv exposed ret read) (seedNames i) := by
  have A : ¬i<785 := by omega
  have B : ¬i<800 := by omega
  have C : ¬(785≤i ∧ i<800) := by omega
  have D : i≠1147 := by omega
  unfold seedWidth seedNames
  rw [ite_eq_right A,ite_eq_right B,ite_eq_left Hi,ite_eq_right C,ite_eq_right D,bonus_nil,Nat.add_zero,V]

theorem atMinted
    (back exposed front read : Nat → Nat) (ret q i : Nat)
    (Lo : 1148≤i) (V : read i=mintedWidth q i) :
    read i=seedWidth back exposed front ret q i+bonus (seedEnv exposed ret read) (seedNames i) := by
  have A : ¬i<785 := by omega
  have B : ¬i<800 := by omega
  have C : ¬(785≤i ∧ i<800) := by omega
  have D : i≠1147 := by omega
  have E : ¬i<1147 := by omega
  unfold seedWidth seedNames
  rw [ite_eq_right A,ite_eq_right B,ite_eq_right E,ite_eq_right D,ite_eq_right C,ite_eq_right D,bonus_nil,Nat.add_zero,V]

theorem atExposed
    (back exposed front read : Nat → Nat) (ret q i : Nat)
    (A : 785≤i) (B : i<800)
    (V : read i=exposedEvenFloor exposed (i-785)+
      2*((read i-exposedEvenFloor exposed (i-785))/2)) :
    read i=seedWidth back exposed front ret q i+bonus (seedEnv exposed ret read) (seedNames i) := by
  have L : ¬i<785 := by omega
  have D : i-785<15 := by omega
  have E : 785+(i-785)=i := by omega
  unfold seedWidth seedNames
  rw [ite_eq_right L,ite_eq_left B,ite_eq_left (And.intro A B)]
  change read i=exposedEvenFloor exposed (i-785)+(2*seedEnv exposed ret read (i-785)+0)
  rw [Nat.add_zero]
  unfold seedEnv
  rw [ite_eq_left D,E]
  exact V

theorem atRetired
    (back exposed front read : Nat → Nat) (ret q : Nat)
    (V : read 1147=ret+2*((read 1147-ret)/2)) :
    read 1147=seedWidth back exposed front ret q 1147+
      bonus (seedEnv exposed ret read) (seedNames 1147) := by
  change read 1147=ret+2*((read 1147-ret)/2)+0
  simpa only [Nat.add_zero] using V

#print axioms atProtected
#print axioms atFront
#print axioms atMinted
#print axioms atExposed
#print axioms atRetired
end BB6.H452.Symbolic
