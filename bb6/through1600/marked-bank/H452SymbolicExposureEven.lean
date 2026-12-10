import H452SymbolicSeedBranches
namespace BB6.H452.Symbolic
private theorem reconstructEven (x v : Nat) (X : x%2=0) (V : v≤x) :
    x=(v+v%2)+2*((x-(v+v%2))/2) := by omega

theorem exposedSeedWidth (p r : DTwoArithmetic) (exposed : Nat → Nat)
    (Run : dTwoCheckedOrdinaryRunWeak 146 p=some r)
    (j : Nat) (I : 785+j<p.tailWidths.length)
    (Low : exposed j≤r.tailWidths.reverse[785+j]?.getD 0) :
    r.tailWidths.reverse[785+j]?.getD 0=exposedEvenFloor exposed j+
      2*((r.tailWidths.reverse[785+j]?.getD 0-exposedEvenFloor exposed j)/2) := by
  obtain ⟨z,E,H⟩ := h452WeakRetainedEvenSurplus 145 p r Run (785+j) 0 I (by decide) (Nat.zero_le _)
  have Even : (r.tailWidths.reverse[785+j]?.getD 0)%2=0 := by rw [H]; simpa using E
  exact reconstructEven _ _ Even Low

private theorem retiredSeedWidth (x v z : Nat) (H : x=v+z) (Even : z%2=0) :
    x=v+2*((x-v)/2) := by omega

theorem bandsMeet (back exposed front read : Nat → Nat) (ret q : Nat)
    (Expo : ∀ j, j<15 → read (785+j)=exposedEvenFloor exposed j+
      2*((read (785+j)-exposedEvenFloor exposed j)/2))
    (Mint : ∀ i, 1148≤i → i≤1292 → read i=mintedWidth q i)
    (Front : ∀ i, i<347 → read (800+i)=front i)
    (Back : ∀ d, 1≤d → d≤785 → read (d-1)=back d)
    (Ret : ∃ z, z%2=0 ∧ read 1147=ret+z)
    (i : Nat) (I : i<1293) :
    read i=seedWidth back exposed front ret q i+bonus (seedEnv exposed ret read) (seedNames i) := by
  by_cases B : i<785
  · have K := Back (i+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at K
    exact atProtected back exposed front read ret q i B K
  by_cases E : i<800
  · let t := i-785
    have H : t<15 := by dsimp [t]; omega
    have W : 785+t=i := by dsimp [t]; omega
    have V := Expo t H
    rw [W] at V
    exact atExposed back exposed front read ret q i (by omega) E V
  by_cases F : i<1147
  · let t := i-800
    have K := Front t (by dsimp [t]; omega)
    rw [show 800+t=i by dsimp [t]; omega] at K
    exact atFront back exposed front read ret q i (by omega) F K
  by_cases J : i=1147
  · subst i
    obtain ⟨z,Even,R⟩ := Ret
    exact atRetired back exposed front read ret q (retiredSeedWidth _ _ z R Even)
  exact atMinted back exposed front read ret q i (by omega) (Mint i (by omega) (by omega))

#print axioms exposedSeedWidth
#print axioms bandsMeet
end BB6.H452.Symbolic
