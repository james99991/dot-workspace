import F321G12LeadingTowerPhase
import F321G12ExactMod

set_option maxHeartbeats 600000
namespace BB6.F321

private theorem g12ThreePreparedBounds {h P V W A D : Nat}
    (big : 1000*(h+1000)<P) (tight : 2800*(W+3*h+3)<P)
    (M : 12*V+W+3*h+3=8*P) (De : 2*D=5*P)
    (L : 253*A=V+3*D+52) :
    2≤V ∧ 2≤A ∧ 4≤D ∧ h+6≤A+D ∧ 63*A+4≤D+18 := by omega

private theorem g12ThreePreparedMiddle {h P V W Z : Nat}
    (_big : 1000*(h+1000)<P) (tight : 2800*(W+3*h+3)<P)
    (M : 12*V+W+3*h+3=8*P) (E : 253*Z+63*V=160*P+1278) :
    V+1<4*Z ∧ 4*Z+3≤3*V := by omega

private theorem g12ThreePreparedFar {A D Z : Nat}
    (ap : 2≤A) (dp : 4≤D) (zp : 4≤Z) (eq : Z+63*A=D+18) :
    run 3 (A-2,D-3)=some (64*A-2,Z-3) := by
  have E : ∀ j<3, farBlockGood (A-2) (D-3) j := by
    intro j hj
    have H : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases H with rfl|rfl|rfl <;> unfold farBlockGood <;> omega
  have P := farGuardBlock 3 (A-2) (D-3) E
  have aa : A-2+2=A := by omega
  dsimp only at P
  rw [aa] at P
  change _ ∧ run 3 (A-2,D-3)=some (A*64-2,A-2+(D-3)+18-(A*64-2)) at P
  have F : A*64-2=64*A-2 := by omega
  have G : A-2+(D-3)+18-(64*A-2)=Z-3 := by omega
  exact P.2.trans (by rw [F,G])

private theorem g12ThreePreparedSegment {h i V W A D : Nat}
    (dep : i+1=h) (ip : 1≤i) (big : 1000*(h+1000)<2^h)
    (tight : 2800*(W+3*h+3)<2^h)
    (M : 12*V+W+3*h+3=8*2^h)
    (Dform : D=(2+3)*2^i) (L : 253*A=V+3*D+52) (V2 : V%2=0) :
    ∃ b Z, b+2+h+4=A+D ∧ Z+63*A=D+18 ∧
      run (h+4) (b,2)=some (V-2,4*Z-3) ∧
      step (V-2) (4*Z-3)=some (4*(V-2)+6,1) := by
  have De : 2*D=5*2^h := by
    rw [Dform,←dep,Nat.pow_succ]
    ac_rfl
  obtain ⟨vp,ap,dp,bp,zp⟩ := g12ThreePreparedBounds big tight M De L
  let Z := D+18-63*A
  let b := A+D-(h+6)
  have Zform : Z+63*A=D+18 := by dsimp [Z]; omega
  have ha : b+2+i+5=A+D := by dsimp [b]; omega
  have hb : b+2+h+4=A+D := by dsimp [b]; omega
  have F : 253*Z+63*V=160*2^h+1278 := by omega
  have zp' : 4≤Z := by dsimp [Z]; omega
  have H := highEndReconstruct ap (by decide : 1≤(2:Nat)) ip Dform ha
  have FF := g12ThreePreparedFar ap dp zp' Zform
  have Th : (64*A-2)+(Z-3)+2+5=V+4*Z := by omega
  have H2 := highEndReconstruct vp (show 1≤Z-3 by omega) (by decide : 1≤(2:Nat))
    (show 4*Z=(Z-3+3)*2^2 by
      have N : Z-3+3=Z := by omega
      rw [N,Nat.mul_comm]) Th
  obtain ⟨lo,hi⟩ := g12ThreePreparedMiddle big tight M F
  have S : step (V-2) (4*Z-3)=some (4*(V-2)+6,1) := by
    unfold step
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega)]
  refine ⟨b,Z,hb,Zform,?_,S⟩
  rw [show h+4=(i+3)+2 by omega,run_add_exact,run_add_exact,H,Option.bind_some,FF,
    Option.bind_some,H2]

/-- Every integer completion of the G12 three-Far, two-High ledger
with the certified scale bounds is a genuine prepared counter path.
It need not start at an authentic reset of the blank run. -/
theorem nineG12ThreePreparedThroughMiddle {h V W A : Nat}
    (hmin : 64≤h)
    (tight : 2800*(W+3*h+3)<2^h)
    (M : 12*V+W+3*h+3=8*2^h)
    (L : 253*A=V+3*(5*2^(h-1))+52) (V2 : V%2=0) :
    ∃ b Z, b+2+h+4=A+5*2^(h-1) ∧ Z+63*A=5*2^(h-1)+18 ∧
      run (h+5) (b,2)=some (4*(V-2)+6,1) := by
  have dep : (h-1)+1=h := Nat.sub_add_cancel (by omega)
  have big := powerDominates (Nat.le_trans (by decide : 32≤64) hmin)
  obtain ⟨b,Z,hb,hz,path,endStep⟩ :=
    g12ThreePreparedSegment dep (by omega) big tight M (show 5*2^(h-1)=(2+3)*2^(h-1) by rfl) L V2
  refine ⟨b,Z,hb,hz,?_⟩
  rw [show h+5=(h+4)+1 by rfl,run_add_exact,path,Option.bind_some,run,endStep,
    Option.bind_some,run]

#print axioms nineG12ThreePreparedThroughMiddle
end BB6.F321
