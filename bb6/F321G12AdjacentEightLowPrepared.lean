import F321G12AdjacentEightLowRefs

set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem adjacentLowPreparedFar {A D Z : Nat}
    (amin : 2≤A) (dmin : 3≤D) (zmin : 4≤Z) (eq : D+6=3*A+Z) :
    step (A-2) (D-3)=some (4*A-2,Z-3) := by
  unfold step
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left (by omega)]
  simp only [Option.some.injEq,Prod.mk.injEq]
  omega

private theorem adjacentLowPreparedMiddle {V X : Nat}
    (vm : V%8=1) (xl : V+3≤X) (xh : X+3≤3*V)
    (xe : X%2=0) (vmin : 2≤V) :
    step (V-2) (X-3)=some (4*V-2,2) := by
  have q1 : ¬ (X-3)+2≤V-2 := by omega
  have q2 : V-2≠(X-3)+1 := by omega
  have q3 : V-2≠X-3 := by omega
  have q4 : ¬ 3*(V-2)+1≤X-3 := by omega
  have q5 : ((X-3)-(V-2))%2=0 := by omega
  have N : 4*(V-2)+6=4*V-2 := by omega
  simp only [step,q1,q2,q3,q4,q5,if_false,if_true,N]

private theorem adjacentLowPreparedBank {h r c g V X Z : Nat}
    (big : 1000*(h+1000)<2^h) (gh : g<h)
    (vlo : 5*2^h<8*V) (vm : V%8=1)
    (X4 : X%4=0) (zle : Z≤X)
    (eq : 3*V+3*X+Z=4*((c+3)*2^r)+3*g+24) :
    ∃ A, 2≤A ∧ 4*A+Z+g=V+X ∧ ((c+3)*2^r)+6=3*A+Z := by
  have K : 0=(V+X-Z-g)%4 := by omega
  let A := (V+X-Z-g)/4
  have U : 4*A+Z+g=V+X := by dsimp [A]; omega
  have ALo : 2≤A := by omega
  exact ⟨A,ALo,U,by omega⟩

private theorem adjacentLowPreparedAnchor {h r c g V X : Nat}
    (big : 1000*(h+1000)<2^h) (dep : r+2=h) (gh : g<h)
    (hc : c=1 ∨ c=2) (vlo : 5*2^h<8*V) (xl : V+3≤X) :
    ∃ old, old+c+r+g+11=V+X := by
  have M : c+r+g+11≤V+X := by omega
  exact ⟨V+X-(c+r+g+11),by omega⟩

/-- Construct the entire lower one-Far segment and the following
Middle reset on a prepared tape, given an integer ledger solution.
The source is not assumed to be reachable from blank. -/
theorem eightLowerOneFarPreparedThroughMiddle {h r c g V X Z : Nat}
    (hm : 32≤h) (dep : r+2=h) (hc : c=1 ∨ c=2)
    (gp : 3≤g) (gh : g<h)
    (vlo : 5*2^h<8*V) (vm : V%8=1)
    (xl : V+3≤X) (xh : X+3≤3*V)
    (zp : 4≤Z) (prod : X=2^g*Z)
    (eq : 3*V+3*X+Z=4*((c+3)*2^r)+3*g+24) :
    ∃ old, old+c+r+g+11=V+X ∧ run (r+g+2) (old,c)=some (4*V-2,2) := by
  have big := powerDominates hm
  obtain ⟨q,hq⟩ := scaleDvd (h:=g) (m:=2) (by omega)
  change 2^g=4*q at hq
  have X4 : X%4=0 := by rw [prod,hq,Nat.mul_assoc,Nat.mul_mod_right]
  have zle := Nat.mul_le_mul_right Z (show 1≤2^g from Nat.pow_pos (by decide))
  rw [Nat.one_mul,←prod] at zle
  obtain ⟨A,ap,form,farEq⟩ := adjacentLowPreparedBank big gh vlo vm X4 zle eq
  obtain ⟨old,mass⟩ := adjacentLowPreparedAnchor big dep gh hc vlo xl
  let D := (c+3)*2^r
  have ce : 1≤c := by omega
  have dp : 4≤D := by
    have H := Nat.mul_le_mul_left (c+3) (show 1≤2^r from Nat.pow_pos (by decide))
    rw [Nat.mul_one] at H
    exact Nat.le_trans (show 4≤c+3 by omega) H
  have eqD : D+6=3*A+Z := farEq
  have firstMass : old+c+r+5=A+D := by clear prod eq; omega
  have rp : 1≤r := by omega
  have firstH := highEndReconstruct ap ce rp (show D=(c+3)*2^r by rfl) firstMass
  have F := adjacentLowPreparedFar ap (show 3≤D by omega) zp eqD
  have middleMass : (4*A-2)+(Z-3)+g+5=V+X := by omega
  have vp : 2≤V := by omega
  have lastH := highEndReconstruct vp (show 1≤Z-3 by omega) (show 1≤g by omega)
    (show X=(Z-3+3)*2^g by rw [Nat.sub_add_cancel (show 3≤Z by omega),Nat.mul_comm]; exact prod)
    middleMass
  have Fst : run (r+1) (old,c)=some (4*A-2,Z-3) := by
    rw [run_add_exact,firstH,Option.bind_some,run,F,Option.bind_some,run]
  have last := adjacentLowPreparedMiddle vm xl xh (by omega) vp
  have End : run (g+1) (4*A-2,Z-3)=some (4*V-2,2) := by
    rw [run_add_exact,lastH,Option.bind_some,run,last,Option.bind_some,run]
  exact ⟨old,mass,by rw [show r+g+2=(r+1)+(g+1) by omega,run_add_exact,Fst,Option.bind_some,End]⟩

#print axioms eightLowerOneFarPreparedThroughMiddle
end BB6.F321
