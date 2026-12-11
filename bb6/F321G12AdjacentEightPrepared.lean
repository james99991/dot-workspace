import F321G12TwoFarAdjacentVal

set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem adjacentShiftedFar {A D A' D' : Nat}
    (aMin : 2≤A) (dMin : 3≤D) (dOut : 4≤D')
    (Aform : A'=4*A) (Dform : D'+3*A=D+6) :
    step (A-2) (D-3)=some (A'-2,D'-3) := by
  unfold step
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  simp only [Option.some.injEq,Prod.mk.injEq]
  omega

private theorem eightPreparedMass {P h V Z : Nat}
    (big : 1000*(h+1000)<P) (L : 3841*Z+15*V=40*P+312) :
    h+26≤V+256*Z := by omega

private theorem eightPreparedMod {p V Z : Nat}
    (v : V%16=8) (eq : 3841*Z+15*V=40*(16*p)+312) :
    Z%16=0 := by
  have E := congrArg (·%16) eq
  change (3841*Z+15*V)%16=(40*(16*p)+312)%16 at E
  have zero : (40*(16*p))%16=0 := by rw [Nat.mul_left_comm,Nat.mul_mod_right]
  rw [Nat.add_mod (3841*Z) (15*V),Nat.mul_mod 3841 Z,Nat.mul_mod 15 V,v,
    Nat.add_mod (40*(16*p)) 312,zero] at E
  simp only [show (3841:Nat)%16=1 by decide,Nat.one_mul,Nat.mod_mod,
    show (15:Nat)%16*8%16=8 by decide,show (312:Nat)%16=8 by decide,Nat.zero_add] at E
  omega

private theorem eightPreparedMultiple {V Z : Nat} (vp : 16≤V) (zp : 4≤Z)
    (vmod : V%16=8) (zmod : Z%16=0) :
    2≤(V+255*Z-8)/16 ∧ 16*((V+255*Z-8)/16)+8=V+255*Z := by omega

private theorem adjacentPreparedAnchor {h V Z : Nat} (hmin : 32≤h)
    (vp : 16≤V) (vmod : V%16=8) (zp : 4≤Z)
    (ledger : 3841*Z+15*V=40*2^h+312) :
    ∃ b A, b+2+h+24=V+256*Z ∧ 2≤A ∧ 16*A+8=V+255*Z := by
  have P := powerDominates hmin
  have mass := eightPreparedMass P ledger
  obtain ⟨p,hp⟩ := scaleDvd (h:=h) (m:=4) (by omega)
  change 2^h=16*p at hp
  have rz : Z%16=0 := eightPreparedMod vmod (by rwa [←hp])
  have M := eightPreparedMultiple vp zp vmod rz
  refine ⟨V+256*Z-(h+26),(V+255*Z-8)/16,?_,M.1,M.2⟩
  clear ledger hp rz M P
  omega

private theorem adjacentPreparedEndpoint {h i b A V Z : Nat}
    (hmin : 32≤h) (dep : i+1=h)
    (vp : 16≤V) (zp : 4≤Z) (ap : 2≤A)
    (anchor : b+2+h+24=V+256*Z)
    (Aform : 16*A+8=V+255*Z)
    (ledger : 3841*Z+15*V=40*2^h+312) :
    run (h+9) (b,2)=some (V-2,256*Z-3) := by
  let D := 5*2^i
  let E := Z+12*A-6
  have P : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  have DP : D+12=Z+15*A := by dsimp [D]; omega
  have Dp : 4≤D := by dsimp [D]; have T := Nat.pow_pos (a:=2) (n:=i) (by decide); omega
  have Ep : 4≤E := by dsimp [E]; omega
  have E1 : E+3*A=D+6 := by dsimp [E]; omega
  have E2 : Z+3*(4*A)=E+6 := by dsimp [E]; omega
  have F1 := adjacentShiftedFar (A:=A) (D:=D) (A':=4*A) (D':=E)
    ap (by omega) Ep rfl E1
  have F2 := adjacentShiftedFar (A:=4*A) (D:=E) (A':=16*A) (D':=Z)
    (by omega) (by omega) zp (by rw [←Nat.mul_assoc]) E2
  have hs : b+2+i+5=A+D := by omega
  have ip : 1≤i := by omega
  have H1 := highEndReconstruct ap (by decide : 1≤(2:Nat)) ip
    (show D=(2+3)*2^i from rfl) hs
  have C : (16*A-2)+(Z-3)+8+5=V+256*Z := by omega
  have H2 := highEndReconstruct
    (show 2≤V by omega) (show 1≤Z-3 by omega) (by decide : 1≤(8:Nat))
    (show 256*Z=(Z-3+3)*2^8 by
      have q : Z-3+3=Z := by omega
      rw [q,Nat.mul_comm]) C
  have T : run 2 (A-2,D-3)=some (16*A-2,Z-3) := by simp [run,F1,F2]
  rw [show h+9=(i+2)+8 by omega,run_add_exact,run_add_exact,H1,Option.bind_some,T,Option.bind_some,H2]

/-- Every arithmetic higher phase-two g=8 lift satisfying the integer
ledger and the G12 shifted-counter residue realizes the exact prepared
two-Far segment. This says nothing about reachability of its start. -/
theorem nineG12AdjacentEightPrepared {h V Z : Nat} (hmin : 32≤h)
    (vp : 16≤V) (vmod : V%16=8) (zp : 4≤Z)
    (ledger : 3841*Z+15*V=40*2^h+312) :
    ∃ b, b+2+h+24=V+256*Z ∧ run (h+9) (b,2)=some (V-2,256*Z-3) := by
  obtain ⟨b,A,anchor,ap,Aform⟩ := adjacentPreparedAnchor hmin vp vmod zp ledger
  have dep : (h-1)+1=h := Nat.sub_add_cancel (Nat.le_trans (by decide : 1≤32) hmin)
  exact ⟨b,anchor,adjacentPreparedEndpoint (h:=h) (i:=h-1) (b:=b) (A:=A) (V:=V) (Z:=Z)
    hmin dep vp zp ap anchor Aform ledger⟩

private theorem eightStrongDominates {h : Nat} (hm : 32≤h) :
    10000*(h+1000)<2^h := by
  have P (n : Nat) : 10000*(32+n+1000)<2^(32+n) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 32+(n+1)=32+n+1 by omega,Nat.pow_succ]
      omega
  have E := P (h-32)
  rwa [show 32+(h-32)=h by omega] at E

private theorem eightPreparedMiddleBounds {P h v Z W : Nat}
    (big : 10000*(h+1000)<P) (wS : 2800*W<P)
    (mass : 12*v+W+3*h+27=8*P)
    (L : 3841*Z+15*(v+2)=40*P+312) :
    16≤v+2 ∧ 4≤Z ∧ v<256*Z-3 ∧ 256*Z-3≤3*v := by
  have vCap : v+2<P := by omega
  have slack : 15363*W+46089*h+1142829≤24*P := by
    clear mass L vCap
    omega
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem eightPreparedVMod {h j p v U W : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6) :
    (v+2)%16=8 := by
  have Ures := nineUres hh hu
  clear hu
  omega

private theorem eightPreparedMiddleStep {v Z : Nat}
    (lo : v<256*Z-3) (hi : 256*Z-3≤3*v) (four : 4≤Z)
    (vMod : (v+2)%16=8) : step v (256*Z-3)=some (4*v+6,1) := by
  unfold step
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega)]

private theorem eightPreparedWUpper {P h U W : Nat}
    (big : 10000*(h+1000)<P) (uLo : 5*P<4*U)
    (e : 3*U+12289*W=8*P+60) :
    2800*W<P := by omega

/-- A positive integer g=8 lift of the older G12 arithmetic can
realize the exact prepared path all the way through its final Middle.
It does not prove that the prepared phase-two source is blank-reachable. -/
theorem nineG12AdjacentEightPreparedThroughMiddle {h j p v U W Z : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (e : 3*U+12289*W=8*2^h+60)
    (ledger : 3841*Z+15*(v+2)=40*2^h+312) :
    ∃ b, b+2+h+24=v+2+256*Z ∧ run (h+10) (b,2)=some (p,1) := by
  have hm : 32≤h := by clear hu e pFrom ledger; omega
  have L := eightStrongDominates hm
  obtain ⟨uLo,_,_⟩ := nineUBounds hu (powerDominates hm)
  have ws := eightPreparedWUpper L uLo e
  have M := nineG12MiddleMass pFrom pm e
  obtain ⟨vp,zp,lo,hi⟩ := eightPreparedMiddleBounds L ws M ledger
  have VM := eightPreparedVMod hh hu pFrom pm
  obtain ⟨b,form,pre⟩ := nineG12AdjacentEightPrepared (h:=h) (V:=v+2) (Z:=Z) hm vp VM zp ledger
  have P : run (h+9) (b,2)=some (v,256*Z-3) := by
    simpa only [Nat.add_sub_cancel] using pre
  have next := eightPreparedMiddleStep lo hi zp VM
  refine ⟨b,form,?_⟩
  rw [show h+10=(h+9)+1 by rfl,run_add_exact,P,Option.bind_some,run,next,
    Option.bind_some,run,pm]

#print axioms nineG12AdjacentEightPreparedThroughMiddle
#print axioms nineG12AdjacentEightPrepared
end BB6.F321
