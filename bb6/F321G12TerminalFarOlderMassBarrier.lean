import F321G12TerminalFarOlderAllWords
import F321G12TerminalFarOlderTwoFar

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem massBarrierBillionPower {h : Nat} (hm : 64≤h) :
    1000000000*(h+1000)<2^h := by
  have P (n : Nat) : 1000000000*(64+n+1000)<2^(64+n) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 64+(n+1)=64+n+1 by omega,Nat.pow_succ]
      omega
  have E := P (h-64)
  rwa [show 64+(h-64)=h by omega] at E

private theorem massBarrierBankSlack {h P Z : Nat}
    (big : 1000000000*(h+1000)<P)
    (det : 77986175680576*Z=380545204736*P+9513796623*h+2597230037532) :
    1000*(8197*Z+24591*h+639119)+P<40000*P := by
  have M := congrArg (fun a : Nat => (8197*1000)*a) det
  simp only [Nat.mul_add,←Nat.mul_assoc] at M
  grind

private theorem massBarrierSecondMiddle {P h Z T B σ S D : Nat}
    (Bf : B=Z+3*h+9) (reserve : 3*T+B=8*P)
    (zl : P<210*Z) (_big : 1000000000*(h+1000)<P)
    (small : 33554432*σ≤P)
    (slack : 1000*(8197*Z+24591*h+639119)+P<40000*P)
    (mass : S+σ=T+21)
    (edge : D+8*P=2049*B+6147*σ+12249) :
    S+2≤2*D ∧ 4*D+3≤3*S := by omega

private theorem massBarrierFarEdge {s t : Nat×Nat} (E : HFBlockReal (.far 1) s t) :
    hfSum t=hfSum s+6 ∧ hfD t+3*hfSum s=4*hfD s+6 := by
  have M := hfFarBlockEdges E
  change hfSum s+6=hfSum t ∧
    4*hfD s+24=hfD t+3*hfSum t at M
  omega

private def OlderMiddleState (s : Nat×Nat) : Prop :=
  s.1<s.2 ∧ s.2≤3*s.1

private theorem olderMiddleNoBlock {s t : Nat×Nat} {b : HFBlock}
    (M : OlderMiddleState s) (E : HFBlockReal b s t) : t=s := by
  unfold OlderMiddleState at M
  cases b with
  | high n =>
    by_cases zero : n=0
    · subst n
      have R := E.2
      change some s=some t at R
      exact (Option.some.inj R).symm
    · have h := E.1 0 (Nat.pos_of_ne_zero zero)
      simp [highBlockGood] at h
      omega
  | far n =>
    by_cases zero : n=0
    · subst n
      have R := E.2
      change some s=some t at R
      exact (Option.some.inj R).symm
    · have h := E.1 0 (Nat.pos_of_ne_zero zero)
      simp [farBlockGood] at h
      omega

private theorem olderMiddleNoHFPath {s t : Nat×Nat} {bs : List HFBlock}
    (M : OlderMiddleState s) (R : HFReverseRun bs t s) : t=s := by
  induction R with
  | nil => rfl
  | cons E _ ih =>
    have eq := ih M
    have midM := eq.symm ▸ M
    exact (olderMiddleNoBlock midM E).trans eq

private theorem olderFarGoodShift (a d j : Nat) (h : 3*a+1≤d) :
    farBlockGood (4*a+6) (d-3*a) j ↔ farBlockGood a d (j+1) := by
  unfold farBlockGood
  have hsum : 4*a+6+(d-3*a)=a+d+6 := by omega
  rw [hsum,Nat.pow_succ]
  have hmul : 4*(4*a+6+2)*4^j = 4*(a+2)*(4^j*4) := by
    have h' : 4*a+6+2=4*(a+2) := by omega
    rw [h']
    ac_rfl
  rw [hmul]
  omega

private theorem farFirstSubblock {s t : Nat×Nat} {n : Nat}
    (np : 0<n) (F : HFBlockReal (.far n) s t) :
    ∃ z, HFBlockReal (.far 1) s z ∧ HFBlockReal (.far (n-1)) z t := by
  let z := (4*s.1+6,s.2-3*s.1)
  have G := F.1 0 np
  have fguard : 3*s.1+1≤s.2 := by simp [farBlockGood] at G; omega
  have S : step s.1 s.2=some z := by
    unfold step
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left fguard]
  have first : run 1 s=some z := by
    change (step s.1 s.2).bind (run 0)=some z
    simp [S,run]
  refine ⟨z,⟨?_,first⟩,⟨?_,?_⟩⟩
  · intro j jj
    have e : j=0 := by omega
    rwa [e]
  · intro j J
    have Q := F.1 (j+1) (by omega)
    change farBlockGood (4*s.1+6) (s.2-3*s.1) j
    exact (olderFarGoodShift s.1 s.2 j fguard).2 Q
  · have R := F.2
    change run n s=some t at R
    rw [show n=1+(n-1) by omega,run_add_exact,first,Option.bind_some] at R
    exact R

private theorem massBarrierCoordinates {P T B σ S0 D0 S1 D1 S2 D2 S3 D3 : Nat}
    (res : 3*T+B=8*P) (start : D0=2*P) (whole : S0+σ=T)
    (m1 : S1=S0+6) (e1 : D1+3*S0=4*D0+6)
    (m2 : S1+9=S2) (e2 : D2=512*D1)
    (m3 : S3=S2+6) (e3 : D3+3*S2=4*D2+6) :
    S3+σ=T+21 ∧ D3+8*P=2049*B+6147*σ+12249 := by omega

/-- After the forced 1,9 prefix, small total mass makes the first
move in the second Far group enter Middle. The endpoint demanded by
Far-to-one cannot follow it using only High and Far. -/
theorem olderFarSmallMassCannotCrossSecondFar {h Z T B : Nat}
    {s : Nat×Nat} {tail : List HFBlock} {x y n : Nat}
    (init : hfD s=2*2^h) (target : hfSum (x,y)=T) (right : y=3*x+1)
    (Bf : B=Z+3*h+9) (reserve : 3*T+B=8*2^h)
    (zl : 2^h<210*Z) (big : 1000000000*(h+1000)<2^h)
    (slack : 1000*(8197*Z+24591*h+639119)+2^h<40000*2^h)
    (np : 0<n) (R : HFReverseRun (tail++[.far n,.high 9,.far 1]) (x,y) s)
    (small : 33554432*(hfReverseFold (tail++[.far n,.high 9,.far 1])).sigma≤2^h) :
    False := by
  let σ := (hfReverseFold (tail++[.far n,.high 9,.far 1])).sigma
  have M := (hfReverseFoldSound R).1
  change hfSum s+σ=hfSum (x,y) at M
  rw [target] at M
  obtain ⟨a,L,J⟩ := hfReverseSplit (as:=tail) R
  obtain ⟨v,F2,K⟩ := hfReverseSplit (as:=[.far n]) J
  obtain ⟨u,H9,F1⟩ := hfReverseSplit (as:=[.high 9]) K
  obtain ⟨z,first,rest⟩ := farFirstSubblock np (hfReverseSingle F2)
  obtain ⟨m1,e1⟩ := massBarrierFarEdge (hfReverseSingle F1)
  obtain ⟨m2,e2⟩ := hfHighBlockEdges (hfReverseSingle H9)
  change hfD v=512*hfD u at e2
  obtain ⟨m3,e3⟩ := massBarrierFarEdge first
  obtain ⟨M3,D3⟩ := massBarrierCoordinates reserve init M m1 e1 m2 e2 m3 e3
  obtain ⟨lo,hi⟩ := massBarrierSecondMiddle Bf reserve zl big small slack M3 D3
  have middle : OlderMiddleState z := by
    unfold OlderMiddleState
    unfold hfSum hfD at lo hi
    omega
  have A := olderMiddleNoBlock middle rest
  subst a
  have T := olderMiddleNoHFPath middle L
  rw [←T] at middle
  unfold OlderMiddleState at middle
  omega

#print axioms olderFarSmallMassCannotCrossSecondFar
private theorem olderFarMassWindow {P h V X Z : Nat}
    (big : 1000000*(h+1000)<P)
    (_vl : 13*P<20*V) (_vu : 3*V<2*P) (Xf : X+2=3*V)
    (zl : P<210*Z) (zu : 200*Z<P) (E : 12*V+Z+3*h+3=8*P) :
    259*P<100*(V+X) ∧ 3*(V+X)<8*P ∧
    P<210*(Z+3*h+9) ∧ 199*(Z+3*h+9)<P ∧
    3*(V+X)+(Z+3*h+9)=8*P := by omega

private theorem massBarrierParameter64 {h j : Nat} (hh : h=20892+32256*j) : 64≤h := by omega

private theorem massBarrierPowerAtDepth {h i : Nat} {s : Nat×Nat}
    (dep : i+1=h) (D : hfD s=2^i*4) : hfD s=2*2^h := by
  have P : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  rw [D,P]
  calc
    _ = 2^i*(2*2) := rfl
    _ = _ := by ac_rfl

private theorem massBarrierSumSplit {x d : Nat} : hfSum (x,d)=(x+2)+(d+3) := by
  unfold hfSum
  omega

private theorem massBarrierRightForm {x d : Nat} (R : d=3*x+1) : (d+3)+2=3*(x+2) := by omega

private theorem massBarrierBudgetWeaken {P S : Nat} (B : 33554432*S≤P) : 131072*S≤P := by omega

private theorem olderFarSmallMassMultipleGroups {h Z old c i k m n : Nat}
    {s : Nat×Nat} {tail : List HFBlock} {x d : Nat}
    (hm : 64≤h) (lo : 13*2^h<20*(x+2)) (hi : 3*(x+2)<2*2^h)
    (right : d=3*x+1) (zl : 2^h<210*Z) (zh : 200*Z<2^h)
    (S : 12*(x+2)+Z+3*h+3=8*2^h)
    (det : 77986175680576*Z=380545204736*2^h+9513796623*h+2597230037532)
    (phase : c=1 ∨ c=2) (mp : 0<m) (np : 0<n) (kp : 0<k)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun (tail++[.far n,.high k,.far m]) (x,d) s)
    (small : 33554432*(hfReverseFold (tail++[.far n,.high k,.far m])).sigma≤2^h) :
    False := by
  have big := adjacentAncestryPower hm
  have Xf := massBarrierRightForm right
  obtain ⟨tl,th,bl,bh,E⟩ := olderFarMassWindow big lo hi Xf zl zh S
  have tf := massBarrierSumSplit (x:=x) (d:=d)
  have weak := massBarrierBudgetWeaken small
  obtain ⟨dep,rfl,rfl,rfl⟩ := olderFarPrefixAllWords tl th bl bh E phase mp np kp tf H R weak
  have D := (hfHighBlockEdges H).2
  change hfD s=2^i*4 at D
  have huge := massBarrierBillionPower hm
  exact olderFarSmallMassCannotCrossSecondFar (massBarrierPowerAtDepth dep D) tf right
    rfl E zl huge (massBarrierBankSlack huge det) np R small

private theorem olderFarSmallMassSingleGroupSize {h i c old m g : Nat}
    {s t : Nat×Nat}
    (lo : 259*2^h<100*hfSum t) (hi : hfSum t<3*2^h)
    (phase : c=1 ∨ c=2)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun [.high g,.far m] t s)
    (small : 33554432*(hfReverseFold [.high g,.far m]).sigma≤2^h) :
    m≤2 := by
  by_cases large : 3≤m
  · have F := hfLeadingFarLower (tail:=[.high g]) R
    have mp : 64≤4^m := Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) large
    have W := hfLowerFraction (Nat.pow_pos (by decide)) (by decide : 1≤64) mp F
    change 63*hfSum t≤64*(hfD s+(hfReverseFold [.high g,.far m]).sigma) at W
    have D := (hfHighBlockEdges H).2
    change hfD s=2^i*(c+3) at D
    have up : hfD s≤hfSum t := by
      have P := hfReverseSumLe R
      unfold hfSum hfD at *
      omega
    have imax : i<h := by
      by_cases over : h≤i
      · have P := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) over
        rcases phase with rfl|rfl <;> omega
      · omega
    have P := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) (show i+1≤h by omega)
    rw [Nat.pow_succ] at P
    rcases phase with rfl|rfl <;> omega
  · omega

private theorem olderFarCanonicalForms {bs : List HFBlock} {tag : Bool}
    (C : HFBackGroups bs tag) :
    (tag=true ∧ ∃ m, 0<m ∧ bs=[.far m]) ∨
    (tag=false ∧ ∃ g m, 0<m ∧ bs=[.high g,.far m]) ∨
    (∃ tail m n k, 0<m ∧ 0<n ∧ 0<k ∧ bs=tail++[.far n,.high k,.far m]) := by
  induction C with
  | @single m pos => exact Or.inl ⟨rfl,m,pos,rfl⟩
  | @high g bs pos rest ih =>
    rcases ih with ⟨_,m,mp,E⟩|⟨bad,_⟩|⟨tail,m,n,k,mp,np,kp,E⟩
    · exact Or.inr (Or.inl ⟨rfl,g,m,mp,by simp [E]⟩)
    · contradiction
    · exact Or.inr (Or.inr ⟨.high g::tail,m,n,k,mp,np,kp,by simp [E]⟩)
  | @far n bs pos rest ih =>
    rcases ih with ⟨bad,_⟩|⟨_,g,m,mp,E⟩|⟨tail,m,r,k,mp,rp,kp,E⟩
    · contradiction
    · have hp : 0<g := by
        cases rest with
        | @high k short gp more =>
          have gg : g=k := HFBlock.high.inj (List.cons.inj E.symm).1
          rwa [gg]
      exact Or.inr (Or.inr ⟨[],m,n,g,mp,pos,hp,by simp [E]⟩)
    · exact Or.inr (Or.inr ⟨.far n::tail,m,r,k,mp,rp,kp,by simp [E]⟩)

private theorem addZeroHigh {s t : Nat×Nat} {rest : List HFBlock}
    (R : HFReverseRun rest t s) : HFReverseRun (.high 0::rest) t s := by
  exact .cons ⟨by omega,rfl⟩ R

private theorem massBarrierCap {P T : Nat} (H : 3*T<8*P) : T<3*P := by omega

private theorem massBarrierOneOrTwo {m : Nat} (mp : 0<m) (size : m≤2) : m=1 ∨ m=2 := by omega

/-- The older Far-to-one alternative of the exact high terminal
route cannot arise from any normalized High/Far history with
small mass. This covers any number of Far groups, not a search cap.
Combined with the previous High-only exclusion, every surviving
phase-one/two origin needs a large accumulated mass increment. -/
theorem nineG12OlderFarMassBarrier {h j p U Bank v y b c i k x d : Nat}
    {s : Nat×Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Bank)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*Bank=8*2^h+60)
    (reach : CounterReach v y) (phase : c=1 ∨ c=2) (oldR : CounterReach b c)
    (dep : i+1=h) (kp : 0<k)
    (H : HFBlockReal (.high i) (b,c) s)
    (R : HFReverseRun [.far 1,.high k,.far 1] (v,y) s)
    (older : b=4*x+6 ∧ d=3*x+1)
    {t : Nat×Nat} {bs : List HFBlock} {tag : Bool} {old pc ni : Nat}
    (pr : pc=1 ∨ pc=2)
    (E : HFBlockReal (.high ni) (old,pc) t)
    (back : HFReverseRun bs (x,d) t)
    (canonical : HFBackGroups bs tag) :
    2^h<33554432*(hfReverseFold bs).sigma := by
  apply Nat.lt_of_not_ge
  intro small
  obtain ⟨Z,_,lo,hi,_,zl,zh,S,det⟩ :=
    nineG12TerminalFarOlderFarLedger hh hu pFrom mid e reach phase oldR dep kp H R older
  have hm := massBarrierParameter64 hh
  have big := adjacentAncestryPower hm
  have Xf := massBarrierRightForm older.2
  obtain ⟨tl,th,_,_,_⟩ := olderFarMassWindow big lo hi Xf zl zh S
  have tf := massBarrierSumSplit (x:=x) (d:=d)
  rw [←tf] at tl th
  have cap := massBarrierCap th
  have noShort {m g : Nat} (mp : 0<m)
      (RF : HFReverseRun [.high g,.far m] (x,d) t)
      (budget : 33554432*(hfReverseFold [.high g,.far m]).sigma≤2^h) :
      False := by
    have size := olderFarSmallMassSingleGroupSize tl cap pr E RF budget
    rcases massBarrierOneOrTwo mp size with rfl|rfl
    · exact (nineG12TerminalFarFromOlderFar hh hu pFrom mid e reach phase oldR dep kp H R older).2 pr E RF
    · exact (nineG12TerminalFarFromOlderFarNoTwoAnyIndex
        hh hu pFrom mid e reach phase oldR dep kp H R older (r:=1) pr E).1 RF
  rcases olderFarCanonicalForms canonical with ⟨_,m,mp,rfl⟩|⟨_,g,m,mp,rfl⟩|⟨tail,m,n,g,mp,np,gp,rfl⟩
  · have eq : (hfReverseFold [.high 0,.far m]).sigma=(hfReverseFold [.far m]).sigma := by rfl
    exact noShort mp (addZeroHigh back) (by rwa [eq])
  · exact noShort mp back small
  · exact olderFarSmallMassMultipleGroups hm lo hi older.2 zl zh S det pr mp np gp E back small

/-- The barrier also lower-bounds the actual number of definite
counter-map moves, since one Far increases the mass by six. -/
theorem olderFarBarrierForcesMoveCount {P : Nat} {bs : List HFBlock}
    (b : P<33554432*(hfReverseFold bs).sigma) :
    P<201326592*(hfHighTotal bs+hfFarCount bs) := by
  rw [hfSigmaExact] at b
  omega

#print axioms nineG12OlderFarMassBarrier
#print axioms olderFarBarrierForcesMoveCount
end BB6.F321
