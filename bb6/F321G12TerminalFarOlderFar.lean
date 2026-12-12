import F321G12TerminalFarOlderMiddle

set_option maxHeartbeats 2400000
namespace BB6.F321
set_option maxRecDepth 8192

private theorem terminalDirectFarPower {h i c X : Nat}
    (he : h%2=0) (phase : c=1 ∨ c=2)
    (lo : 2^h<X) (hi : X<2*2^h)
    (form : X=(c+3)*2^i) (X3 : X%3=1) : False := by
  have imin : h≤i+2 := by
    by_cases H : i+3≤h
    · have M := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) H
      rw [Nat.pow_add] at M
      change 2^i*8≤2^h at M
      rcases phase with rfl|rfl <;> omega
    · omega
  have imax : i+2≤h := by
    by_cases H : h≤i+1
    · have M := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) H
      rw [Nat.pow_succ] at M
      rcases phase with rfl|rfl <;> omega
    · omega
  have dep : i+2=h := by omega
  have P : 2^h=2^i*4 := by rw [←dep,Nat.pow_add] <;> rfl
  rw [form,Nat.mul_mod,powerTwoModThree,ite_eq_left (by omega : i%2=0)] at X3
  rcases phase with rfl|rfl <;> omega

private theorem terminalDirectFarOneDepth {h i c g V X Q : Nat}
    (big : 1000*(h+1000)<2^h) (gh : g<h)
    (phase : c=1 ∨ c=2)
    (vlo : 13*2^h<20*V) (vhi : 3*V<2*2^h) (form : X+2=3*V)
    (qx : Q≤X)
    (L : 3*V+3*X+Q=4*(2^i*(c+3))+3*g+24) :
    i+1=h ∧ c=1 := by
  have ilow : h≤i+1 := by
    by_cases tst : i+2≤h
    · have M := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) tst
      rw [Nat.pow_add] at M
      change 2^i*4≤2^h at M
      rcases phase with rfl|rfl <;> omega
    · omega
  have ihigh : i<h := by
    by_cases tst : h≤i
    · have M := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) tst
      rcases phase with rfl|rfl <;> omega
    · omega
  have dep : i+1=h := by omega
  have P : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  rcases phase with rfl|rfl <;> omega

private theorem terminalDirectFarGapImpossible {h g V X Q Z : Nat}
    (big : 1000000*(h+1000)<2^h) (gh : g<h)
    (vlo : 13*2^h<20*V) (vhi : 3*V<2*2^h) (form : X+2=3*V)
    (zlo : 2^h<256*Z) (zhi : 200*Z<2^h)
    (mass : 12*V+Z+3*h+3=8*2^h)
    (L : 3*V+3*X+Q=8*2^h+3*g+24)
    (Xq : X=2^g*Q) : False := by
  have qEq : Q=Z+3*h+3*g+33 := by clear Xq; omega
  have Qp : 190*Q<2^h := by clear Xq; omega
  by_cases large : 9≤g
  · have M := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) large)
    change 512*Q≤2^g*Q at M
    rw [←Xq] at M
    clear Xq
    omega
  · have M := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) (show g≤8 by omega))
    change 2^g*Q≤256*Q at M
    rw [←Xq] at M
    clear Xq
    omega

/-- An eligible older Far-to-one parent can't be explained by
High alone from a phase-one/two anchor. It also can't be
explained by High, one Far, and High. The fixed quotient lies
strictly between adjacent powers of two, uniformly in scale. -/
theorem terminalOlderFarNoZeroOrOneFar {h x y Z : Nat}
    (hh : h%2=0)
    (big : 1000000*(h+1000)<2^h)
    (vlo : 13*2^h<20*(x+2)) (vhi : 3*(x+2)<2*2^h)
    (right : y=3*x+1)
    (X3 : (y+3)%3=1)
    (zlo : 2^h<256*Z) (zhi : 200*Z<2^h)
    (mass : 12*(x+2)+Z+3*h+3=8*2^h) :
    (∀ {old c i : Nat}, (c=1 ∨ c=2) →
      HFBlockReal (.high i) (old,c) (x,y) → False) ∧
    (∀ {old c i g : Nat} {s : Nat×Nat}, (c=1 ∨ c=2) →
      HFBlockReal (.high i) (old,c) s →
      HFReverseRun [.high g,.far 1] (x,y) s → False) := by
  have form : (y+3)+2=3*(x+2) := by omega
  have upper : y+3<2*2^h := by omega
  constructor
  · intro old c i phase H
    have D := (hfHighBlockEdges H).2
    change y+3=2^i*(c+3) at D
    rw [Nat.mul_comm] at D
    exact terminalDirectFarPower hh phase (by omega) upper D X3
  · intro old c i g s phase H R
    obtain ⟨Q,qp,X,L⟩ := hfTerminalHighLedger R
    change y+3=2^g*Q at X
    change (3*2^g+1)*Q+3*(x+2)=4*hfD s+3*g+24 at L
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←X] at L
    have L' : 3*(x+2)+3*(y+3)+Q=4*hfD s+3*g+24 := by omega
    have qx : Q≤y+3 := by
      have M := Nat.mul_le_mul_right Q (show 1≤2^g from Nat.pow_pos (by decide))
      rw [Nat.one_mul,←X] at M
      exact M
    have gh : g<h := by
      by_cases large : h≤g
      · have M := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) large)
        have N := Nat.mul_le_mul_left (2^h) qp
        rw [←X] at M
        omega
      · omega
    have D := (hfHighBlockEdges H).2
    change hfD s=2^i*(c+3) at D
    rw [D] at L'
    have sm : 1000*(h+1000)<2^h := by omega
    obtain ⟨dep,rfl⟩ := terminalDirectFarOneDepth sm gh phase vlo vhi form qx L'
    have P : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
    have DP : 4*(2^i*(1+3))=8*2^h := by
      rw [P]
      change 4*(2^i*4)=8*(2^i*2)
      calc
        4*(2^i*4) = (4*4)*2^i := by ac_rfl
        _ = (8*2)*2^i := rfl
        _ = 8*(2^i*2) := by ac_rfl
    rw [DP] at L'
    exact terminalDirectFarGapImpossible big gh vlo vhi form zlo zhi mass L' X

#print axioms terminalOlderFarNoZeroOrOneFar
/-- For a reachable anchor in the exact residue forced by the
higher terminal-Far route, separate both genuine ways to write it.
No claim that phase one implies Middle is used. -/
theorem phaseOneTwentyTwoParent {b : Nat} (R : CounterReach b 1)
    (b24 : b%24=22) :
    ∃ x y, CounterReach x y ∧ b=4*x+6 ∧
      (y=3*x+1 ∨ (x<y ∧ y≤3*x ∧ (y-x)%2=1)) := by
  cases R with
  | root => omega
  | @next x y b _ prev st =>
    unfold step at st
    split at st
    · simp only [Option.some.injEq,Prod.mk.injEq] at st
      omega
    · split at st
      · contradiction
      · split at st
        · rename_i eq
          subst y
          simp only [Option.some.injEq,Prod.mk.injEq] at st
          have R := phaseOneTwentyTwoNotEqual prev
          omega
        · split at st
          · simp only [Option.some.injEq,Prod.mk.injEq] at st
            exact ⟨x,y,prev,st.1.symm,Or.inl (by omega)⟩
          · split at st
            · simp only [Option.some.injEq,Prod.mk.injEq] at st
              omega
            · simp only [Option.some.injEq,Prod.mk.injEq] at st
              exact ⟨x,y,prev,st.1.symm,Or.inr (by omega)⟩

private theorem terminalFarOlderBounds {h P Bank W Z b x : Nat}
    (big : 1000000*(h+1000)<P)
    (uLo : 5*P<4*Bank) -- Bank here is the original U input.
    {Y : Nat} (bank : 3*Bank+12289*Y=8*P+60)
    (scale : 48*W+Y+3*h+3=8*P)
    (L : 1537*Z+3*W=8*P+51)
    (M : b+h+20=W+512*Z) (B : b=4*x+6) :
    13*P<20*(x+2) ∧ 3*(x+2)<2*P ∧ P<210*Z ∧ 200*Z<P ∧
    12*(x+2)+Z+3*h+3=8*P := by
  have tight : 2800*(Y+3*h+3)<P := by clear scale L M B; omega
  clear bank uLo
  omega

private theorem terminalFarOlderX3 {b x y : Nat}
    (B : b=4*x+6) (b24 : b%24=22) (Y : y=3*x+1) : (y+3)%3=1 := by omega

private theorem terminalFarOlderMass {b h i a f Z S : Nat}
    (m : S+15=a+f+5) (n : b+1+5+i=S) (z : f+3=512*Z)
    (hi : i+1=h) : b+h+20=(a+2)+512*Z := by omega

private theorem terminalFarOlderScale {h p v a U Bank P : Nat}
    (pFrom : p+h+23=U+4096*Bank)
    (B : 3*U+12289*Bank=8*P+60) (pForm : p=4*v+6)
    (va : v+2=4*(a+2)) : 48*(a+2)+Bank+3*h+3=8*P := by omega

private theorem terminalFarOlderFirstForm {p v a : Nat}
    (pForm : p=4*v+6) (va : v+2=4*(a+2)) : p+2=16*(a+2) := by omega

private theorem terminalFarOlderLinkedMass {b h W Z x : Nat}
    (B : b=4*x+6) (M : b+h+20=W+512*Z) :
    4*(x+2)+h+18=W+512*Z := by omega

private theorem terminalFarOlderParameter {h j : Nat}
    (hh : h=20892+32256*j) : 64≤h ∧ h%2=0 := by omega

private theorem terminalFarOlderWeaken {P Z : Nat} (H : P<210*Z) : P<256*Z := by omega

private theorem olderFarZDeterminant {h P U Bank W Z : Nat}
    (hu : 258052*U+64513*h+304160=327680*P)
    (bank : 3*U+12289*Bank=8*P+60)
    (scale : 48*W+Bank+3*h+3=8*P)
    (L : 1537*Z+3*W=8*P+51) :
    77986175680576*Z=380545204736*P+9513796623*h+2597230037532 := by
  have E := congrArg (fun n : Nat => 258052*n) bank
  simp only [Nat.mul_add,←Nat.mul_assoc] at E
  have Bank' : 3171201028*Bank=1081376*P+193539*h+16395600 := by
    clear scale L
    grind
  have F := congrArg (fun n : Nat => 3171201028*n) scale
  simp only [Nat.mul_add,←Nat.mul_assoc] at F
  have W' : 50739216448*W+3171265541*h+3176666228=8456175616*P := by
    clear hu bank L E
    grind
  have G := congrArg (fun n : Nat => 50739216448*n) L
  simp only [Nat.mul_add,←Nat.mul_assoc] at G
  clear hu bank scale E F Bank'
  grind

/-- Extract the exact older Far-to-one ledger and its scale bounds. -/
theorem nineG12TerminalFarOlderFarLedger {h j p U Bank v y b c i k x d : Nat}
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
    (older : b=4*x+6 ∧ d=3*x+1) :
    ∃ Z, (x+2)%8=2*(j%4) ∧ 13*2^h<20*(x+2) ∧ 3*(x+2)<2*2^h ∧ (d+3)%3=1 ∧
      2^h<210*Z ∧ 200*Z<2^h ∧ 12*(x+2)+Z+3*h+3=8*2^h ∧
      77986175680576*Z=380545204736*2^h+9513796623*h+2597230037532 := by
  have b24 := nineG12HighTerminalFarNineSource24 hh hu pFrom mid e reach phase oldR dep kp H R
  obtain ⟨rfl,rfl⟩ := nineG12HighTerminalFarNine hh hu pFrom mid e reach phase oldR dep kp H R
  obtain ⟨_,a,f,A,va,_,_,_,_,_,_,_⟩ :=
    nineG12SplitTerminalFar hh hu pFrom mid e reach (by decide : 0<1) R
  obtain ⟨Z,_,Zeq,L⟩ := hfTerminalHighLedger A
  change f+3=512*Z at Zeq
  change 1537*Z+3*(a+2)=4*hfD s+51 at L
  have D := (hfHighBlockEdges H).2
  change hfD s=2^i*4 at D
  have P : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  have DP : 4*hfD s=8*2^h := by
    rw [D,P]
    calc
      4*(2^i*4) = (4*4)*2^i := by ac_rfl
      _ = (8*2)*2^i := rfl
      _ = 8*(2^i*2) := by ac_rfl
  rw [DP] at L
  have M := (hfReverseFoldSound A).1
  change hfSum s+15=a+f+5 at M
  have N := (hfHighBlockEdges H).1
  change b+1+5+i=hfSum s at N
  have B := terminalFarOlderMass M N Zeq dep
  have scale := terminalFarOlderScale pFrom e mid.1 va
  have hm := (terminalFarOlderParameter hh).1
  have big := adjacentAncestryPower hm
  obtain ⟨ul,_,_⟩ := nineUBounds hu (powerDominates (Nat.le_trans (by decide : 32≤64) hm))
  obtain ⟨lo,hi,zl,zh,S⟩ := terminalFarOlderBounds big ul e scale L B older.1
  have pf := terminalFarOlderFirstForm mid.1 va
  have M' := terminalFarOlderLinkedMass older.1 B
  have x8 := terminalOlderParentFirstResidue hh hu pFrom pf M'
  exact ⟨Z,x8,lo,hi,terminalFarOlderX3 older.1 b24 older.2,zl,zh,S,
    olderFarZDeterminant hu e scale L⟩

/-- Apply the quotient obstruction directly to a Far-to-one
parent of the higher terminal-Far route. -/
theorem nineG12TerminalFarFromOlderFar {h j p U Bank v y b c i k x d : Nat}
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
    (older : b=4*x+6 ∧ d=3*x+1) :
    (∀ {old phase n : Nat}, (phase=1 ∨ phase=2) →
      HFBlockReal (.high n) (old,phase) (x,d) → False) ∧
    (∀ {old phase n g : Nat} {t : Nat×Nat}, (phase=1 ∨ phase=2) →
      HFBlockReal (.high n) (old,phase) t →
      HFReverseRun [.high g,.far 1] (x,d) t → False) := by
  obtain ⟨Z,_,lo,hi,d3,zl,zh,S,_⟩ :=
    nineG12TerminalFarOlderFarLedger hh hu pFrom mid e reach phase oldR dep kp H R older
  obtain ⟨hm,even⟩ := terminalFarOlderParameter hh
  exact terminalOlderFarNoZeroOrOneFar even (adjacentAncestryPower hm) lo hi older.2 d3
    (terminalFarOlderWeaken zl) zh S

#print axioms nineG12TerminalFarOlderFarLedger
#print axioms phaseOneTwentyTwoParent
#print axioms nineG12TerminalFarFromOlderFar
private theorem differentIndexClasses {j : Nat} (J : j%4=1 ∨ j%4=2)
    (K : j%4=0 ∨ j%4=3) : False := by omega

/-- For either genuine source of the phase-one anchor, a High-only
history of its parent is excluded on the two indicated index
classes. This disjunction is exhaustive for reachable anchors. -/
theorem nineG12TerminalFarOlderParentNeedsFar {h j p U Bank v y b c i k : Nat}
    {s : Nat×Nat}
    (hh : h=20892+32256*j)
    (J : j%4=1 ∨ j%4=2)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Bank)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*Bank=8*2^h+60)
    (reach : CounterReach v y) (phase : c=1 ∨ c=2) (oldR : CounterReach b c)
    (dep : i+1=h) (kp : 0<k)
    (H : HFBlockReal (.high i) (b,c) s)
    (R : HFReverseRun [.far 1,.high k,.far 1] (v,y) s) :
    ∃ x d, CounterReach x d ∧ step x d=some (b,1) ∧
      ∀ {old phase n : Nat}, (phase=1 ∨ phase=2) → CounterReach old phase →
        HFBlockReal (.high n) (old,phase) (x,d) → False := by
  have b24 := nineG12HighTerminalFarNineSource24 hh hu pFrom mid e reach phase oldR dep kp H R
  obtain ⟨rfl,rfl⟩ := nineG12HighTerminalFarNine hh hu pFrom mid e reach phase oldR dep kp H R
  obtain ⟨x,d,auth,B,P⟩ := phaseOneTwentyTwoParent oldR b24
  refine ⟨x,d,auth,?_,?_⟩
  · rcases P with rr|mm
    · have h1 : ¬d+2≤x := by omega
      have h2 : x≠d+1 := by omega
      have h3 : x≠d := by
        have K := authenticCounterPolarity auth
        unfold CounterPolarity at K
        omega
      have h4 : 3*x+1≤d := by omega
      have sub : d-3*x=1 := by omega
      simp only [step,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_left h4,sub,←B]
    · have h1 : ¬d+2≤x := by omega
      have h2 : x≠d+1 := by omega
      have h3 : x≠d := by omega
      have h4 : ¬3*x+1≤d := by omega
      have h5 : (d-x)%2≠0 := by omega
      simp only [step,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5,←B]
  · intro old c i pr rr E
    rcases P with f|m
    · exact (nineG12TerminalFarFromOlderFar hh hu pFrom mid e reach (Or.inl rfl) oldR dep
          (by decide : 0<9) H R ⟨B,f⟩).1 pr E
    · obtain ⟨Z,r,_,dp,lo,hi,_,_⟩ := nineG12TerminalFarFromOlderMiddle hh hu pFrom mid e reach
        (Or.inl rfl) oldR dep (by decide : 0<9) H R ⟨B,m⟩ auth
      have k := (terminalOlderMiddleNoSimpleParent hh r dp lo hi m).2 pr rr E
      exact differentIndexClasses J k.2.2

#print axioms nineG12TerminalFarOlderParentNeedsFar
end BB6.F321
