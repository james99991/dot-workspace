import F321G12TerminalFar

set_option maxHeartbeats 600000
namespace BB6.F321

private theorem g12TerminalFarUMod128 {h j U : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h) :
    U%128=17 := by
  obtain ⟨z,Z⟩ := scaleDvd (h:=h) (m:=7) (by clear hu; omega)
  change 2^h=128*z at Z
  rw [Z] at hu
  omega

private theorem g12TerminalFarW8 {h j p U Y v a : Nat}
    (hh : h=20892+32256*j) (U128 : U%128=17)
    (pFrom : p+h+23=U+4096*Y) (pm : p=4*v+6)
    (form : v+2=4*(a+2)) : (a+2)%8=6 := by omega

private theorem g12TerminalFarFirstCast {h v U Y : Nat}
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (e : 3*U+12289*Y=8*2^h+60)
    (M : 12*v+Y+3*h+27=8*2^h) :
    12684804112*((v:Int)+2)+3171265541*(h:Int)+3176666228=
      8456175616*(2:Int)^h := by
  have P := scaleCastMass M
  have W' := twoFarLinearW (scaleCastU hu) (scaleCastW e)
  have E := congrArg (fun x : Int => 3171201028*x) P
  change 3171201028*(12*((v:Int)+2)+(Y:Int)+3*(h:Int)+3)=3171201028*(8*(2:Int)^h) at E
  clear hu e M P
  grind

private theorem g12TerminalFarW7 {h j p U Y v a : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Y) (pm : p=4*v+6)
    (e : 3*U+12289*Y=8*2^h+60)
    (form : v+2=4*(a+2)) : (a+2)%7=2 := by
  have L := g12TerminalFarFirstCast hu e (nineG12MiddleMass pFrom pm e)
  have V := congrArg (fun n : Nat => (n:Int)) form
  simp only [Int.natCast_add,Int.natCast_mul] at V
  change (v:Int)+2=4*((a:Int)+2) at V
  rw [V] at L
  have hM : (h:Int)%7=4 := by
    have X := congrArg (fun n : Nat => (n:Int)) hh
    simp only [Int.natCast_add,Int.natCast_mul] at X
    clear hu pFrom e
    omega
  have E := congrArg (·%7) L
  change (12684804112*(4*((a:Int)+2))+3171265541*(h:Int)+3176666228)%7=
    (8456175616*(2:Int)^h)%7 at E
  rw [Int.add_emod _ 3176666228,Int.add_emod _ (3171265541*(h:Int)),
    Int.mul_emod 12684804112 _,Int.mul_emod 4 ((a:Int)+2),
    Int.mul_emod 3171265541 (h:Int),hM,Int.mul_emod 8456175616 _] at E
  simp only [show (12684804112:Int)%7=1 by decide,show (4:Int)%7=4 by decide,
    show (3171265541:Int)%7=3 by decide,show (3176666228:Int)%7=1 by decide,
    show (8456175616:Int)%7=0 by decide,Int.one_mul,Int.zero_mul,Int.zero_emod,
    Int.emod_emod] at E
  clear hu e pFrom form V L
  omega

private theorem g12TerminalFarAnchor {i k old a d : Nat} {s : Nat×Nat}
    (H : HFBlockReal (.high i) (old,1) s)
    (R : HFReverseRun [.high k,.far 1] (a,d) s) :
    old+1+i+k+11=(a+2)+(d+3) := by
  have M := (hfHighBlockEdges H).1
  have N := (hfReverseFoldSound R).1
  change hfSum s+(0+k+6)=hfSum (a,d) at N
  unfold hfSum at *
  dsimp only at *
  omega

private theorem g12TerminalFarOddK {i k d : Nat} {s : Nat×Nat}
    (I : i%2=1) (D : hfD s=2^i*4) (D3 : (d+3)%3=1)
    (E : (d+3)%3=(2^k*hfD s)%3) : k%2=1 := by
  rw [D,←Nat.mul_assoc,←Nat.pow_add,Nat.mul_mod,powerTwoModThree] at E
  by_cases J : (k+i)%2=0
  · omega
  · rw [ite_eq_right J] at E
    omega

private theorem g12TerminalFarMask {h i k old V X : Nat}
    (he : h%8=4) (dep : i+1=h) (W8 : V%8=6)
    (D : ∃ Z, X=2^k*Z)
    (oldR : old%8=6 ∨ old%24=8)
    (M : old+1+i+k+11=V+X)
    (ko : k%2=1) (kk : k≤12) :
    k=1 ∨ k=7 ∨ k=9 := by
  by_cases kp : 3≤k
  · obtain ⟨a,E⟩ := D
    obtain ⟨b,B⟩ := scaleDvd (h:=k) (m:=3) kp
    change 2^k=8*b at B
    have X8 : X%8=0 := by rw [E,B,Nat.mul_assoc,Nat.mul_mod_right]
    omega
  · omega

private theorem g12TerminalFarResidueSeven {k D W Z : Nat}
    (bad : k=1 ∨ k=7) (W7 : W%7=2) (D7 : D%7=2)
    (L : (3*2^k+1)*Z+3*W=4*D+3*k+24) : False := by
  rcases bad with rfl|rfl <;> change _ at L <;> omega

private theorem g12TerminalFarDModSeven {h j i old : Nat} {s : Nat×Nat}
    (hh : h=20892+32256*j) (dep : i+1=h)
    (H : HFBlockReal (.high i) (old,1) s) : hfD s%7=2 := by
  have D := (hfHighBlockEdges H).2
  change hfD s=2^i*4 at D
  have E : 2*2^i=2^h := by rw [←dep,Nat.pow_succ,Nat.mul_comm]
  have F : hfD s=2*2^h := by
    rw [D,←E,←Nat.mul_assoc]
    exact Nat.mul_comm _ _
  have Eq : h=3*(6964+10752*j) := by omega
  have P : 2^h%7=1 := by
    rw [Eq,Nat.pow_mul]
    change 8^(6964+10752*j)%7=1
    generalize 6964+10752*j=n
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  rw [F,Nat.mul_mod,P]

/-- The higher two-Far history that ends in Far is forced to have
a nine-High gap, at every G12 parameter. -/
theorem nineG12HighTerminalFarNine {h j p U Y v y old c i k : Nat}
    {s : Nat×Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Y)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*Y=8*2^h+60)
    (reach : CounterReach v y) (phase : c=1 ∨ c=2) (oldR : CounterReach old c)
    (dep : i+1=h) (kp : 0<k)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun [.far 1,.high k,.far 1] (v,y) s) :
    c=1 ∧ k=9 := by
  have win := g12ActualMiddleWindow hh hu pFrom ⟨mid.1,mid.2.1,mid.2.2.1⟩ e
  have R' : HFReverseRun ([.far 1]++[.high k,.far 1]) (v,y) s := R
  obtain ⟨c1,kk⟩ := nineG12HighDepthFirstGap win phase dep kp H R'
  subst c
  obtain ⟨_,a,d,A,va,fd,W4,D3,_,_,_,_⟩ :=
    nineG12SplitTerminalFar hh hu pFrom mid e reach (by decide : 0<1) R
  have W8 := g12TerminalFarW8 hh (g12TerminalFarUMod128 hh hu) pFrom mid.1 va
  have W7 := g12TerminalFarW7 hh hu pFrom mid.1 e va
  have D7 := g12TerminalFarDModSeven hh dep H
  clear hu pFrom e mid win
  have D := (hfHighBlockEdges H).2
  change hfD s=2^i*4 at D
  have M := g12TerminalFarAnchor H A
  have O := hfReverseModThree A
  change (d+3)%3=(2^k*hfD s)%3 at O
  have ko := g12TerminalFarOddK (by omega) D D3 O
  have oldRes := phaseOneAuthenticResidues oldR
  have nonSeed : old≠1 := by
    have G := H.1 0 (by omega)
    simp [highBlockGood] at G
    omega
  have oldMask : old%8=6 ∨ old%24=8 := by omega
  obtain ⟨Z,_,Zeq,L⟩ := hfTerminalHighLedger A
  change (3*2^k+1)*Z+3*(a+2)=4*hfD s+3*k+24 at L
  have mask := g12TerminalFarMask (by omega : h%8=4) dep W8 ⟨Z,Zeq⟩ oldMask M ko kk
  by_cases K : k=9
  · exact ⟨rfl,K⟩
  · exact False.elim (g12TerminalFarResidueSeven (by omega) W7 D7 L)

private theorem g12TerminalNineEliminate {h W Z : Nat} {V : Int}
    (scale : 12684804112*V+3171265541*(h:Int)+3176666228=8456175616*(2:Int)^h)
    (V4 : V=4*(W:Int))
    (L : 1537*(Z:Int)+3*(W:Int)=8*(2:Int)^h+51) :
    1537*(50739216448*(Z:Int))=
      380545204736*(2:Int)^h+9513796623*(h:Int)+2597230037532 := by
  rw [V4] at scale
  have E := congrArg (fun x : Int => 50739216448*x) L
  have Q := congrArg (fun x : Int => 3*x) scale
  clear scale L V4
  grind

/-- Exact scaled divisor after the high two-Far classification. -/
theorem nineG12HighTerminalFarNineLedger {h j p U Y v y old c i k : Nat}
    {s : Nat×Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Y)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*Y=8*2^h+60)
    (reach : CounterReach v y) (phase : c=1 ∨ c=2) (oldR : CounterReach old c)
    (dep : i+1=h) (kp : 0<k)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun [.far 1,.high k,.far 1] (v,y) s) :
    ∃ Z : Nat, 1537*(50739216448*(Z:Int))=
      380545204736*(2:Int)^h+9513796623*(h:Int)+2597230037532 := by
  obtain ⟨rfl,rfl⟩ := nineG12HighTerminalFarNine hh hu pFrom mid e reach phase oldR dep kp H R
  obtain ⟨_,a,d,A,va,fd,_,_,_,_,_,_⟩ :=
    nineG12SplitTerminalFar hh hu pFrom mid e reach (by decide : 0<1) R
  obtain ⟨Z,_,_,L⟩ := hfTerminalHighLedger A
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
  have L' := congrArg (fun n : Nat => (n:Int)) L
  have V := congrArg (fun n : Nat => (n:Int)) va
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at L' V
  exact ⟨Z,g12TerminalNineEliminate (g12TerminalFarFirstCast hu e (nineG12MiddleMass pFrom mid.1 e)) V L'⟩

private theorem g12TerminalNineSourceResidue {h i old W Z X P : Nat}
    (dep : i+1=h) (h24 : h%24=12) (P3 : P%3=1)
    (W8 : W%8=6) (W3 : W%3=2)
    (Xform : X=512*Z) (L : 1537*Z+3*W=8*P+51)
    (S : old+1+i+9+11=W+X) : old%24=22 := by
  have W24 : W%24=14 := by omega
  have Z3 : Z%3=2 := by omega
  have X24 : X%24=16 := by omega
  omega

/-- An authentic high k=9 ancestry must start at a phase-one
anchor congruent to 22 modulo 24. If it is a true reset output,
this rules out Equal as the preceding reset. -/
theorem nineG12HighTerminalFarNineSource24 {h j p U Y v y old c i k : Nat}
    {s : Nat×Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Y)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*Y=8*2^h+60)
    (reach : CounterReach v y) (phase : c=1 ∨ c=2) (oldR : CounterReach old c)
    (dep : i+1=h) (kp : 0<k)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun [.far 1,.high k,.far 1] (v,y) s) :
    old%24=22 := by
  obtain ⟨rfl,rfl⟩ := nineG12HighTerminalFarNine hh hu pFrom mid e reach phase oldR dep kp H R
  obtain ⟨_,a,d,A,va,fd,_,_,_,_,_,_⟩ :=
    nineG12SplitTerminalFar hh hu pFrom mid e reach (by decide : 0<1) R
  have W8 := g12TerminalFarW8 hh (g12TerminalFarUMod128 hh hu) pFrom mid.1 va
  have p24 := nineG12PhaseOneMod24 hh hu pFrom e
  have pm := mid.1
  clear hu e pFrom mid
  have W3 : (a+2)%3=2 := by omega
  have h24 : h%24=12 := by omega
  have P3 : 2^h%3=1 := by rw [powerTwoModThree]; exact ite_eq_left (by omega)
  obtain ⟨Z,_,Zeq,L⟩ := hfTerminalHighLedger A
  change d+3=512*Z at Zeq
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
  exact g12TerminalNineSourceResidue dep h24 P3 W8 W3 Zeq L (g12TerminalFarAnchor H A)

/-- The anchor residue is incompatible with a reachable Equal parent. -/
theorem phaseOneTwentyTwoNotEqual {a : Nat} (R : CounterReach a a) :
    (2*a+4)%24≠22 := by
  have K := authenticCounterPolarity R
  unfold CounterPolarity at K
  omega

#print axioms phaseOneTwentyTwoNotEqual
#print axioms nineG12HighTerminalFarNineSource24
#print axioms nineG12HighTerminalFarNineLedger
#print axioms nineG12HighTerminalFarNine
end BB6.F321
