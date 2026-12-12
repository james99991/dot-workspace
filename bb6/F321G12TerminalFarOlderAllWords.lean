import F321G12TerminalFarOlderFar

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem olderFarDepth {h i c D T σ : Nat}
    (small : 131072*σ≤2^h)
    (phase : c=1 ∨ c=2) (form : D=2^i*(c+3))
    (lo : 259*2^h<100*T) (hi : 3*T<8*2^h)
    (low : 3*T≤4*(D+σ)) (up : D≤T) :
    i+1=h ∧ (c=1 ∧ D=2*2^h ∨ c=2 ∧ 2*D=5*2^h) := by
  have imin : h≤i+1 := by
    by_cases too : i+2≤h
    · have M := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) too
      rw [Nat.pow_add] at M
      change 2^i*4≤2^h at M
      rcases phase with rfl|rfl <;> omega
    · omega
  have imax : i<h := by
    by_cases too : h≤i
    · have M := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) too
      rcases phase with rfl|rfl <;> omega
    · omega
  have dep : i+1=h := by omega
  have E : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  rcases phase with rfl|rfl <;> omega

private theorem olderFarGapOne {P T B σ k : Nat}
    (lo : 259*P<100*T) (hi : 3*T<8*P)
    (bl : P<210*B) (bh : 199*B<P) (small : 131072*σ≤P)
    (U : 2^k*B≤T) (L : 3*T≤4*(2^k*B)+16*(2^k*σ)) :
    k=9 := by
  have upper : k≤9 := by
    by_cases large : 10≤k
    · have E := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) large)
      change 1024*B≤2^k*B at E
      omega
    · omega
  by_cases low : k≤8
  · have E := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) low
    change 2^k≤256 at E
    have B' := Nat.mul_le_mul_right B E
    have S' := Nat.mul_le_mul_right σ E
    omega
  · omega

private theorem olderFarGapTwoImpossible {P T B σ k : Nat}
    (lo : 259*P<100*T) (hi : 3*T<8*P)
    (bl : P<210*B) (bh : 199*B<P) (small : 131072*σ≤P)
    (U : 5*(2^k*B)≤T) (L : 3*T≤20*(2^k*B)+64*(2^k*σ)) :
    False := by
  have upper : k≤6 := by
    by_cases large : 7≤k
    · have E := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) large)
      change 128*B≤2^k*B at E
      omega
    · omega
  have E := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) upper
  change 2^k≤64 at E
  have B' := Nat.mul_le_mul_right B E
  have S' := Nat.mul_le_mul_right σ E
  omega

private theorem olderPhaseTwoSingleImpossible {P T D q : Nat}
    (hi : 3*T<8*P) (E : 2*D=5*P) (qp : 2≤q)
    (H : 4*q*D≤(3*q+1)*T) : False := by
  have S : 4*q*D=q*(10*P) := by
    calc
      _ = q*(2*(2*D)) := by ac_rfl
      _ = _ := by rw [E,←Nat.mul_assoc 2 5]
  have rhs : (3*q+1)*T=q*(3*T)+T := by rw [Nat.add_mul,Nat.one_mul]; ac_rfl
  rw [S,rhs] at H
  have A : q*(3*T)<q*(8*P) := Nat.mul_lt_mul_of_pos_left hi (by omega)
  have B : 4*P≤q*(2*P) := by
    have M := Nat.mul_le_mul_right (2*P) qp
    simpa only [←Nat.mul_assoc] using M
  have C : q*(10*P)=q*(8*P)+q*(2*P) := by rw [←Nat.mul_add,←Nat.add_mul]
  rw [C] at H
  omega

private theorem olderFarNormalizeFraction {P T B σ q f a l D : Nat}
    (rsv : 3*T+B=8*P) (four : f*D=a*(8*P))
    (lt : l*T=a*(3*T))
    (U : f*q*D≤(l*q+1)*T)
    (L : (4*l*q+3)*T≤4*f*q*(D+σ)) :
    a*(q*B)≤T ∧ 3*T≤4*a*(q*B)+4*f*(q*σ) := by
  have F : q*(f*D)=a*(q*(8*P)) := by rw [four]; ac_rfl
  have G : q*(l*T)=a*(q*(3*T)) := by rw [lt]; ac_rfl
  have C : q*(3*T)+q*B=q*(8*P) := by rw [←Nat.mul_add,rsv]
  have up : a*(q*(8*P))≤a*(q*(3*T))+T := by
    calc
      _ = f*q*D := by rw [←F]; ac_rfl
      _ ≤ (l*q+1)*T := U
      _ = _ := by rw [Nat.add_mul,Nat.one_mul,←G]; ac_rfl
  have down : 4*a*(q*(3*T))+3*T≤4*a*(q*(8*P))+4*f*(q*σ) := by
    calc
      _ = 4*(a*(q*(3*T)))+3*T := by rw [Nat.mul_assoc]
      _ = (4*l*q+3)*T := by rw [Nat.add_mul,←G]; ac_rfl
      _ ≤ 4*f*q*(D+σ) := L
      _ = 4*(q*(f*D))+4*f*(q*σ) := by rw [Nat.mul_add]; ac_rfl
      _ = _ := by rw [F,Nat.mul_assoc 4 a]
  rw [←C,Nat.mul_add] at up down
  exact ⟨by omega,by omega⟩

/-- An arbitrary guarded H/F suffix for the older Far-to-one
parent, with two or more Far groups and the checked scale-relative
mass bound, has a fixed first prefix. No count bound on the
suffix's later groups is part of this theorem. -/
theorem olderFarPrefixAllWords {h i c old m n k T B : Nat}
    {s t : Nat×Nat} {tail : List HFBlock}
    (lo : 259*2^h<100*T) (hi : 3*T<8*2^h)
    (bl : 2^h<210*B) (bh : 199*B<2^h) (rsv : 3*T+B=8*2^h)
    (phase : c=1 ∨ c=2) (mp : 0<m) (np : 0<n) (kp : 0<k)
    (target : hfSum t=T)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun (tail++[.far n,.high k,.far m]) t s)
    (small : 131072*(hfReverseFold (tail++[.far n,.high k,.far m])).sigma≤2^h) :
    i+1=h ∧ c=1 ∧ m=1 ∧ k=9 := by
  let σ := (hfReverseFold (tail++[.far n,.high k,.far m])).sigma
  have D := (hfHighBlockEdges H).2
  change hfD s=2^i*(c+3) at D
  have R' : HFReverseRun ((tail++[.far n,.high k])++[.far m]) t s := by simpa using R
  have LF := hfLeadingFarLower R'
  rw [target,List.append_assoc] at LF
  change (4^m-1)*T≤4^m*(hfD s+σ) at LF
  have weak {q : Nat} (qp : 1≤q) (qf : q≤4^m) : (q-1)*T≤q*(hfD s+σ) :=
    hfLowerFraction (Nat.pow_pos (by decide)) qp qf LF
  have m4 : 4≤4^m := Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) mp
  have up : hfD s≤T := by
    have M := hfReverseSumLe R
    rw [target] at M
    unfold hfD hfSum at *
    omega
  obtain ⟨dep, alt⟩ := olderFarDepth small phase D lo hi (weak (by decide : 1≤4) m4) up
  have R'' : HFReverseRun ((tail++[.far n])++[.high k,.far m]) t s := by simpa using R
  have U := hfLeadingFarGapUpper R''
  have L := hfLeadingTwoGroupsLower np R
  rw [target] at U L
  change (4*(4^m-1)*2^k+3)*T≤4*4^m*2^k*(hfD s+σ) at L
  rcases alt with ⟨rfl,D0⟩|⟨rfl,D0⟩
  · have m1 : m=1 := by
      by_cases mm : 2≤m
      · have m16 : 16≤4^m := Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) mm
        have E := weak (by decide : 1≤16) m16
        omega
      · omega
    subst m
    change 4*2^k*hfD s≤(3*2^k+1)*T at U
    change (12*2^k+3)*T≤4*4*2^k*(hfD s+σ) at L
    have F : 4*hfD s=1*(8*2^h) := by omega
    have G : 3*T=1*(3*T) := by omega
    obtain ⟨u,l⟩ := olderFarNormalizeFraction rsv F G U L
    exact ⟨dep,rfl,rfl,olderFarGapOne lo hi bl bh small (by simpa using u) (by simpa using l)⟩
  · have msmall : m≤2 := by
      by_cases mm : 3≤m
      · have m64 : 64≤4^m := Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) mm
        have E := weak (by decide : 1≤64) m64
        omega
      · omega
    rcases (show m=1 ∨ m=2 by omega) with rfl|rfl
    · change 4*2^k*hfD s≤(3*2^k+1)*T at U
      exact False.elim (olderPhaseTwoSingleImpossible hi D0
        (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) kp) U)
    · change 16*2^k*hfD s≤(15*2^k+1)*T at U
      change (60*2^k+3)*T≤4*16*2^k*(hfD s+σ) at L
      have F : 16*hfD s=5*(8*2^h) := by omega
      have G : 15*T=5*(3*T) := by omega
      obtain ⟨u,l⟩ := olderFarNormalizeFraction rsv F G U L
      exact False.elim (olderFarGapTwoImpossible lo hi bl bh small u l)

#print axioms olderFarPrefixAllWords
private theorem olderFarReserveWindow {P h V X Z : Nat}
    (big : 1000000*(h+1000)<P)
    (_vl : 13*P<20*V) (_vu : 3*V<2*P) (Xf : X+2=3*V)
    (zl : P<210*Z) (zu : 200*Z<P) (E : 12*V+Z+3*h+3=8*P) :
    259*P<100*(V+X) ∧ 3*(V+X)<8*P ∧
    P<210*(Z+3*h+9) ∧ 199*(Z+3*h+9)<P ∧
    3*(V+X)+(Z+3*h+9)=8*P := by omega

private theorem olderFarParameter64 {h j : Nat} (hh : h=20892+32256*j) : 64≤h := by omega

private theorem olderFarSumSplit {x d : Nat} : hfSum (x,d)=(x+2)+(d+3) := by
  unfold hfSum
  omega

/-- Connect the all-word prefix theorem to the exact, guarded G12
higher terminal-Far route, not to an arbitrary prepared endpoint. -/
theorem nineG12OlderFarAllWords {h j p U Bank v y b c i k x d : Nat}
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
    {t : Nat×Nat} {tail : List HFBlock} {old pc ni m n g : Nat}
    (pr : pc=1 ∨ pc=2) (mp : 0<m) (np : 0<n) (gp : 0<g)
    (E : HFBlockReal (.high ni) (old,pc) t)
    (back : HFReverseRun (tail++[.far n,.high g,.far m]) (x,d) t)
    (small : 131072*(hfReverseFold (tail++[.far n,.high g,.far m])).sigma≤2^h) :
    ni+1=h ∧ pc=1 ∧ m=1 ∧ g=9 := by
  obtain ⟨Z,_,lo,hi,_,zl,zh,S,_⟩ :=
    nineG12TerminalFarOlderFarLedger hh hu pFrom mid e reach phase oldR dep kp H R older
  have big := adjacentAncestryPower (olderFarParameter64 hh)
  have xf : (d+3)+2=3*(x+2) := by
    have q := older.2
    clear hu pFrom e R H back
    omega
  obtain ⟨tl,th,bl,bh,eq⟩ := olderFarReserveWindow big lo hi xf zl zh S
  have form := olderFarSumSplit (x:=x) (d:=d)
  exact olderFarPrefixAllWords tl th bl bh eq pr mp np gp form E back small

private theorem olderFarCountHighSum {h : Nat} (bs : List HFBlock)
    (bound : ∀ n, HFBlock.high n∈bs → n<h) :
    hfHighTotal bs≤(h-1)*hfHighGroups bs := by
  induction bs with
  | nil => simp [hfHighTotal,hfHighGroups]
  | cons a rest ih =>
    have H := ih (fun n mem => bound n (List.mem_cons_of_mem _ mem))
    cases a with
    | high n =>
      have B := bound n (List.mem_cons_self)
      simp only [hfHighTotal,hfHighGroups,Nat.mul_add,Nat.mul_one]
      omega
    | far n => exact H

/-- A sufficient mass bound for normalized alternating words.
The permitted Far count grows exponentially with the scale;
this is not a fixed enumeration of possible suffixes. -/
theorem olderFarCountSuffices {h : Nat} {bs : List HFBlock} {s t : Nat×Nat} {tag : Bool}
    (R : HFReverseRun bs t s) (cap : hfSum t<3*2^h)
    (hm : 1≤h) (canonical : HFBackGroups bs tag)
    (moves : 131072*((h+5)*hfFarCount bs)≤2^h) :
    131072*(hfReverseFold bs).sigma≤2^h := by
  have grp := hfBackGroupCount canonical
  have HS := olderFarCountHighSum bs (hfHighLengthsLt R cap)
  have G := Nat.mul_le_mul_left (h-1) (show hfHighGroups bs≤hfFarCount bs by omega)
  have S : (hfReverseFold bs).sigma≤(h+5)*hfFarCount bs := by
    rw [hfSigmaExact]
    have K : (h+5)*hfFarCount bs=(h-1)*hfFarCount bs+6*hfFarCount bs := by
      rw [←Nat.add_mul,show h-1+6=h+5 by omega]
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left 131072 S) moves

#print axioms nineG12OlderFarAllWords
#print axioms olderFarCountSuffices
end BB6.F321
