import F321G12TerminalFarOlderFar

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem terminalTwoFarParameter {h j : Nat}
    (hh : h=20892+32256*j) : 64≤h := by omega

private theorem terminalTwoFarDepth {h i c D T σ : Nat}
    (big : 1000000*(h+1000)<2^h) (small : σ≤2*h+12)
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

private theorem terminalTwoFarSpan {h x y Z : Nat}
    (big : 1000000*(h+1000)<2^h)
    (vlo : 13*2^h<20*(x+2)) (_vhi : 3*(x+2)<2*2^h)
    (right : y=3*x+1) (mass : 12*(x+2)+Z+3*h+3=8*2^h) :
    259*2^h<100*hfSum (x,y) ∧ 3*hfSum (x,y)<8*2^h ∧
    3*hfSum (x,y)+Z+3*h+9=8*2^h := by
  unfold hfSum
  dsimp only
  omega

private theorem terminalTwoFarAdjacentCut {h g T X D Q Z : Nat}
    (big : 1000000*(h+1000)<2^h) (gh : g<h)
    (xl : 195*2^h<100*(X+2)) (xh : X<2*2^h)
    (zlo : 2^h<256*Z) (zhi : 200*Z<2^h)
    (mass : 3*T+Z+3*h+9=8*2^h)
    (shape : D=2*2^h ∨ 2*D=5*2^h)
    (L : 15*T+Q=16*D+15*g+192) (Xq : X=2^g*Q) : False := by
  have Qp : Q=5*Z+15*h+15*g+237 := by clear Xq; omega
  by_cases large : 7≤g
  · have M := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) large)
    change 128*Q≤2^g*Q at M
    rw [←Xq] at M
    clear Xq
    omega
  · have M := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) (show g≤6 by omega))
    change 2^g*Q≤64*Q at M
    rw [←Xq] at M
    clear Xq
    omega

private theorem terminalTwoFarSeparatedPhase {h T D q : Nat}
    (hi : 3*T<8*2^h)
    (shape : D=2*2^h ∨ 2*D=5*2^h) (qp : 2≤q)
    (H : 4*q*D≤(3*q+1)*T) : D=2*2^h := by
  rcases shape with E|E
  · exact E
  · have S : 4*q*D=q*(10*2^h) := by
      calc
        4*q*D = q*(2*(2*D)) := by ac_rfl
        _ = q*(10*2^h) := by rw [E,←Nat.mul_assoc 2 5]
    have rhs : (3*q+1)*T=q*(3*T)+T := by rw [Nat.add_mul,Nat.one_mul]; ac_rfl
    rw [S,rhs] at H
    have A : q*(3*T)<q*(8*2^h) := Nat.mul_lt_mul_of_pos_left hi (by omega)
    have B : 4*2^h≤q*(2*2^h) := by
      have M := Nat.mul_le_mul_right (2*2^h) qp
      simpa only [←Nat.mul_assoc] using M
    have C : q*(10*2^h)=q*(8*2^h)+q*(2*2^h) := by
      rw [←Nat.mul_add,←Nat.add_mul]
    rw [C] at H
    omega

private theorem terminalTwoFarFirstGap {h k T Z : Nat}
    (lo : 2^h<256*Z) (_hi : 3*T<8*2^h)
    (mass : 3*T+Z+3*h+9=8*2^h)
    (H : 4*2^k*(2*2^h)≤(3*2^k+1)*T) : k≤9 := by
  have E : 2^k*Z≤T := by
    have M := congrArg (fun a : Nat => 2^k*a) mass
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at M
    have D : 4*2^k*(2*2^h)=2^k*(8*2^h) := by
      calc
        _ = 2^k*((4*2)*2^h) := by ac_rfl
        _ = _ := rfl
    have N : (3*2^k+1)*T=2^k*(3*T)+T := by rw [Nat.add_mul,Nat.one_mul]; ac_rfl
    rw [D,N] at H
    omega
  by_cases large : 10≤k
  · have M := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) large)
    change 1024*Z≤2^k*Z at M
    omega
  · omega

private theorem terminalTwoFarSeparatedCut {h k g T X Q Z : Nat}
    (big : 1000000*(h+1000)<2^h) (gh : g<h) (kh : k<h)
    (guard : 0<g ∨ 8197*Z+24591*h+639119<40*2^h)
    (kn : k≤9) (_xh : X<2*2^h) (align : 3*T=4*X+2)
    (zlo : 2^h<210*Z) (zhi : 200*Z<2^h)
    (mass : 3*T+Z+3*h+9=8*2^h)
    (L : (3+12*2^k)*T+Q=
      16*2^k*(2*2^h)+(3+12*2^k)*g+24+12*2^k*(14+k))
    (Xq : X=2^g*Q) : False := by
  let q := 2^k
  have prod : (3+12*q)*T=(1+4*q)*(3*T) := by grind
  have D : 16*q*(2*2^h)=4*q*(8*2^h) := by
    calc
      _ = q*((16*2)*2^h) := by ac_rfl
      _ = q*((4*8)*2^h) := rfl
      _ = _ := by ac_rfl
  change (3+12*q)*T+Q=16*q*(2*2^h)+(3+12*q)*g+24+12*q*(14+k) at L
  rw [prod,D] at L
  have S : 8*2^h+Q=(1+4*q)*(Z+3*h+9)+(3+12*q)*g+24+12*q*(14+k) := by
    have E := congrArg (fun t : Nat => (1+4*q)*t) mass
    have split : (1+4*q)*(8*2^h)=8*2^h+4*q*(8*2^h) := by
      rw [Nat.add_mul,Nat.one_mul]
    rw [split] at E
    rw [show 3*T+Z+3*h+9=3*T+(Z+3*h+9) by omega,Nat.mul_add] at E
    omega
  by_cases low : k≤8
  · have qle : q≤256 := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) low
    have A := Nat.mul_le_mul_right (Z+3*h+9) (show 1+4*q≤1025 by omega)
    have B := Nat.mul_le_mul_right g (show 3+12*q≤3075 by omega)
    have C := Nat.mul_le_mul_right (14+k) (show 12*q≤3072 by omega)
    clear Xq L prod D
    omega
  · have k9 : k=9 := by omega
    subst k
    dsimp only [q] at S
    change 8*2^h+Q=2049*(Z+3*h+9)+6147*g+24+6144*(14+9) at S
    by_cases zero : g=0
    · subst g
      change X=1*Q at Xq
      have sharp : 8197*Z+24591*h+639119<40*2^h := by omega
      clear L prod D
      omega
    · have M := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) (show 0<g from Nat.pos_of_ne_zero zero))
      change 2*Q≤2^g*Q at M
      rw [←Xq] at M
      clear Xq L prod D
      omega

/-- All scales: rule out an adjacent pair of Far moves, and any
separated pair with positive terminal High (or the sharp bank bound).
The first Far-to-one parent must obey its exact right-counter identity. -/
theorem terminalOlderFarNoTwoFar {h x y Z old c i g k : Nat} {s : Nat×Nat}
    (big : 1000000*(h+1000)<2^h)
    (vlo : 13*2^h<20*(x+2)) (vhi : 3*(x+2)<2*2^h) (right : y=3*x+1)
    (zl : 2^h<210*Z) (zh : 200*Z<2^h)
    (mass : 12*(x+2)+Z+3*h+3=8*2^h)
    (phase : c=1 ∨ c=2) (H : HFBlockReal (.high i) (old,c) s) :
    (HFReverseRun [.high g,.far 2] (x,y) s → False) ∧
    ((0<g ∨ 8197*Z+24591*h+639119<40*2^h) → 0<k →
      HFReverseRun [.high g,.far 1,.high k,.far 1] (x,y) s → False) := by
  obtain ⟨tlo,thi,tm⟩ := terminalTwoFarSpan big vlo vhi right mass
  have cap : hfSum (x,y)<3*2^h := by omega
  have D := (hfHighBlockEdges H).2
  change hfD s=2^i*(c+3) at D
  have xh : y+3<2*2^h := by omega
  have du {w} (R : HFReverseRun w (x,y) s) : hfD s≤hfSum (x,y) := by
    have U := hfReverseSumLe R
    unfold hfD hfSum at *
    omega
  have dep {w m} (R : HFReverseRun (w++[.far m]) (x,y) s) (mp : 0<m)
      (sm : (hfReverseFold (w++[.far m])).sigma≤2*h+12) :
      i+1=h ∧ (c=1 ∧ hfD s=2*2^h ∨ c=2 ∧ 2*hfD s=5*2^h) := by
    have m4 : 4≤4^m := Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) mp
    have low := hfLowerFraction (q:=4) (Nat.pow_pos (by decide)) (by decide) m4 (hfLeadingFarLower R)
    exact terminalTwoFarDepth big sm phase D tlo thi low (du R)
  constructor
  · intro R
    have gh := hfHighLengthsLt R cap g (by simp)
    have sm : (hfReverseFold [.high g,.far 2]).sigma≤2*h+12 := by
      rw [hfSigmaExact]
      simp only [hfHighTotal,hfFarCount]
      change g+0+6*(2+0)≤2*h+12
      omega
    have dd := dep (w:=[.high g]) (m:=2) R (by decide) sm
    obtain ⟨Q,_,P,L⟩ := hfTerminalHighLedger R
    change y+3=2^g*Q at P
    change (15*2^g+1)*Q+15*(x+2)=16*hfD s+15*g+192 at L
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←P] at L
    have LL : 15*hfSum (x,y)+Q=16*hfD s+15*g+192 := by
      have E : hfSum (x,y)=(x+2)+(y+3) := by unfold hfSum; omega
      rw [E,Nat.mul_add]
      omega
    exact terminalTwoFarAdjacentCut big gh (by omega) xh (by omega)
      zh tm (by rcases dd.2 with aa|aa; exact Or.inl aa.2; exact Or.inr aa.2) LL P
  · intro guard kp R
    have gh := hfHighLengthsLt R cap g (by simp)
    have kh := hfHighLengthsLt R cap k (by simp)
    have sm : (hfReverseFold [.high g,.far 1,.high k,.far 1]).sigma≤2*h+12 := by
      rw [hfSigmaExact]
      simp only [hfHighTotal,hfFarCount]
      change g+(k+0)+6*(1+(1+0))≤2*h+12
      omega
    have dd := dep (w:=[.high g,.far 1,.high k]) (m:=1) R (by decide) sm
    have U := hfLeadingFarGapUpper (tail:=[.high g,.far 1]) (k:=k) (m:=1) R
    change 4*2^k*hfD s≤(3*2^k+1)*hfSum (x,y) at U
    have Dp := terminalTwoFarSeparatedPhase thi
      (by rcases dd.2 with aa|aa; exact Or.inl aa.2; exact Or.inr aa.2)
      (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) kp) U
    rw [Dp] at U
    have kn := terminalTwoFarFirstGap (by omega) thi tm U
    obtain ⟨Q,_,P,L⟩ := hfTerminalHighLedger R
    change y+3=2^g*Q at P
    change ((3+2^k*4*3)*2^g+1)*Q+(3+2^k*4*3)*(x+2)=
      (4*(2^k*4))*hfD s+(3+2^k*4*3)*g+(24+(2^k*4)*(3*(6+k)+24)) at L
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←P] at L
    have T : hfSum (x,y)=(x+2)+(y+3) := by unfold hfSum; omega
    have LL : (3+12*2^k)*hfSum (x,y)+Q=
      16*2^k*(2*2^h)+(3+12*2^k)*g+24+12*2^k*(14+k) := by
      rw [T,Dp] at *
      clear R H
      grind
    have align : 3*hfSum (x,y)=4*(y+3)+2 := by rw [T]; omega
    exact terminalTwoFarSeparatedCut big gh kh guard kn xh align zl zh tm LL P

#print axioms terminalOlderFarNoTwoFar
private theorem twoFarZeroGapFinalContradiction {j x y k : Nat} {s : Nat×Nat}
    (J : j%2=1) (r : (x+2)%8=2*(j%4))
    (R : HFReverseRun [.high 0,.far 1,.high k,.far 1] (x,y) s) :
    False := by
  obtain ⟨mid,A,B⟩ := hfReverseSplit (as:=[.high 0]) R
  have E := (hfReverseSingle A).2
  change some mid=some (x,y) at E
  have eq := Option.some.inj E
  subst mid
  obtain ⟨prev,F,_⟩ := hfReverseSplit (as:=[.far 1]) B
  have edge := hfReverseSingle F
  have G := farGuardBlock 1 prev.1 prev.2 edge.1
  dsimp only at G
  rw [edge.2] at G
  simp only [Option.some.injEq,Prod.mk.injEq] at G
  have X : x+2=4*(prev.1+2) := by
    obtain ⟨P,Q,_⟩ := G
    change x=(prev.1+2)*4-2 at Q
    omega
  omega

/-- Apply the exact-two exclusion to the real higher terminal-Far
route. On either odd index class the zero final gap is impossible
as well: the physical final Far would write 0 modulo 4 in the
shifted first coordinate. -/
theorem nineG12TerminalFarFromOlderFarNoTwo {h j p U Bank v y b c i k x d : Nat}
    {s : Nat×Nat}
    (hh : h=20892+32256*j)
    (J : j%2=1)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Bank)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*Bank=8*2^h+60)
    (reach : CounterReach v y) (phase : c=1 ∨ c=2) (oldR : CounterReach b c)
    (dep : i+1=h) (kp : 0<k)
    (H : HFBlockReal (.high i) (b,c) s)
    (R : HFReverseRun [.far 1,.high k,.far 1] (v,y) s)
    (older : b=4*x+6 ∧ d=3*x+1)
    {t : Nat×Nat} {old pc ni g r : Nat} (pr : pc=1 ∨ pc=2)
    (E : HFBlockReal (.high ni) (old,pc) t) :
    (HFReverseRun [.high g,.far 2] (x,d) t → False) ∧
    (0<r → HFReverseRun [.high g,.far 1,.high r,.far 1] (x,d) t → False) := by
  obtain ⟨Z,x8,lo,hi,_,zl,zh,S,_⟩ :=
    nineG12TerminalFarOlderFarLedger hh hu pFrom mid e reach phase oldR dep kp H R older
  have hm := terminalTwoFarParameter hh
  have cuts := terminalOlderFarNoTwoFar (g:=g) (k:=r) (adjacentAncestryPower hm)
    lo hi older.2 zl zh S pr E
  refine ⟨cuts.1,?_⟩
  intro rp F
  cases g with
  | zero => exact twoFarZeroGapFinalContradiction J x8 F
  | succ g => exact cuts.2 (Or.inl (Nat.zero_lt_succ g)) rp F

#print axioms nineG12TerminalFarFromOlderFarNoTwo
private theorem olderFarBillionPower {h : Nat} (hm : 64≤h) :
    1000000000*(h+1000)<2^h := by
  have P (n : Nat) : 1000000000*(64+n+1000)<2^(64+n) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 64+(n+1)=64+n+1 by omega,Nat.pow_succ]
      omega
  have E := P (h-64)
  rwa [show 64+(h-64)=h by omega] at E

private theorem olderFarSharpReserve {h P Z : Nat}
    (big : 1000000000*(h+1000)<P)
    (det : 77986175680576*Z=380545204736*P+9513796623*h+2597230037532) :
    8197*Z+24591*h+639119<40*P := by
  have M := congrArg (fun a : Nat => 8197*a) det
  simp only [Nat.mul_add,←Nat.mul_assoc] at M
  grind

/-- All four index classes: the exact scaled determinant eliminates
the formerly open separated two-Far history with zero terminal
High length. No index-parity assumption is needed. -/
theorem nineG12TerminalFarFromOlderFarNoTwoAnyIndex {h j p U Bank v y b c i k x d : Nat}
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
    {t : Nat×Nat} {old pc ni g r : Nat} (pr : pc=1 ∨ pc=2)
    (E : HFBlockReal (.high ni) (old,pc) t) :
    (HFReverseRun [.high g,.far 2] (x,d) t → False) ∧
    (0<r → HFReverseRun [.high g,.far 1,.high r,.far 1] (x,d) t → False) := by
  obtain ⟨Z,_,lo,hi,_,zl,zh,S,det⟩ :=
    nineG12TerminalFarOlderFarLedger hh hu pFrom mid e reach phase oldR dep kp H R older
  have hm := terminalTwoFarParameter hh
  have cuts := terminalOlderFarNoTwoFar (g:=g) (k:=r) (adjacentAncestryPower hm)
    lo hi older.2 zl zh S pr E
  have sharp := olderFarSharpReserve (olderFarBillionPower hm) det
  exact ⟨cuts.1,cuts.2 (Or.inr sharp)⟩

#print axioms nineG12TerminalFarFromOlderFarNoTwoAnyIndex
end BB6.F321
